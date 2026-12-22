module

public import Dissections.Isolation

/-!
# Quantitative variation of the prototype

Moving each vertex by at most r moves the convex hull by at most r in
Hausdorff distance. The isolated component has exactly known diameter.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

def Nearby (A B : Set Plane) (r : ℝ) : Prop := ∀ x ∈ A, ∃ y ∈ B, dist x y ≤ r

theorem Nearby.refl (A : Set Plane) {r : ℝ} (h : 0 ≤ r) : Nearby A A r :=
  fun x hx => ⟨x,hx,by simpa using h⟩

theorem Nearby.union {A B C D : Set Plane} {r : ℝ} (h : Nearby A B r)
    (g : Nearby C D r) : Nearby (A ∪ C) (B ∪ D) r := by
  rintro x (hx|hx)
  · obtain ⟨y,hy,he⟩ := h x hx
    exact ⟨y,Or.inl hy,he⟩
  · obtain ⟨y,hy,he⟩ := g x hx
    exact ⟨y,Or.inr hy,he⟩

theorem Nearby.image {A B : Set Plane} {r : ℝ} (h : Nearby A B r)
    (f : Plane ≃ᵃⁱ[ℝ] Plane) : Nearby (f '' A) (f '' B) r := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := h x hx
  exact ⟨f y,mem_image_of_mem _ hy,(f.isometry.dist_eq x y).le.trans he⟩

theorem Tri.nearby {T U : Tri Plane} {r : ℝ}
    (ha : dist T.a U.a ≤ r) (hb : dist T.b U.b ≤ r) (hc : dist T.c U.c ≤ r) :
    Nearby T.region U.region r := by
  let V := {x : Plane | ∃ y ∈ U.region, dist x y ≤ r}
  have h : Convex ℝ V := by
    rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩ a b ha hb he
    refine ⟨a • u + b • v,(convex_convexHull ℝ _) hu hv ha hb he,?_⟩
    apply (dist_add_add_le _ _ _ _).trans
    have e₁ := dist_smul_le a x u
    have e₂ := dist_smul_le b y v
    rw [Real.norm_eq_abs,abs_of_nonneg ha] at e₁
    rw [Real.norm_eq_abs,abs_of_nonneg hb] at e₂
    calc
      _ ≤ a*r + b*r := add_le_add (e₁.trans (mul_le_mul_of_nonneg_left hx ha))
        (e₂.trans (mul_le_mul_of_nonneg_left hy hb))
      _ = r := by rw [← add_mul,he,one_mul]
  exact fun _ hp => hull_sub h ⟨_,U.member_a,ha⟩ ⟨_,U.member_b,hb⟩ ⟨_,U.member_c,hc⟩ hp

theorem along_change (a b : Plane) (s t : ℝ) :
    dist (along a b s) (along a b t) = |s-t| * dist a b := by
  have h : along a b s - along a b t = (s-t) • (b-a) := by
    apply xy_ext <;> simp [along] <;> ring
  rw [dist_eq_norm,h,norm_smul,Real.norm_eq_abs,dist_comm a b,dist_eq_norm]

namespace Dodecagon.Family

theorem length_exact : length = (2 - Real.sqrt 3) / Real.sqrt 6 := by
  have h : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  apply (sq_eq_sq₀ equilateral.1.le (div_nonneg (sub_nonneg.mpr h) (by positivity))).mp
  change dist (grid.read C) (grid.read B) ^ 2 = _
  rw [distance_sq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  norm_num [show sq C B = ⟨672,-384⟩ by decide +kernel,Quad.val]
  linear_combination -(1/6)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem nearby (s t : ℝ) : Nearby (shape s) (shape t) (|s-t| * length) := by
  have ha (x : Plane) : dist x x ≤ |s-t| * length := by
    rw [dist_self]
    exact mul_nonneg (abs_nonneg _) equilateral.1.le
  have hb : dist (along triangle.a triangle.b s) (along triangle.a triangle.b t)
      ≤ |s-t| * length := (along_change _ _ _ _).le
  have hc : dist (along triangle.a triangle.c s) (along triangle.a triangle.c t)
      ≤ |s-t| * length := by rw [along_change,equilateral.2.1]
  have hu : Nearby (triangle.band₁ s).region (triangle.band₁ t).region (|s-t| * length) :=
    Tri.nearby hb (ha triangle.b) (ha triangle.c)
  have hv : Nearby (triangle.band₂ s).region (triangle.band₂ t).region (|s-t| * length) :=
    Tri.nearby (ha triangle.c) hc hb
  have hw : Nearby (triangle.cap s).region (triangle.cap t).region (|s-t| * length) :=
    Tri.nearby (ha triangle.a) hb hc
  exact ((hu.union hv).union (Nearby.refl (Patch.region rest)
    (mul_nonneg (abs_nonneg _) equilateral.1.le))).union (hw.image mirror)

theorem variation (s t : ℝ) :
    hausdorffDist (shape s) (shape t) ≤ |s-t| * length := by
  apply hausdorffDist_le_of_mem_dist (mul_nonneg (abs_nonneg _) equilateral.1.le)
    (nearby s t)
  rw [abs_sub_comm]
  exact nearby t s

theorem compact (t : ℝ) : IsCompact (shape t) :=
  ((((triangle.band₁ t).compact.union (triangle.band₂ t).compact).union
    (Patch.compact rest)).union ((triangle.cap t).compact.image mirror.continuous))

/-- The minimum is taken over components of the *closed* set. -/
theorem minimum {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    IsLeast {d : ℝ | ∃ p ∈ shape t, diam (connectedComponentIn (shape t) p) = d}
      (t * length) := by
  have lo (p : Plane) (hp : p ∈ shape t) :
      t * length ≤ diam (connectedComponentIn (shape t) p) := by
    obtain ⟨W,hs,hw,hc,hd⟩ := (spans_iff ht hu).mpr le_rfl p hp
    exact hd.trans (diam_mono (hc.subset_connectedComponentIn hw hs)
      ((compact t).isBounded.subset (connectedComponentIn_subset _ _)))
  constructor
  · let U := mirror '' chip t
    have hn : U.Nonempty :=
      (show (chip t).Nonempty from ⟨_,(triangle.cap t).member_a⟩).image _
    obtain ⟨p,hp⟩ := hn
    have hu' : IsCompact U := (triangle.cap t).compact.image mirror.continuous
    have hp' : p ∈ shape t := Or.inr hp
    let W := connectedComponentIn (shape t) p
    have he : W ∩ (remainder t ∩ U) = ∅ := by
      rw [disjoint_iff_inter_eq_empty.mp (isolated ht hu), inter_empty]
    have hw : IsPreconnected W := isPreconnected_connectedComponentIn
    have hs : W ⊆ U := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hw _ _ (remainder_closed t)
          hu'.isClosed (connectedComponentIn_subset (shape t) p) he with h|h
      · exact False.elim (disjoint_left.mp (isolated ht hu) (h (mem_connectedComponentIn hp')) hp)
      · exact h
    exact ⟨p,hp',le_antisymm ((diam_mono hs hu'.isBounded).trans (chip_diam ht).le) (lo p hp')⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact lo p hp

end Dodecagon.Family
end Dissections
