module

public import Dissections.Cut
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# A congruence invariant for a shape with an isolated triangle

Use the lower bounds on diameters of preconnected subsets available at
*every* point. If an isolated compact component realises such a bound,
the largest bound equals its diameter.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

def Spans (S : Set Plane) (d : ℝ) : Prop :=
  ∀ p ∈ S, ∃ W ⊆ S, p ∈ W ∧ IsPreconnected W ∧ d ≤ diam W

theorem Spans.union {S U : Set Plane} {d : ℝ} (h : Spans S d) (g : Spans U d) :
    Spans (S ∪ U) d := by
  rintro p (hp|hp)
  · obtain ⟨W,hs,hW⟩ := h p hp
    exact ⟨W,hs.trans subset_union_left,hW⟩
  · obtain ⟨W,hs,hW⟩ := g p hp
    exact ⟨W,hs.trans subset_union_right,hW⟩

theorem Spans.of_preconnected {S : Set Plane} {d : ℝ} (hc : IsPreconnected S)
    (h : d ≤ diam S) : Spans S d :=
  fun _ hp => ⟨S, Subset.refl _, hp, hc, h⟩

theorem Spans.image {S : Set Plane} {d : ℝ} (h : Spans S d) (f : Plane ≃ᵢ Plane) :
    Spans (f '' S) d := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨W,hs,hw,hc,hd⟩ := h p hp
  refine ⟨f '' W, image_mono hs, mem_image_of_mem _ hw, hc.image f f.continuous.continuousOn,?_⟩
  rw [f.diam_image]
  exact hd

theorem Spans.le_isolated {S U : Set Plane} {d : ℝ} (h : Spans (S ∪ U) d)
    (hs : IsClosed S) (hu : IsCompact U) (hn : U.Nonempty) (hd : Disjoint S U) :
    d ≤ diam U := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨W,hw,hw',hc,hl⟩ := h p (Or.inr hp)
  have he : W ∩ (S ∩ U) = ∅ := by rw [disjoint_iff_inter_eq_empty.mp hd, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc S U hs hu.isClosed hw he with hS|hU
  · exact False.elim (disjoint_left.mp hd (hS hw') hp)
  · exact hl.trans (diam_mono hU hu.isBounded)

theorem Tri.diam_eq {T : Tri Plane} {d : ℝ}
    (hab : dist T.a T.b = d) (hac : dist T.a T.c = d) (hbc : dist T.b T.c = d) :
    diam T.region = d := by
  have hp : 0 ≤ d := hab ▸ dist_nonneg
  refine le_antisymm ?_ (hab ▸ dist_le_diam_of_mem T.compact.isBounded T.member_a T.member_b)
  rw [Tri.region,convexHull_diam]
  apply diam_le_of_forall_dist_le hp
  intro p h q g
  simp only [mem_insert_iff,mem_singleton_iff] at h g
  rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;>
    simp [dist_comm T.b T.a,dist_comm T.c T.a,dist_comm T.c T.b,hab,hac,hbc,hp]

theorem along_dist (a b c : Plane) {t : ℝ} (ht : 0 ≤ t) :
    dist (along a b t) (along a c t) = t * dist b c := by
  have h : along a b t - along a c t = t • (b-c) := by
    apply xy_ext <;> simp [along] <;> ring
  rw [dist_eq_norm,h,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,dist_eq_norm]

theorem along_dist_start (a b : Plane) {t : ℝ} (ht : 0 ≤ t) :
    dist a (along a b t) = t * dist a b := by
  have h : along a a t = a := by apply xy_ext <;> simp [along] <;> ring
  simpa only [h] using along_dist a a b ht

theorem Tri.cap_diam {T : Tri Plane} {d t : ℝ} (ht : 0 ≤ t)
    (hab : dist T.a T.b = d) (hac : dist T.a T.c = d) (hbc : dist T.b T.c = d) :
    diam (T.cap t).region = t*d := by
  apply Tri.diam_eq
  · exact (along_dist_start _ _ ht).trans (congrArg (t * ·) hab)
  · exact (along_dist_start _ _ ht).trans (congrArg (t * ·) hac)
  · exact (along_dist _ _ _ ht).trans (congrArg (t * ·) hbc)

theorem Tri.band_large (T : Tri Plane) (t : ℝ) : dist T.b T.c ≤ diam (T.band t) :=
  dist_le_diam_of_mem ((T.band₁ t).compact.union (T.band₂ t).compact).isBounded
    (Or.inl (T.band₁ t).member_b) (Or.inl (T.band₁ t).member_c)

theorem Patch.spans {L : Patch Plane} {d : ℝ}
    (h : ∀ T ∈ L, d ≤ dist T.a T.b) : Spans (region L) d := by
  rintro p ⟨T,ht,hp⟩
  refine ⟨T.region,fun x hx => ⟨T,ht,hx⟩,hp,(convex_convexHull ℝ _).isPreconnected,?_⟩
  exact (h _ ht).trans (dist_le_diam_of_mem T.compact.isBounded T.member_a T.member_b)

end Dissections
