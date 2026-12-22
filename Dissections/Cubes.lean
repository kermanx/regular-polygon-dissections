module

public import Dissections.CubeStep
public import Dissections.Prescribe

/-!
# The solution space contains isometric cubes of all finite dimensions

Hausdorff distance is measured in the fixed frame of the prototype.
Pairwise noncongruence also holds if arbitrary Euclidean motions are
allowed. The latter assertion uses the intrinsic component diameters.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

namespace Dodecagon.Family

namespace Stack
variable {n : ℕ} {k : ℝ} (S : Stack n 1 k)

def tile (p : Fin n → ℝ) := realize (S.keep p) (S.take p)

theorem solution {p} (hp : InBox (k*length) p) :
    Triangulated (S.tile p) (17 + 4*n) ∧
    Tiling (fun i => place i '' S.tile p) (regularPolygon 12) ∧
    Counts (S.tile p) (10+n) ∧ componentDiameters (S.tile p) ∩ Iio cutoff = ↑(S.sizes p) := by
  have h := (S.ok p hp).realization (fun d hd => by
    have h₀ := S.bound p hp d hd
    rw [min_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)] at h₀
    simpa only [one_div,inv_mul_eq_div] using h₀)
  rw [S.number p hp] at h
  rw [cutoff_eq]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem unique {p q} (hp : InBox (k*length) p) (hq : InBox (k*length) q)
    {f : Plane ≃ᵢ Plane} (he : f '' S.tile p = S.tile q) : p = q := by
  apply S.distinguish p q hp hq
  apply Finset.coe_injective
  rw [← (S.solution hp).2.2.2,← (S.solution hq).2.2.2,← he,componentDiameters.image]

theorem forward {p q} (hp : InBox (k*length) p) (hq : InBox (k*length) q) :
    Nearby (S.tile p) (S.tile q) (dist p q) := by
  obtain ⟨hu,hv⟩ := S.upper p q hp hq (dist p q) dist_nonneg
    (fun i => by rw [← Real.dist_eq]; exact dist_le_pi_dist p q i)
  exact (hu.union (Nearby.refl _ dist_nonneg)).union (hv.image mirror)

theorem kept_sub {p} (hp : InBox (k*length) p) : backdrop (S.keep p) ⊆ proto := by
  rw [refinement,← chip_one,(S.ok p hp).split]
  exact union_subset_union subset_union_left (Subset.refl _)

theorem present (p) : (S.tile p).Nonempty :=
  ⟨_,Or.inl (Or.inr (anchor_sub anchor.member_a))⟩

theorem half_subset {p} (hp : InBox (k*length) p) : S.take p ⊆ chip (1/2) := by
  obtain ⟨a,ha,_,ha',hsub⟩ := (S.ok p hp).small
  exact hsub.trans (triangle.cap_mono ha ha')

theorem recover {p q} (hp : InBox (k*length) p) (hq : InBox (k*length) q)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < (k*length)) (hrδ : r < 1/48)
    (h : hausdorffDist (S.tile p) (S.tile q) < r) : ∀ i, p i - q i ≤ r := by
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded (S.present p) (S.present q)
    (S.solution hp).1.poly.compact.isBounded (S.solution hq).1.poly.compact.isBounded
  have hn : Nearby (S.tile p) (S.tile q) r := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hx h fin
    exact ⟨y,hy,hd.le⟩
  have hg (u v) (hu : InBox (k*length) u) (hv : InBox (k*length) v) :
      ∀ x ∈ backdrop (S.keep u), ∀ y ∈ mirror '' S.take v, r < dist x y :=
    fun x hx y hy => hrδ.trans_le (outside_distance _ (S.kept_sub hu hx) _ (image_mono (S.half_subset hv) hy))
  unfold tile realize at hn
  have hn' := (hn.split (hg p q hp hq) (hg q p hq hp)).2
  exact S.lower p q hp hq r hr hr' (hn'.unmap mirror)

theorem metric (hk : k*length ≤ 1/48)
    {p q} (hp : InBox (k*length) p) (hq : InBox (k*length) q) :
    hausdorffDist (S.tile p) (S.tile q) = dist p q := by
  refine le_antisymm (hausdorffDist_le_of_mem_dist dist_nonneg (S.forward hp hq) ?_) ?_
  · rw [dist_comm]
    exact S.forward hq hp
  · by_contra! he
    obtain ⟨r,hr,hr'⟩ := exists_between he
    have hr₀ := hausdorffDist_nonneg.trans hr.le
    have hw := hr'.trans_le (hp.dist_le hq S.pos.le)
    have h₁ := S.recover hp hq hr₀ hw (hw.trans_le hk) hr
    rw [hausdorffDist_comm] at hr
    have h₂ := S.recover hq hp hr₀ hw (hw.trans_le hk) hr
    apply hr'.not_ge
    apply (dist_pi_le_iff hr₀).mpr
    intro i
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [h₂ i],h₁ i⟩

end Stack
end Dodecagon.Family

open Dodecagon.Family in
/-- For every n ≥ 1 the closed sup-norm cube of side L/(8n)
embeds isometrically in the space of prototypes. The same sixteen
explicit placements work throughout, in all dimensions. The convention
max(n,1) also covers the single-point, zero-dimensional case. -/
theorem dodecagon_isometric_cubes (n : ℕ) :
    ∃ (ε : ℝ) (X : (Fin n → ℝ) → Set Plane), 0 < ε ∧
      ε = cutoff / (4 * max (n : ℝ) 1) ∧
      (∀ u, InBox ε u →
        Triangulated (X u) (17+4*n) ∧
        Tiling (fun i => Dodecagon.place i '' X u) (regularPolygon 12) ∧
        ∀ i, (componentsOf (Dodecagon.place i '' X u)).ncard = 10+n ∧
          (innerComponents (Dodecagon.place i '' X u)).ncard = 10+n) ∧
      (∀ u v, InBox ε u → InBox ε v →
        hausdorffDist (X u) (X v) = dist u v ∧
        ∀ f : Plane ≃ᵢ Plane, f '' X u = X v → u = v) := by
  let m : ℝ := max (n : ℝ) 1
  let k : ℝ := 1 / (8*m)
  have hm : 1 ≤ m := le_max_right _ _
  have hn : (n:ℝ) ≤ m := le_max_left _ _
  have hm₀ : 0 < m := by linarith
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1/8 := by unfold k; rw [div_le_iff₀ (by positivity)]; linarith
  have room : 4 * n * k ≤ min 1 (1/2) := by
    rw [min_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)]
    unfold k
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨S⟩ := exists_stack n (b := 1) one_pos le_rfl hk room
  have gap : k * length ≤ 1/48 := by
    have h := mul_le_mul hk' length_small equilateral.1.le (by norm_num)
    linarith
  refine ⟨k*length,S.tile,S.pos,?_,?_,?_⟩
  · rw [cutoff_eq]
    change (1/(8*m))*length = length / 2 / (4*m)
    field_simp
    ring
  · intro u hu
    obtain ⟨hx,ht,hc,_⟩ := S.solution hu
    exact ⟨hx,ht,fun i => (Counts.image (Dodecagon.place i).toHomeomorph hc).ncard⟩
  · intro u v hu hv
    exact ⟨S.metric gap hu hv,fun _ he => S.unique hu hv he⟩

end Dissections
