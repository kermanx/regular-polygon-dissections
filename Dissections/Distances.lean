module

public import Dissections.CubeLayers

/-! # Distance coordinates of a finite metric space in a prescribed cube -/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

theorem distance_coordinates (A : Type*) [MetricSpace A] [Fintype A] {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (u : A → Fin (Fintype.card A) → ℝ), 0 < c ∧
      c = ε / max (diam (univ : Set A)) 1 ∧
      (∀ a, InBox ε (u a)) ∧ ∀ a b, dist (u a) (u b) = c * dist a b := by
  let D := max (diam (univ : Set A)) 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  let c := ε/D
  have hc : 0 < c := div_pos hε hD
  let e := Fintype.equivFin A
  let u := fun a : A => fun i => c * dist a (e.symm i)
  have box (a : A) : InBox ε (u a) := by
    intro i
    refine ⟨mul_nonneg hc.le dist_nonneg,?_⟩
    have hd : dist a (e.symm i) ≤ D :=
      (dist_le_diam_of_mem finite_univ.isBounded (mem_univ _) (mem_univ _)).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hd hc.le).trans (div_mul_cancel₀ ε hD.ne').le
  have metric (a b : A) : dist (u a) (u b) = c * dist a b := by
    apply le_antisymm
    · apply (dist_pi_le_iff (mul_nonneg hc.le dist_nonneg)).mpr
      intro i
      simp only [u,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) hc.le
    · have h := dist_le_pi_dist (u a) (u b) (e b)
      simpa only [u,Equiv.symm_apply_apply,dist_self,mul_zero,Real.dist_eq,sub_zero,
        abs_of_nonneg (mul_nonneg hc.le dist_nonneg)] using h
  exact ⟨c,u,hc,rfl,box,metric⟩

end Dissections
