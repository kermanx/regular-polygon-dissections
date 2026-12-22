module

public import Dissections.Locator

/-!
# A rigid frame with two diametrical pairs

The pairs share one endpoint a. A bound on the difference of the
squared distances to b and c distinguishes the other endpoints.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Dodecagon.Family

def contrast (b c p : Plane) := dist p b ^ 2 - dist p c ^ 2

def TwinPair (a b c p q : Plane) : Prop :=
  (p = a ∧ (q = b ∨ q = c)) ∨ (q = a ∧ (p = b ∨ p = c))

structure Twin (F : Set Plane) (a b c d : Plane) : Prop where
  far : ∀ p ∈ F, ∀ q ∈ F, TwinPair a b c p q ∨ dist p q ^ 2 < dist a b ^ 2
  tied : dist a b = dist a c
  minimum : ∀ p ∈ F, -(1/2) < contrast b c p
  maximum : 1/2 < contrast b c d
  general : side a b c ≠ 0

namespace Twin
variable {F : Set Plane} {a b c d : Plane} (h : Twin F a b c d)
include h

theorem ends {x y : Plane} (hx : x ∈ convexHull ℝ F) (hy : y ∈ convexHull ℝ F)
    (he : dist x y = dist a b) : TwinPair a b c x y := by
  obtain ⟨u,hu,hu'⟩ := hull_farther hx y
  obtain ⟨v,hv,hv'⟩ := hull_farther hy u
  rw [dist_comm y u,dist_comm v u] at hv'
  have hn : dist u v ^ 2 ≤ dist a b ^ 2 := by
    rcases h.far u hu v hv with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩)|hle
    · exact le_rfl
    · rw [h.tied]
    · rw [dist_comm]
    · rw [dist_comm,h.tied]
    exact hle.le
  have huu : dist x y ^ 2 ≤ dist u y ^ 2 := hu'.elim (by rintro rfl; exact le_rfl) LT.lt.le
  have hvv : dist u y ^ 2 ≤ dist u v ^ 2 := hv'.elim (by rintro rfl; exact le_rfl) LT.lt.le
  have ht := congrArg (· ^ 2) he
  have eu := hu'.resolve_right (by linarith)
  have ev := hv'.resolve_right (by linarith)
  subst u v
  exact (h.far x hu y hv).resolve_right (by linarith)

theorem low {p : Plane} (hp : p ∈ convexHull ℝ F) : -(1/2) < contrast b c p := by
  have hc : Convex ℝ {x : Plane | -(1/2) < contrast b c x} := by
    apply convex_iff_pairwise_pos.mpr
    intro x hx y hy _ s t hs ht he
    have hf : contrast b c (s • x + t • y) = s*contrast b c x + t*contrast b c y := by
      simp only [contrast,euclidean_sq,smul_f,add_f]
      rw [show s = 1-t by linarith]
      ring
    change -(1/2) < contrast _ _ _
    rw [hf]
    change -(1/2) < contrast b c x at hx
    change -(1/2) < contrast b c y at hy
    exact lt_of_eq_of_lt (by rw [← add_mul,he,one_mul])
      (add_lt_add (mul_lt_mul_of_pos_left hx hs) (mul_lt_mul_of_pos_left hy ht))
  exact convexHull_min (fun q hq => h.minimum q hq) hc hp

/-- Only these five distances are needed. The auxiliary fourth point
disambiguates the orientation, without any assumption of direct isometry. -/
theorem identify {u v w z : Plane}
    (hu : u ∈ convexHull ℝ F) (hv : v ∈ convexHull ℝ F)
    (hw : w ∈ convexHull ℝ F) (hz : z ∈ convexHull ℝ F)
    (hab : dist u v = dist a b) (hac : dist u w = dist a c)
    (hbc : dist v w = dist b c) (hdb : dist z v = dist d b)
    (hdc : dist z w = dist d c) : u = a ∧ v = b ∧ w = c := by
  have ne : v ≠ w := by
    intro e
    have h' : b = c := dist_eq_zero.mp (by rw [← hbc,e,dist_self])
    exact h.general (h' ▸ side_right _ _)
  have h₁ := h.ends hu hv hab
  have h₂ := h.ends hu hw (hac.trans h.tied.symm)
  have he : u = a :=
    h₁.elim And.left fun hv' => h₂.elim And.left fun hw' =>
      False.elim (ne (hv'.1.trans hw'.1.symm))
  have hn : a ≠ b := by
    intro h'
    apply h.general
    rw [h',side]
    ring
  have nv : v ≠ a := by
    intro e
    exact hn (dist_eq_zero.mp (by rw [← hab,he,e,dist_self]))
  have nw : w ≠ a := by
    intro e
    exact hn (dist_eq_zero.mp (by rw [h.tied,← hac,he,e,dist_self]))
  rcases (h₁.resolve_right fun g => nv g.1).2 with rfl|rfl <;>
    rcases (h₂.resolve_right fun g => nw g.1).2 with e|e
  · exact False.elim (ne e.symm)
  · exact ⟨he,rfl,e⟩
  · rw [e] at hdc
    have hi := h.maximum
    have lo := h.low hz
    unfold contrast at hi lo
    rw [hdc,hdb] at lo
    linarith
  exact False.elim (ne e.symm)

end Twin
end Dissections
