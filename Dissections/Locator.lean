module

public import Dissections.ExchangeRegion

/-!
# Fixing an isometry by three extremal points

Suppose a finite envelope has a unique unordered farthest pair {a,b}.
Suppose also that the sum of squared distances to a and b is maximised
at c alone, and c is not equidistant from the two endpoints.
Every set between {a,b,c} and the convex hull of the envelope then
has the same intrinsic reference frame. The result permits reflections.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Dodecagon.Family

def powerSum (a b x : Plane) := dist x a ^ 2 + dist x b ^ 2

/-- The linearisation of a quadratic function at x. -/
theorem linearise (a b x u v : Plane) (s t : ℝ) (h : s + t = 1) :
    let f := fun p => powerSum a b p - 2 * dist p x ^ 2
    f (s • u + t • v) = s * f u + t * f v := by
  simp only [powerSum,euclidean_sq,add_f,smul_f]
  rw [show s = 1-t by linarith]
  ring

theorem hull_raise {F : Set Plane} {x : Plane} (hx : x ∈ convexHull ℝ F) (a b : Plane) :
    x ∈ F ∨ ∃ u ∈ F, powerSum a b x < powerSum a b u := by
  by_contra! h
  let f := fun p => powerSum a b p - 2 * dist p x ^ 2
  let A := {p | f p < powerSum a b x}
  have hs : F ⊆ A := by
    intro p hp
    have hn : p ≠ x := fun he => h.1 (he ▸ hp)
    change powerSum a b p - 2 * dist p x ^ 2 < powerSum a b x
    linarith [sq_pos_of_pos (dist_pos.mpr hn),h.2 p hp]
  have hc : Convex ℝ A := by
    intro p hp q hq s t h₁ h₂ h
    change f (s • p + t • q) < _
    change f p < _ at hp
    change f q < _ at hq
    rw [show f (s • p + t • q) = _ from linearise a b x p q s t h]
    rcases le_total (f p) (f q) with hle|hle
    · have he := mul_le_mul_of_nonneg_left hle h₁
      change s * f p + t * f q < _
      linarith [congrArg (· * f q) h]
    · have he := mul_le_mul_of_nonneg_left hle h₂
      change s * f p + t * f q < _
      linarith [congrArg (· * f p) h]
  have he : f x < powerSum a b x := convexHull_min hs hc hx
  simp [f] at he

theorem hull_farther {F : Set Plane} {x : Plane} (hx : x ∈ convexHull ℝ F) (y : Plane) :
    ∃ u ∈ F, u = x ∨ dist x y ^ 2 < dist u y ^ 2 := by
  rcases hull_raise hx y y with h|⟨u,hu,he⟩
  · exact ⟨x,h,Or.inl rfl⟩
  · unfold powerSum at he
    exact ⟨u,hu,Or.inr (by linarith)⟩

structure Locator (F : Set Plane) (a b c : Plane) : Prop where
  far : ∀ p ∈ F, ∀ q ∈ F, (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨
    dist p q ^ 2 < dist a b ^ 2
  peak : ∀ p ∈ F, p = c ∨ powerSum a b p < powerSum a b c
  off_axis : dist c a ≠ dist c b
  noncollinear : side a b c ≠ 0

namespace Locator
variable {F : Set Plane} {a b c : Plane} (h : Locator F a b c)
include h

theorem ends {x y : Plane} (hx : x ∈ convexHull ℝ F) (hy : y ∈ convexHull ℝ F)
    (he : dist x y = dist a b) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨u,hu,hu'⟩ := hull_farther hx y
  obtain ⟨v,hv,hv'⟩ := hull_farther hy u
  rw [dist_comm y u,dist_comm v u] at hv'
  have hn : dist u v ^ 2 ≤ dist a b ^ 2 := by
    rcases h.far u hu v hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hle
    · exact le_rfl
    · rw [dist_comm]
    · exact hle.le
  have huu : dist x y ^ 2 ≤ dist u y ^ 2 := hu'.elim (by rintro rfl; exact le_rfl) LT.lt.le
  have hvv : dist u y ^ 2 ≤ dist u v ^ 2 := hv'.elim (by rintro rfl; exact le_rfl) LT.lt.le
  have ht := congrArg (· ^ 2) he
  have eu := hu'.resolve_right (by linarith)
  have ev := hv'.resolve_right (by linarith)
  subst u v
  exact or_iff_not_imp_left.mpr fun ha =>
    ((h.far x hu y hv).resolve_left ha).resolve_right (by linarith)

theorem top {x : Plane} (hx : x ∈ convexHull ℝ F)
    (he : powerSum a b x = powerSum a b c) : x = c := by
  rcases hull_raise hx a b with h'|⟨u,hu,hx'⟩
  · exact (h.peak x h').resolve_right he.not_lt
  · rw [he] at hx'
    rcases h.peak u hu with rfl|hl
    · exact False.elim ((lt_irrefl _) hx')
    · exact False.elim (hx'.not_ge hl.le)

theorem rigid (f : Plane ≃ᵢ Plane)
    (ha : f a ∈ convexHull ℝ F) (hb : f b ∈ convexHull ℝ F) (hc : f c ∈ convexHull ℝ F) :
    ∀ p, f p = p := by
  have he := h.ends ha hb (f.isometry.dist_eq _ _)
  have h₁ := f.isometry.dist_eq c a
  have h₂ := f.isometry.dist_eq c b
  have ht : f c = c := by
    apply h.top hc
    unfold powerSum
    rcases he with ⟨e,g⟩|⟨e,g⟩
    · rw [e] at h₁; rw [g] at h₂; rw [h₁,h₂]
    · rw [e] at h₁; rw [g] at h₂; rw [h₁,h₂,add_comm]
  rcases he with ⟨e,g⟩|⟨e,g⟩
  · exact same_motion h.noncollinear f (IsometryEquiv.refl _) e g ht
  · rw [ht,e] at h₁
    exact False.elim (h.off_axis h₁.symm)

end Locator
end Dissections
