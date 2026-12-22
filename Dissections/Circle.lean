module

public import Dissections.Regular
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# A check of the target independent of any coordinate table

For every n, the n listed points are distinct, are exactly the extreme points
of their convex hull, and the distance between two vertices depends only on
their cyclic index difference. This includes every side and every diagonal.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Real Set

def arg {n : ℕ} (i : Fin n) := 2 * π * (i.val : ℝ) / n

theorem arg_bounds {n : ℕ} (i : Fin n) : 0 ≤ arg i ∧ arg i < 2 * π := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  exact ⟨by unfold arg; positivity, (div_lt_iff₀ hn).mpr (by gcongr)⟩

theorem unit_radius {n : ℕ} (i : Fin n) : dist (vertexOnCircle n i) 0 = 1 := by
  rw [dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow]
  exact cos_sq_add_sin_sq (arg i)

theorem chord_sq {n : ℕ} (i j : Fin n) :
    dist (vertexOnCircle n i) (vertexOnCircle n j) ^ 2 =
      2 - 2 * cos (arg i - arg j) := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,cos_sub]
  change (cos (arg i) - cos (arg j))^2 + (sin (arg i) - sin (arg j))^2 = _
  linear_combination cos_sq_add_sin_sq (arg i) + cos_sq_add_sin_sq (arg j)

theorem distinct_vertices (n : ℕ) : Function.Injective (vertexOnCircle n) := by
  intro i j he
  obtain ⟨hi,hi'⟩ := arg_bounds i
  obtain ⟨hj,hj'⟩ := arg_bounds j
  have hd := chord_sq i j
  rw [he,dist_self] at hd
  have hc : cos (arg i - arg j) = 1 := by linarith
  have hz := (cos_eq_one_iff_of_lt_of_lt
    (by linarith : -(2*π) < arg i - arg j) (by linarith)).mp hc
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hi' : (i.val : ℝ) = j.val := by
    have h := sub_eq_zero.mp hz
    unfold arg at h
    exact mul_left_cancel₀ (by positivity : 2 * π ≠ 0) ((div_left_inj₀ hn.ne').mp h)
  exact Fin.ext (by exact_mod_cast hi')

theorem extreme_vertices (n : ℕ) :
    (regularPolygon n).extremePoints ℝ = range (vertexOnCircle n) := by
  have hs : range (vertexOnCircle n) ⊆ Metric.sphere (0 : Plane) 1 := by
    rintro _ ⟨i,rfl⟩
    exact unit_radius i
  have hb : regularPolygon n ⊆ Metric.closedBall (0 : Plane) 1 :=
    convexHull_min (hs.trans Metric.sphere_subset_closedBall) (convex_closedBall _ _)
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  intro p hp
  exact inter_extremePoints_subset_extremePoints_of_subset hb
    ⟨subset_convexHull ℝ _ hp,
      StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _ (hs hp)⟩

theorem cyclic_chords {n : ℕ} (i r : Fin n) :
    dist (vertexOnCircle n (i + r)) (vertexOnCircle n i) ^ 2 =
      2 - 2 * cos (arg r) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  rw [chord_sq]
  unfold arg
  rw [Fin.val_add_eq_ite]
  split
  next h =>
    rw [Nat.cast_sub h,Nat.cast_add]
    rw [show 2 * π * ((i.val : ℝ) + r.val - n) / n - 2 * π * i.val / n =
        2 * π * r.val / n - 2 * π by field_simp; ring, cos_sub_two_pi]
  next =>
    rw [Nat.cast_add]
    rw [show 2 * π * ((i.val : ℝ) + r.val) / n - 2 * π * i.val / n =
        2 * π * r.val / n by ring]

theorem equal_chords {n : ℕ} (i j r : Fin n) :
    dist (vertexOnCircle n (i+r)) (vertexOnCircle n i) =
      dist (vertexOnCircle n (j+r)) (vertexOnCircle n j) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,cyclic_chords,cyclic_chords]

end Dissections
