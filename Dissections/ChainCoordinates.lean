module

public import Dissections.SliverPacking

/-! # Coordinates on the symmetry axis of the exchangeable triangle -/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family.Chain
open Set Metric Slivers

def level (p : Plane) := height p / altitude
def offset (p : Plane) :=
  (side triangle.a triangle.b p - side triangle.c triangle.a p) / (2*altitude)

theorem level_point (t u : ℝ) : level (point t u) = t := by
  rw [level,Slivers.level,mul_div_cancel_right₀ _ altitude_pos.ne']

theorem offset_point (t u : ℝ) : offset (point t u) = u := by
  apply (div_eq_iff (show 2*altitude ≠ 0 from (mul_pos two_pos altitude_pos).ne')).mpr
  simp only [point,altitude,along,side,smul_f,add_f]
  ring

theorem point_coords (t u : ℝ) (i : Fin 2) :
    point t u i = (1-t)*triangle.a i+(t/2-u)*triangle.b i+(t/2+u)*triangle.c i := by
  simp only [point,along,smul_f,add_f]
  ring

set_option maxHeartbeats 600000 in
theorem recover (p : Plane) : point (level p) (offset p) = p := by
  have h (i : Fin 2) : point (level p) (offset p) i = p i := by
    rw [point_coords,level,offset,height,← show altitude = side triangle.b triangle.c triangle.a from rfl]
    apply mul_right_cancel₀ altitude_pos.ne'
    have hp := altitude_pos
    have he := area_sum triangle.a triangle.b triangle.c p
    have hf := coord_area triangle.a triangle.b triangle.c p i
    rw [side_cycle triangle.a triangle.b triangle.c] at he hf
    change _ = altitude at he
    change _ = p i * altitude at hf
    field_simp
    linear_combination 2 * hf - (triangle.b i + triangle.c i) * he
  exact xy_ext (h 0) (h 1)

theorem along_point (s t x y k : ℝ) :
    along (point s x) (point t y) k =
    point ((1-k)*s+k*t) ((1-k)*x+k*y) := by
  apply xy_ext <;> simp only [along,smul_f,add_f,point_coords] <;> ring

theorem continuous_level : Continuous level :=
  (continuous_const.sub (side_cont _ _)).div_const _

theorem continuous_offset : Continuous offset :=
  ((side_cont _ _).sub (side_cont _ _)).div_const _

theorem continuous_point {X : Type*} [TopologicalSpace X] {t u : X → ℝ}
    (ht : Continuous t) (hu : Continuous u) : Continuous fun x => point (t x) (u x) := by
  unfold point along
  fun_prop

theorem at_zero : point 0 0 = triangle.a := by
  apply xy_ext <;> simp [point_coords]

theorem abs_distance (t u v : ℝ) : dist (point t u) (point t v) = |u-v| * length :=
  width t u v

theorem affine_level (x y : Plane) (s t : ℝ) (hs : s+t = 1) :
    level (s • x + t • y) = s*level x + t*level y := by
  simp only [level,height_combo _ _ _ _ hs]
  ring

theorem affine_offset (x y : Plane) (s t : ℝ) (hs : s+t = 1) :
    offset (s • x + t • y) = s*offset x + t*offset y := by
  simp only [offset,side_combo _ _ _ _ hs]
  ring

end Dissections.Dodecagon.Family.Chain
