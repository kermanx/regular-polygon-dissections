module

public import Dissections.ExchangeRegion

/-!
# A disk with explicit radius for arbitrary polygonal designs

The barycentric coordinates of the chosen point in CBD are
(6/10, 3/10, 1/10). The closed disk of radius |CB|/12 about it
fits inside the half-cap and misses its reflection in the bisector.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family
open Set Metric

def center := along triangle.a (along triangle.b triangle.c (1/4)) (2/5)
def radius := length/12
def disk := closedBall center radius

theorem radius_pos : 0 < radius := div_pos equilateral.1 (by norm_num)

theorem center_gap : dist center (flipBD center) = length / 5 := by
  have he : center - flipBD center = (1/5:ℝ) • (triangle.b - triangle.c) := by
    simp only [center,along_map,flip_vertices.1,flip_vertices.2.1,flip_vertices.2.2]
    apply xy_ext <;> simp [along] <;> ring
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/5),
    ← dist_eq_norm,equilateral.2.2]
  ring

theorem disks_disjoint : Disjoint disk (flipBD '' disk) := by
  apply disjoint_left.mpr
  rintro _ hp ⟨q,hq,rfl⟩
  have hl := dist_triangle center (flipBD q) (flipBD center)
  rw [center_gap,dist_comm center,flipBD.isometry.dist_eq] at hl
  change dist (flipBD q) center ≤ length/12 at hp
  change dist q center ≤ length/12 at hq
  linarith [equilateral.1]

theorem area_lower : 5 * length^2 ≤ 6 * altitude := by
  have h := determinant_sq triangle.a triangle.b triangle.c
  rw [side_cycle,← show altitude = side triangle.b triangle.c triangle.a by rfl,
    equilateral.2.1,equilateral.2.2,← show length = dist triangle.a triangle.b by rfl] at h
  apply (sq_le_sq₀ (by positivity) (by have := altitude_pos; positivity)).mp
  linarith [sq_nonneg (length ^ 2)]

theorem side_bound (a b p q : Plane) :
    side a b p - side a b q ≤ dist a b * dist p q := by
  apply le_trans (le_abs_self _)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg dist_nonneg dist_nonneg)).mp
  rw [sq_abs,mul_pow,euclidean_sq,euclidean_sq]
  unfold side
  nlinarith only [sq_nonneg ((b 0-a 0)*(q 0-p 0)+(b 1-a 1)*(q 1-p 1))]

theorem disk_sub : disk ⊆ chip (1/2) := by
  intro p hp
  change dist p center ≤ length/12 at hp
  let T := triangle.cap (1/2)
  have hg : T.good := (Tri.cut triangle_good (by norm_num : (0:ℝ) < 1/2) (by norm_num)).1
  have h (a b : Plane) (hab : dist a b = (1/2)*length)
      (he : altitude/20 ≤ side a b center) : 0 ≤ side a b p := by
    have hs := side_bound a b center p
    rw [dist_comm center,hab] at hs
    linarith [area_lower,mul_le_mul_of_nonneg_left hp equilateral.1.le]
  have hh : side T.b T.c center = altitude/20 ∧
      side T.c T.a center = 3 * altitude/20 ∧ side T.a T.b center = altitude/20 := by
    simp only [T,Tri.cap,center,altitude,side,along,add_f,smul_f]
    constructor
    · ring
    · constructor <;> ring
  refine Tri.mem_of_sides hg (h T.b T.c ?_ hh.1.ge) (h T.c T.a ?_ ?_)
    (h T.a T.b ?_ hh.2.2.ge)
  · rw [show T.b = along triangle.a triangle.b (1/2) by rfl,
      show T.c = along triangle.a triangle.c (1/2) by rfl,along_dist _ _ _ (by norm_num),
      equilateral.2.2]
  · rw [dist_comm]
    exact (along_dist_start _ _ (by norm_num : (0:ℝ) ≤ 1/2)).trans
      (congrArg ((1/2:ℝ)*·) equilateral.2.1)
  · linarith [hh.2.1,altitude_pos]
  · exact along_dist_start _ _ (by norm_num : (0:ℝ) ≤ 1/2)

def window := closedBall (mirror center) radius

theorem window_eq : window = mirror '' disk := by
  ext p
  constructor
  · intro hp
    refine ⟨mirror.symm p,?_,mirror.apply_symm_apply p⟩
    change dist (mirror.symm p) center ≤ radius
    rw [← mirror.isometry.dist_eq,mirror.apply_symm_apply]
    exact hp
  · rintro ⟨q,hq,rfl⟩
    change dist (mirror q) (mirror center) ≤ radius
    rw [mirror.isometry.dist_eq]
    exact hq

end Dissections.Dodecagon.Family
