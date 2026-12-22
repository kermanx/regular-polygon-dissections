module

public import Dissections.ExchangeRegion

/-!
# Symmetric triangles of adjustable thickness

The height controls separation, the width controls the diameter.
The resulting component diameters may repeat. All coordinates are affine
combinations of the original three points C, B, D.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family.Slivers
open Set Metric

/-- Barycentric coordinates 1-t, t/2-u, t/2+u in the order C, B, D. -/
def point (t u : ℝ) : Plane :=
  along (along triangle.a triangle.b (t-2*u)) (along triangle.a triangle.c (t+2*u)) (1/2)

/-- Apex closer to C, two base corners at common height t. -/
def cut (t u h : ℝ) : Tri Plane := ⟨point (t-h) 0,point t (-u),point t u⟩

theorem reflect_point (t u : ℝ) : flipBD (point t u) = point t (-u) := by
  simp only [point,along_map,flip_vertices.1,flip_vertices.2.1,flip_vertices.2.2]
  apply xy_ext <;> simp only [along,smul_f,add_f] <;> ring

theorem reflect_cut (t u h : ℝ) :
    flipBD '' (cut t u h).region = (cut t u h).region := by
  rw [Tri.image_region,← Tri.swap_region]
  simp only [Tri.map,Tri.swap,cut,reflect_point,neg_neg,neg_zero]

set_option maxHeartbeats 800000 in
theorem good {t u h : ℝ} (hu : 0 < u) (hh : 0 < h) : (cut t u h).good := by
  have he : side (point (t-h) 0) (point t (-u)) (point t u) = 2*u*h*altitude := by
    simp only [point,altitude,along,side,smul_f,add_f]
    ring
  change 0 < side (point (t-h) 0) (point t (-u)) (point t u)
  rw [he]
  exact mul_pos (mul_pos (by positivity) hh) altitude_pos

theorem width (t u v : ℝ) : dist (point t u) (point t v) = |u-v| * length := by
  have he : point t u - point t v = (u-v) • (triangle.c - triangle.b) := by
    apply xy_ext <;> simp only [point,along,smul_f,sub_f,add_f] <;> ring
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,← dist_eq_norm,dist_comm,
    equilateral.2.2]

theorem axis (t : ℝ) :
    point t 0 = along triangle.a (along triangle.b triangle.c (1/2)) t := by
  apply xy_ext <;> simp only [point,along,smul_f,add_f] <;> ring

theorem axis_short :
    dist triangle.a (along triangle.b triangle.c (1/2)) ≤ length := by
  have hd := Tri.diam_eq (T := triangle) (d := length) rfl equilateral.2.1 equilateral.2.2
  refine le_trans (dist_le_diam_of_mem triangle.compact.isBounded triangle.member_a ?_) hd.le
  exact along_mem (convex_convexHull ℝ _) triangle.member_b triangle.member_c
    (by norm_num) (by norm_num)

theorem diameter {t u h : ℝ} (hh : 0 < h) (hhu : h ≤ u) :
    diam (cut t u h).region = 2*u*length := by
  have h₀ : 0 < u := hh.trans_le hhu
  have h₁ : dist (cut t u h).b (cut t u h).c = 2*u*length := by
    change dist (point t (-u)) (point t u) = _
    rw [width,abs_of_neg (by linarith : -u-u < 0)]
    ring
  have h₂ (v : ℝ) (hv : |v| = u) : dist (point (t-h) 0) (point t v) ≤ 2*u*length := by
    refine le_trans (dist_triangle _ (point t 0) _) ?_
    rw [width,zero_sub,abs_neg,hv,axis,axis,along_change,abs_of_neg (by linarith : t-h-t < 0),
      show -(t-h-t) = h by ring]
    have le := mul_le_mul hhu axis_short dist_nonneg h₀.le
    linarith
  have hb : dist (cut t u h).a (cut t u h).b ≤ 2*u*length :=
    h₂ (-u) (by rw [abs_neg,abs_of_pos h₀])
  have hc : dist (cut t u h).a (cut t u h).c ≤ 2*u*length := h₂ u (abs_of_pos h₀)
  refine le_antisymm ?_ (h₁.ge.trans (dist_le_diam_of_mem
    (cut t u h).compact.isBounded (cut t u h).member_b (cut t u h).member_c))
  rw [Tri.region,convexHull_diam]
  have hp : 0 ≤ 2*u*length := h₁ ▸ dist_nonneg
  apply diam_le_of_forall_dist_le hp
  intro x hx y hy
  simp only [mem_insert_iff,mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    simp [dist_comm (cut t u h).b (cut t u h).a,
      dist_comm (cut t u h).c (cut t u h).a,dist_comm (cut t u h).c (cut t u h).b,h₁,hb,hc,hp]

theorem level (t u : ℝ) : height (point t u) = t*altitude := by
  rw [point,along,height_combo _ _ _ _ (sub_add_cancel _ _),
    (height_along _).1,(height_along _).2]
  ring

theorem levels {t u h : ℝ} (hh : 0 < h) {p : Plane} (hp : p ∈ (cut t u h).region) :
    (t-h)*altitude ≤ height p ∧ height p ≤ t*altitude := by
  let H := {p : Plane | (t-h)*altitude ≤ height p ∧ height p ≤ t*altitude}
  have cv : Convex ℝ H := by
    intro p hp q hq a b ha hb he
    change (t-h)*altitude ≤ height _ ∧ height _ ≤ t*altitude
    rw [height_combo _ _ _ _ he]
    constructor
    · exact le_trans (le_of_eq (by rw [← add_mul,he,one_mul]))
        (add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb))
    · exact le_trans
        (add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb))
        (by rw [← add_mul,he,one_mul])
  have hl : (t-h)*altitude ≤ t*altitude :=
    mul_le_mul_of_nonneg_right (by linarith) altitude_pos.le
  have top (v : ℝ) : point t v ∈ H := by
    change _ ≤ height (point t v) ∧ height (point t v) ≤ _
    rw [level]
    exact ⟨hl,le_rfl⟩
  have low : point (t-h) 0 ∈ H := by
    change _ ≤ height (point (t-h) 0) ∧ height (point (t-h) 0) ≤ _
    rw [level]
    exact ⟨le_rfl,hl⟩
  exact Tri.hull_sub cv low (top (-u)) (top u) hp

end Dissections.Dodecagon.Family.Slivers
