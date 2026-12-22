module

public import Dissections.Window
public import Dissections.Markers

/-!
# Diamonds with a prescribed Euclidean diameter

An axis-aligned ℓ¹ ball is the union of two closed triangles. Increasing
its radius by d moves each vertex by d and allows any point to escape
the larger cut by moving another d horizontally.
-/

@[expose] public section
noncomputable section
namespace Dissections.Diamond
open Set Metric Dodecagon.Family

def tax (z p : Plane) := |p 0 - z 0| + |p 1 - z 1|
def body (z : Plane) (s : ℝ) := {p | tax z p ≤ s}
def east (z : Plane) (s : ℝ) := xy (z 0 + s) (z 1)
def west (z : Plane) (s : ℝ) := xy (z 0 - s) (z 1)
def north (z : Plane) (s : ℝ) := xy (z 0) (z 1 + s)
def south (z : Plane) (s : ℝ) := xy (z 0) (z 1 - s)
def upper (z : Plane) (s : ℝ) : Tri Plane := ⟨west z s,east z s,north z s⟩
def lower (z : Plane) (s : ℝ) : Tri Plane := ⟨east z s,west z s,south z s⟩

theorem good (z : Plane) {s : ℝ} (hs : 0 < s) :
    (upper z s).good ∧ (lower z s).good := by
  simp only [Tri.good,upper,lower,east,west,north,south,side,xy_fst,xy_snd]
  constructor <;> nlinarith [sq_pos_of_pos hs]

theorem inside {T : Tri Plane} {p : Plane} (h : T.good) :
    p ∈ T.region ↔ 0 ≤ side T.b T.c p ∧ 0 ≤ side T.c T.a p ∧ 0 ≤ side T.a T.b p :=
  ⟨fun hp => ⟨(Tri.sides h).1 p hp,(Tri.sides h).2.1 p hp,(Tri.sides h).2.2 p hp⟩,
    fun hp => Tri.mem_of_sides h hp.1 hp.2.1 hp.2.2⟩

theorem mesh (z : Plane) {s : ℝ} (hs : 0 < s) :
    body z s = (upper z s).region ∪ (lower z s).region := by
  obtain ⟨h₁,h₂⟩ := good z hs
  ext p
  let x := p 0 - z 0
  let y := p 1 - z 1
  have hu : side (east z s) (north z s) p = s*(s-y-x) ∧
      side (north z s) (west z s) p = s*(s-y+x) ∧
      side (west z s) (east z s) p = s*(2*y) ∧
      side (west z s) (south z s) p = s*(s+y+x) ∧
      side (south z s) (east z s) p = s*(s+y-x) ∧
      side (east z s) (west z s) p = s*(-2*y) := by
    simp only [east,west,north,south,x,y,side,xy_fst,xy_snd]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring
  obtain ⟨a,b,c,d,e,f⟩ := hu
  change |x| + |y| ≤ s ↔ _
  rw [mem_union,inside h₁,inside h₂]
  simp only [upper,lower,a,b,c,d,e,f,mul_nonneg_iff_of_pos_left hs]
  rw [← le_sub_iff_add_le,abs_le]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]; grind
  · rw [abs_of_nonpos h]; grind

theorem polygonal (z : Plane) {s : ℝ} (hs : 0 < s) : Polygonal (body z s) := by
  rw [mesh z hs]
  exact (Polygonal.tri (good z hs).1).overlay (.tri (good z hs).2)

theorem bound {z p : Plane} {s : ℝ} (h : p ∈ body z s) : dist p z ≤ s := by
  refine le_trans ?_ (show tax z p ≤ s from h)
  apply (sq_le_sq₀ dist_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
  rw [euclidean_sq,add_sq,sq_abs,sq_abs]
  linarith [mul_nonneg (abs_nonneg (p 0-z 0)) (abs_nonneg (p 1-z 1))]

theorem self (z : Plane) {s : ℝ} (hs : 0 ≤ s) : z ∈ body z s := by
  simpa [body,tax] using hs

theorem tips (z : Plane) {s : ℝ} (hs : 0 ≤ s) :
    east z s ∈ body z s ∧ west z s ∈ body z s ∧ dist (east z s) (west z s) = 2*s := by
  refine ⟨by simp [body,tax,east,abs_of_nonneg hs],by simp [body,tax,west,abs_of_nonneg hs],?_⟩
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  simp only [euclidean_sq,east,west,xy_fst,xy_snd]; ring

theorem nearby (z : Plane) {s t d : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : |s-t| ≤ d) :
    Nearby (body z s) (body z t) d := by
  have he : dist (east z s) (east z t) = |s-t| ∧ dist (west z s) (west z t) = |s-t| ∧
      dist (north z s) (north z t) = |s-t| ∧ dist (south z s) (south z t) = |s-t| := by
    refine ⟨?_,?_,?_,?_⟩ <;> apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp <;>
      simp only [sq_abs,euclidean_sq,east,west,north,south,xy_fst,xy_snd] <;> ring
  rw [mesh z hs,mesh z ht]
  exact (Tri.nearby (T := upper z s) (U := upper z t)
    (he.2.1.le.trans hd) (he.1.le.trans hd) (he.2.2.1.le.trans hd)).union
    (Tri.nearby (T := lower z s) (U := lower z t)
    (he.1.le.trans hd) (he.2.1.le.trans hd) (he.2.2.2.le.trans hd))

theorem push (z p : Plane) {d : ℝ} (hd : 0 ≤ d) :
    ∃ q, dist p q = d ∧ tax z q = tax z p + d := by
  rcases le_total (z 0) (p 0) with h|h
  · refine ⟨east p d,?_,?_⟩
    · apply (sq_eq_sq₀ dist_nonneg hd).mp
      simp only [euclidean_sq,east,xy_fst,xy_snd]; ring
    · simp only [tax,east,xy_fst,xy_snd]
      rw [abs_of_nonneg (by linarith : 0 ≤ p 0 + d - z 0),abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  · refine ⟨west p d,?_,?_⟩
    · apply (sq_eq_sq₀ dist_nonneg hd).mp
      simp only [euclidean_sq,west,xy_fst,xy_snd]; ring
    · simp only [tax,west,xy_fst,xy_snd]
      rw [abs_of_nonpos (by linarith : p 0 - d - z 0 ≤ 0),abs_of_nonpos (sub_nonpos.mpr h)]
      ring

end Dissections.Diamond
