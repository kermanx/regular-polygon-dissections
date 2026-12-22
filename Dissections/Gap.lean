module

public import Dissections.Bands

/-!
# Numerical separation for the varying layers

The old tile and the reflected half-cap have a uniform gap of at least
1/48 in circumradius units. Between concentric layers a change of 2h
in the homothety factor gives a gap of at least h times the edge length.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family
open Set Metric

theorem euclidean_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp

theorem coordinate_bounds (p q : Plane) :
    |p 0 - q 0| ≤ dist p q ∧ |p 1 - q 1| ≤ dist p q := by
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp <;>
    rw [sq_abs,euclidean_sq] <;> linarith [sq_nonneg (p 0 - q 0),sq_nonneg (p 1 - q 1)]

def leftOf (p : Pt) := Quad.nn 3 ((Quad.ofInt 0).sub p.x)
def below (p : Pt) := Quad.nn 3 ((Quad.ofInt 18).sub p.y)
def diagonal (p : Pt) := Quad.nn 3 ((Quad.ofInt 9).sub (p.y.sub p.x))
def allThree (f : Pt → Bool) (t : Tri Pt) : Bool := f t.a && f t.b && f t.c

theorem fence :
    prototype.all (fun T => allThree leftOf T || allThree below T || allThree diagonal T) = true := by
  decide +kernel

theorem hull_upper (k : ℝ) (f : Plane → ℝ)
    (hf : ∀ (p q : Plane) (s t : ℝ), f (s • p + t • q) = s * f p + t * f q)
    (g : Pt → Bool) (hg : ∀ p, g p = true → f (grid.read p) ≤ k)
    {T : Tri Pt} (h : allThree g T = true) :
    ∀ x ∈ (T.map grid.read).region, f x ≤ k := by
  have hc : Convex ℝ {p : Plane | f p ≤ k} := by
    intro p hp q hq s t hs ht hst
    change f _ ≤ k
    rw [hf]
    calc
      _ ≤ s*k + t*k := add_le_add (mul_le_mul_of_nonneg_left hp hs) (mul_le_mul_of_nonneg_left hq ht)
      _ = _ := by rw [← add_mul,hst,one_mul]
  simp only [allThree,Bool.and_eq_true] at h
  exact fun _ hp => Tri.hull_sub hc (hg _ h.1.1) (hg _ h.1.2) (hg _ h.2) hp

theorem proto_side {p : Plane} (hp : p ∈ proto) :
    p 0 ≤ 0 ∨ p 1 ≤ 3/4 ∨ p 1 - p 0 ≤ 3/8 := by
  obtain ⟨T,hT,hp⟩ := hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hT
  have hs := List.all_eq_true.mp fence t ht
  simp only [Bool.or_eq_true] at hs
  rcases hs with (h|h)|h
  · left
    refine hull_upper 0 (fun p => p 0) (fun _ _ _ _ => rfl) leftOf ?_ h p hp
    intro q hq
    have hh := Quad.nn_val (d := 3) (by decide) (x := (Quad.ofInt 0).sub q.x) hq
    norm_num [Chart.read,grid] at hh ⊢
    linarith
  · right; left
    refine hull_upper (3/4) (fun p => p 1) (fun _ _ _ _ => rfl) below ?_ h p hp
    intro q hq
    have hh := Quad.nn_val (d := 3) (by decide) (x := (Quad.ofInt 18).sub q.y) hq
    norm_num [Chart.read,grid] at hh ⊢
    linarith
  · right; right
    refine hull_upper (3/8) (fun p => p 1 - p 0) (by intros; simp only [add_f,smul_f]; ring)
      diagonal ?_ h p hp
    intro q hq
    have hh := Quad.nn_val (d := 3) (by decide) (x := (Quad.ofInt 9).sub (q.y.sub q.x)) hq
    norm_num [Chart.read,grid] at hh ⊢
    linarith

theorem mirror_side {q : Plane} (hq : q ∈ mirror '' chip (1/2)) :
    1/4 ≤ q 0 ∧ 4/5 ≤ q 1 ∧ 5/12 ≤ q 1 - q 0 := by
  rw [mirror_half] at hq
  let S := {p : Plane | 1/4 ≤ p 0 ∧ 4/5 ≤ p 1 ∧ 5/12 ≤ p 1 - p 0}
  have hc : Convex ℝ S := by
    rintro p ⟨h₁,h₂,h₃⟩ q ⟨g₁,g₂,g₃⟩ s t hs ht hst
    have aux (a b k : ℝ) (ha : k ≤ a) (hb : k ≤ b) : k ≤ s*a + t*b := by
      calc
        _ = s*k + t*k := by rw [← add_mul,hst,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
    exact ⟨aux _ _ _ h₁ g₁,aux _ _ _ h₂ g₂,by
      simp only [add_f,smul_f]; linarith only [aux _ _ _ h₃ g₃]⟩
  have h : Real.sqrt 3 ≤ 1733/1000 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have l : (1732:ℝ)/1000 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  apply (show (halfCode.map fine.read).region ⊆ S from ?_) hq
  apply Tri.hull_sub hc <;>
    norm_num [S,halfCode,Tri.map,fine,grid,Chart.read,pt,Quad.val] <;>
    repeat' (first | constructor | linarith only [h,l])

theorem length_small : length ≤ 1/6 := by
  rw [length_exact,div_le_iff₀ (by positivity : 0 < Real.sqrt 6)]
  have aux (a : ℝ) (ha : 0 ≤ a) : 0 ≤ Real.sqrt a ∧ Real.sqrt a ^ 2 = a :=
    ⟨Real.sqrt_nonneg _,Real.sq_sqrt ha⟩
  have h : (5:ℝ)/3 ≤ Real.sqrt 3 := by nlinarith [(aux 3 (by norm_num)).1,(aux 3 (by norm_num)).2]
  have l : (2:ℝ) ≤ Real.sqrt 6 := by nlinarith [(aux 6 (by norm_num)).1,(aux 6 (by norm_num)).2]
  linarith

theorem outside_distance (p) (hp : p ∈ proto) (q) (hq : q ∈ mirror '' chip (1/2)) :
    1/48 ≤ dist p q := by
  obtain ⟨h₁,h₂,h₃⟩ := mirror_side hq
  obtain ⟨a,b⟩ := coordinate_bounds p q
  rw [abs_le] at a b
  rcases proto_side hp with h|h|h <;> linarith

/-- Double area squared, written only in terms of distances. -/
theorem determinant_sq (p q r : Plane) :
    4 * side p q r ^ 2 =
      4 * dist p q ^ 2 * dist p r ^ 2 -
      (dist p q ^ 2 + dist p r ^ 2 - dist q r ^ 2) ^ 2 := by
  simp only [euclidean_sq,side]
  ring

theorem altitude_bound : length ^ 2 ≤ 2 * altitude := by
  have h := determinant_sq triangle.a triangle.b triangle.c
  rw [side_cycle,← show altitude = side triangle.b triangle.c triangle.a by rfl,
    equilateral.2.1,equilateral.2.2,← show length = dist triangle.a triangle.b by rfl] at h
  apply (sq_le_sq₀ (sq_nonneg _) (by have := altitude_pos; positivity)).mp
  linarith [sq_nonneg (length ^ 2)]

theorem height_lipschitz (p q : Plane) :
    height p - height q ≤ length * dist p q := by
  have hh (a b : Plane) : (side a b q - side a b p)^2 +
      ((b 0-a 0)*(q 0-p 0)+(b 1-a 1)*(q 1-p 1))^2 =
      (dist a b * dist p q)^2 := by
    rw [mul_pow,euclidean_sq,euclidean_sq]
    unfold side
    ring
  have he := hh triangle.b triangle.c
  rw [equilateral.2.2] at he
  rw [height,height,sub_sub_sub_cancel_left]
  apply le_trans (le_abs_self _)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg equilateral.1.le dist_nonneg)).mp
  rw [sq_abs,← he]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Positive gaps between consecutive layers, uniform in their variable edges. -/
theorem layer_distance {a b c h : ℝ} (ha : 0 < a) (hb : 0 < b) (hbc : b < c)
    (hh : 0 < h) (hab : a + 2*h ≤ b) (p) (hp : p ∈ band b c) (q) (hq : q ∈ chip a) :
    h * length ≤ dist p q := by
  apply le_of_mul_le_mul_left _ equilateral.1
  have h₁ := mul_le_mul_of_nonneg_right hab altitude_pos.le
  have h₂ := mul_le_mul_of_nonneg_left altitude_bound hh.le
  linarith only [h₁,h₂,chip_low ha q hq,band_high hb hbc p hp,height_lipschitz p q]

end Dissections.Dodecagon.Family
