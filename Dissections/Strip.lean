module

public import Dissections.Diamond

/-!
# A row of separated diamonds

The common window accommodates finitely many marks with distinct
radius ranges. Integer multiples are chosen only to leave generous
margins between the marks and the boundary of the window.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family.Strip
open Set Metric Diamond

def R (n : ℕ) := 1 / (8192*((n:ℝ)+1))
def step (n : ℕ) := R n / (4*((n:ℝ)+1))
def spot {n : ℕ} (i : Fin n) := east (mirror center) (20 * i.val * R n)
def drawing {n : ℕ} (p : Fin n → ℝ) := ⋃ i, body (spot i) (label (step n) p i)

variable {n : ℕ} {p q : Fin n → ℝ}

theorem R_pos (n : ℕ) : 0 < R n := div_pos one_pos (by positivity)
theorem step_pos (n : ℕ) : 0 < step n := div_pos (R_pos n) (by positivity)
theorem step_eq (n : ℕ) : step n = 1 / (32768 * ((n:ℝ)+1)^2) := by
  rw [step,R]
  field_simp
  ring

theorem room_bound (n : ℕ) : 64*((n:ℝ)+1)*R n ≤ radius := by
  have h₁ : Real.sqrt 3 ≤ 7/4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₂ : Real.sqrt 6 ≤ 5/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have he : 64*((n:ℝ)+1)*R n = 1/128 := by
    rw [R]
    field_simp
    ring
  rw [he,radius,length_exact,le_div_iff₀ (by norm_num : (0:ℝ) < 12),
    le_div_iff₀ (by positivity : 0 < Real.sqrt 6)]
  linarith

theorem R_bound (n : ℕ) : 64 * R n ≤ radius :=
  (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    (64:ℝ) ≤ 64*((n:ℝ)+1)) (R_pos n).le).trans (room_bound n)

theorem small (n : ℕ) : 12 * R n ≤ 1/48 := by
  have h := R_bound n
  rw [radius] at h
  linarith [length_small]

theorem step_le (n : ℕ) : step n ≤ R n := by
  rw [step,div_le_iff₀ (by positivity : 0 < 4*((n:ℝ)+1))]
  nlinarith [R_pos n,Nat.cast_nonneg (α := ℝ) n]

theorem label_bounds (hp : InBox (step n) p) (i : Fin n) :
    0 < label (step n) p i ∧ label (step n) p i ≤ R n := by
  have h := step_pos n
  have he : 4*((n:ℝ)+1)*step n = R n := mul_div_cancel₀ _ (by positivity)
  have hi : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  unfold label
  refine ⟨add_pos_of_pos_of_nonneg (by positivity) (hp i).1,?_⟩
  linarith [(hp i).2,mul_le_mul_of_nonneg_right hi.le h.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.le]

theorem spacing {i j : Fin n} (h : i ≠ j) : 20 * R n ≤ dist (spot i) (spot j) := by
  have h' := (coordinate_bounds (spot i) (spot j)).1
  apply le_trans _ h'
  simp only [spot,east,xy_fst]
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => h (Fin.ext e)) with e|e
  · have e' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast e
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_right e' (R_pos n).le]
  · have e' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast e
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right e' (R_pos n).le]

theorem room (i : Fin n) {x : Plane} (h : dist x (spot i) ≤ 2*R n) : x ∈ window := by
  have hi : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have hd : dist (spot i) (mirror center) ≤ 20 * i.val * R n :=
    bound (tips (mirror center) (show 0 ≤ 20 * (i.val:ℝ) * R n by have := R_pos n; positivity)).1
  change dist x (mirror center) ≤ radius
  linarith [room_bound n,R_pos n,mul_le_mul_of_nonneg_right hi.le (R_pos n).le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (R_pos n).le,dist_triangle x (spot i) (mirror center)]

theorem near (hp : InBox (step n) p) {x : Plane} {i : Fin n}
    (hx : x ∈ body (spot i) (label (step n) p i)) : dist x (spot i) ≤ R n :=
  (bound hx).trans (label_bounds hp i).2

theorem fits (hp : InBox (step n) p) : drawing p ⊆ window := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact room i ((near hp hi).trans (by linarith [R_pos n]))

theorem poly (hp : InBox (step n) p) : Polygonal (drawing p) := by
  let D (i : Fin n) := body (spot i) (label (step n) p i)
  have hp' (I : Finset (Fin n)) : Polygonal (⋃ i ∈ I, D i) := by
    induction I using Finset.induction_on with
    | empty => simpa using Polygonal.empty
    | @insert i I _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (polygonal _ (label_bounds hp i).1).overlay ih
  simpa [drawing,D] using hp' Finset.univ

theorem sparse (hp : InBox (step n) p) (x) (hx : x ∈ drawing p) (y) (hy : y ∈ drawing p) :
    dist x y ≤ 2*R n ∨ 18*R n ≤ dist x y := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  have h₁ := near hp hi
  have h₂ := near hp hj
  by_cases h : i = j
  · subst j
    left; linarith [dist_triangle x (spot i) y,dist_comm y (spot i)]
  · right
    linarith [spacing h,dist_triangle (spot i) x (spot j),dist_triangle x y (spot j),
      dist_comm x (spot i)]

theorem upper_bound (hp : InBox (step n) p) (hq : InBox (step n) q) :
    Nearby (drawing p) (drawing q) (dist p q) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hd : |label (step n) p i - label (step n) q i| ≤ dist p q := by
    simpa only [Real.dist_eq,label,add_sub_add_left_eq_sub] using dist_le_pi_dist p q i
  obtain ⟨y,hy,he⟩ := Diamond.nearby _ (label_bounds hp i).1 (label_bounds hq i).1 hd x hi
  exact ⟨y,mem_iUnion.mpr ⟨i,hy⟩,he⟩

theorem escape (hp : InBox (step n) p) (hq : InBox (step n) q) :
    Nearby (window \ drawing p) (window \ drawing q) (dist p q) := by
  rintro x ⟨hw,hx⟩
  by_cases h : x ∈ drawing q
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨y,he,ht⟩ := push (spot i) x (dist_nonneg (x := p) (y := q))
    have hy : dist y (spot i) ≤ 2*R n := by
      linarith [dist_triangle y x (spot i),dist_comm x y,near hq hi,step_le n,
        hp.dist_le hq (step_pos n).le]
    refine ⟨y,⟨room i hy,?_⟩,he.le⟩
    intro hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    by_cases hij : i = j
    · subst j
      have h' : label (step n) p i < tax (spot i) x :=
        lt_of_not_ge fun e => hx (mem_iUnion.mpr ⟨i,e⟩)
      change tax (spot i) y ≤ label (step n) q i at hj
      have h'' := dist_le_pi_dist p q i
      rw [Real.dist_eq,abs_le] at h''
      unfold label at h' hj
      linarith [h''.1]
    · linarith [near hq hj,spacing hij,dist_triangle (spot i) y (spot j),dist_comm y (spot i),R_pos n]
  · exact ⟨x,⟨hw,h⟩,by rw [dist_self]; exact dist_nonneg⟩

end Dissections.Dodecagon.Family.Strip
