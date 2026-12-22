module

public import Dissections.Kite
public import Dissections.Window
public import Dissections.CubeLayers

/-! # Equal vertical steps with a single narrow starting rhombus -/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family.Chain
open Set Metric Slivers

def pitch (n : ℕ) := 1 / (32*((n:ℝ)+1))
def capWidth (n : ℕ) := pitch n * length / 4
def site {n : ℕ} (i : Fin (n+1)) := (2*(i.val:ℝ)+1)*pitch n
def spread {n : ℕ} (p : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (pitch n/4) fun i => pitch n + p i / length

def piece {n : ℕ} (p : Fin n → ℝ) (i : Fin (n+1)) := kite (site i) (pitch n) (spread p i)
def row {n : ℕ} (p : Fin n → ℝ) := ⋃ i, piece p i
def tent {n : ℕ} (i : Fin (n+1)) (t : ℝ) := max 0 (1 - |t - site i| / pitch n)
def profile {n : ℕ} (p : Fin n → ℝ) (t : ℝ) := ∑ i, spread p i * tent i t

variable {n : ℕ} {p q : Fin n → ℝ} {t u : ℝ} {i j : Fin (n+1)}

theorem pitch_pos (n : ℕ) : 0 < pitch n := by unfold pitch; positivity
theorem capWidth_pos (n : ℕ) : 0 < capWidth n :=
  div_pos (mul_pos (pitch_pos n) equilateral.1) (by norm_num)
theorem site_zero (n : ℕ) : site (0 : Fin (n+1)) = pitch n := by simp [site]
theorem site_last (n : ℕ) : site (Fin.last n) + pitch n = 1 / 16 := by
  simp only [site,Fin.val_last,pitch]
  field_simp
  ring

theorem site_step (i : Fin n) : site i.succ = site i.castSucc + 2*pitch n := by
  simp only [site,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring

theorem site_lt (h : i < j) : site i + 2*pitch n ≤ site j := by
  have e : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  unfold site
  linarith only [mul_le_mul_of_nonneg_right e (pitch_pos n).le]

theorem site_range (i : Fin (n+1)) :
    pitch n ≤ site i ∧ site i + pitch n ≤ 1/16 := by
  have h : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have f : (i.val:ℝ) ≤ n := by exact_mod_cast h
  have e := site_last n
  simp only [site,Fin.val_last] at e ⊢
  constructor
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) (pitch_pos n).le]
  · linarith only [e,mul_le_mul_of_nonneg_right f (pitch_pos n).le]

theorem site_cover (ht : t ∈ Icc (0:ℝ) (1/16)) :
    ∃ i : Fin (n+1), |t-site i| ≤ pitch n := by
  by_contra! h
  have e : ∀ i : Fin (n+1), site i + pitch n < t := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have hh := h 0
      rw [lt_abs,site_zero] at hh
      rw [site_zero]
      rcases hh with f|f <;> linarith only [f,ht.1]
    | succ i ih =>
      have hh := h i.succ
      rw [lt_abs,site_step] at hh
      rw [site_step]
      rcases hh with f|f <;> linarith only [f,ih]
  exact (e (Fin.last n)).not_ge (by rw [site_last]; exact ht.2)

theorem site_unique (ht : |t-site i| ≤ pitch n) (hu : |t-site j| < pitch n) : i = j := by
  obtain ⟨a,b⟩ := abs_le.mp ht
  obtain ⟨c,d⟩ := abs_lt.mp hu
  rcases lt_trichotomy i j with e|e|e
  · linarith only [site_lt e,b,c]
  · exact e
  · linarith only [site_lt e,a,d]

theorem spread_zero (p : Fin n → ℝ) : spread p 0 = pitch n/4 := rfl
theorem spread_succ (p : Fin n → ℝ) (i : Fin n) :
    spread p i.succ = pitch n + p i / length := by simp [spread]

theorem spread_ge (hp : InBox (capWidth n) p) (i : Fin n) :
    pitch n ≤ spread p i.succ := by
  rw [spread_succ]
  exact le_add_of_nonneg_right (div_nonneg (hp i).1 equilateral.1.le)

theorem spread_pos (hp : InBox (capWidth n) p) (i : Fin (n+1)) : 0 < spread p i := by
  cases i using Fin.cases with
  | zero => rw [spread_zero]; exact div_pos (pitch_pos n) (by norm_num)
  | succ i => exact (pitch_pos n).trans_le (spread_ge hp i)

theorem slope (hp : InBox (capWidth n) p) (i : Fin (n+1)) :
    spread p i ≤ (5/12) * site i := by
  have hh := pitch_pos n
  cases i using Fin.cases with
  | zero => rw [spread_zero,site_zero]; linarith
  | succ i =>
    have he : p i / length ≤ pitch n / 4 := (div_le_iff₀ equilateral.1).mpr (by
      have h := (hp i).2
      rw [capWidth] at h
      linarith only [h])
    rw [spread_succ,site_step]
    linarith only [he,(site_range i.castSucc).1]

theorem tent_off (ht : pitch n ≤ |t-site i|) : tent i t = 0 := by
  rw [tent,max_eq_left]
  exact sub_nonpos.mpr ((one_le_div (pitch_pos n)).mpr ht)

theorem tent_on (ht : |t-site i| ≤ pitch n) : tent i t = 1 - |t-site i|/pitch n := by
  rw [tent,max_eq_right]
  exact sub_nonneg.mpr ((div_le_one (pitch_pos n)).mpr ht)

theorem tent_unit (i : Fin (n+1)) (t : ℝ) : tent i t ∈ Icc 0 1 := by
  unfold tent
  exact ⟨le_max_left _ _,max_le zero_le_one
    (sub_le_self _ (div_nonneg (abs_nonneg _) (pitch_pos n).le))⟩

theorem continuous_profile (p : Fin n → ℝ) : Continuous (profile p) := by
  unfold profile tent
  fun_prop

theorem profile_on (p : Fin n → ℝ) (ht : |t-site i| ≤ pitch n) :
    profile p t = spread p i * tent i t := by
  unfold profile
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ h
  rw [tent_off (le_of_not_gt (fun e => h (site_unique ht e).symm)),mul_zero]

theorem profile_nn (hp : InBox (capWidth n) p) (t : ℝ) : 0 ≤ profile p t :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (spread_pos hp i).le (tent_unit i t).1)

theorem profile_zero (p : Fin n → ℝ) : profile p 0 = 0 := by
  have he : |(0:ℝ)-site (0 : Fin (n+1))| = pitch n := by
    rw [site_zero,zero_sub,abs_neg,abs_of_pos (pitch_pos n)]
  rw [profile_on p he.le,tent_off he.ge,mul_zero]

theorem profile_slope (hp : InBox (capWidth n) p) (ht : t ∈ Icc (0:ℝ) (1/16)) :
    profile p t ≤ (5/12)*t := by
  obtain ⟨i,hi⟩ := site_cover (n := n) ht
  rw [profile_on p hi]
  apply le_trans (mul_le_mul_of_nonneg_right (slope hp i) (tent_unit i t).1)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [tent_on hi]
  have h := mul_le_mul_of_nonneg_right (site_range i).1
    (div_nonneg (abs_nonneg (t-site i)) (pitch_pos n).le)
  rw [mul_div_cancel₀ _ (pitch_pos n).ne'] at h
  linarith only [h,neg_le_abs (t-site i)]

end Dissections.Dodecagon.Family.Chain
