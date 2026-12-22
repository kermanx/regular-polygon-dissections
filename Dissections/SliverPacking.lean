module

public import Dissections.Slivers

/-!
# Arbitrary lists of diameters in a fixed equilateral triangle

For every list reserve one strip per entry. Each triangle occupies at
most half its strip. Its two shorter sides are no longer than the base.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family.Slivers
open Set Metric

theorem inside_of_strict {T : Tri Plane} (h : T.good) {p : Plane}
    (ha : 0 < side T.b T.c p) (hb : 0 < side T.c T.a p) (hc : 0 < side T.a T.b p) :
    p ∈ interior T.region := by
  let U := {x | 0 < side T.b T.c x} ∩
    ({x | 0 < side T.c T.a x} ∩ {x | 0 < side T.a T.b x})
  have hop : IsOpen U := (isOpen_lt continuous_const (side_cont _ _)).inter
    ((isOpen_lt continuous_const (side_cont _ _)).inter (isOpen_lt continuous_const (side_cont _ _)))
  have sub : U ⊆ T.region := fun _ hx =>
    Tri.mem_of_sides h (le_of_lt hx.1) (le_of_lt hx.2.1) (le_of_lt hx.2.2)
  exact interior_maximal sub hop ⟨ha,hb,hc⟩

set_option maxHeartbeats 800000 in
theorem inside {t u : ℝ} (ht : t < 2/5) (hl : 0 < t/2-u) (hr : 0 < t/2+u) :
    point t u ∈ interior (chip (2/5)) := by
  let K := triangle.cap (2/5)
  have h₁ : side K.b K.c (point t u) = 2/5 * (2/5-t) * altitude := by
    simp only [K,Tri.cap,point,altitude,along,side,smul_f,add_f]
    ring
  have h₂ : side K.c K.a (point t u) = 2/5 * (t/2-u) * altitude := by
    simp only [K,Tri.cap,point,altitude,along,side,smul_f,add_f]
    ring
  have h₃ : side K.a K.b (point t u) = 2/5 * (t/2+u) * altitude := by
    simp only [K,Tri.cap,point,altitude,along,side,smul_f,add_f]
    ring
  have h₀ : 0 < (2:ℝ)/5 := by norm_num
  exact inside_of_strict (cap_good h₀)
    (h₁.symm ▸ mul_pos (mul_pos h₀ (sub_pos.mpr ht)) altitude_pos)
    (h₂.symm ▸ mul_pos (mul_pos h₀ hl) altitude_pos)
    (h₃.symm ▸ mul_pos (mul_pos h₀ hr) altitude_pos)

theorem fits {t u h : ℝ} (ht : t < 2/5) (ht' : 1/3 ≤ t)
    (hu : 0 < u) (hu' : u < 1/6) (hh : 0 < h) (hh' : h ≤ u) :
    (cut t u h).region ⊆ interior (chip (2/5)) := by
  have hc : Convex ℝ (interior (chip (2/5))) := (convex_convexHull ℝ _).interior
  exact Tri.hull_sub hc
    (inside (t := t-h) (u := 0) (by linarith) (by linarith) (by linarith))
    (inside (u := -u) ht (by linarith) (by linarith))
    (inside (u := u) ht (by linarith) (by linarith))

def gap (n : ℕ) : ℝ := 1/(15*((n:ℝ)+1))
def top {n : ℕ} (i : Fin n) : ℝ := 1/3 + ((i.val:ℝ)+1)*gap n
def span (d : ℝ) := d / (2*length)
def thickness (n : ℕ) (d : ℝ) := min (span d) (gap n / 2)
def island {n : ℕ} (d : Fin n → ℝ) (i : Fin n) := cut (top i) (span (d i)) (thickness n (d i))

variable {n : ℕ} {d : Fin n → ℝ}

theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

theorem next {i j : Fin n} (ij : i < j) :
    top i < top j - gap n/2 := by
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast ij
  unfold top
  linarith [mul_le_mul_of_nonneg_right h (gap_pos n).le,gap_pos n]

theorem room (i : Fin n) : 1/3 ≤ top i ∧ top i < 2/5 := by
  unfold top
  have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have hg := gap_pos n
  have he : ((n:ℝ)+1)*gap n = 1/15 := by unfold gap; field_simp
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith [mul_lt_mul_of_pos_right h hg]

theorem ranges {x : ℝ} (hx : x ∈ Ioo 0 (length/3)) (n : ℕ) :
    0 < span x ∧ span x < 1/6 ∧ 0 < thickness n x ∧
      thickness n x ≤ span x ∧ thickness n x ≤ gap n/2 := by
  have hp := equilateral.1
  have hw : 0 < span x := div_pos hx.1 (by positivity)
  refine ⟨hw,?_,lt_min hw (half_pos (gap_pos n)),min_le_left _ _,min_le_right _ _⟩
  exact (div_lt_iff₀ (by positivity : 0 < 2*length)).mpr (by linarith [hx.2])

theorem exhibit (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (i : Fin n) :
    (island d i).good ∧ (island d i).region ⊆ interior (chip (2/5)) ∧
      diam (island d i).region = d i := by
  obtain ⟨hu,hv,hh,hh',_⟩ := ranges (hd i) n
  refine ⟨good hu hh,fits (room i).2 (room i).1 hu hv hh hh',?_⟩
  rw [island,diameter hh hh',span]
  have hp := equilateral.1
  field_simp

theorem separate (hd : ∀ i, d i ∈ Ioo 0 (length/3)) :
    Pairwise fun i j => Disjoint (island d i).region (island d j).region := by
  have ordered {i j : Fin n} (hij : i < j) :
      Disjoint (island d i).region (island d j).region := by
    apply disjoint_left.mpr
    intro x hi hj
    have hi' := (levels (ranges (hd i) n).2.2.1 hi).2
    have hj' := (levels (ranges (hd j) n).2.2.1 hj).1
    have ht : top i < top j - thickness n (d j) := by
      linarith [next hij,(ranges (hd j) n).2.2.2.2]
    exact (mul_lt_mul_of_pos_right ht altitude_pos).not_ge (hj'.trans hi')
  intro i j h
  rcases lt_or_gt_of_ne h with hij|hji
  · exact ordered hij
  exact (ordered hji).symm

end Dissections.Dodecagon.Family.Slivers
