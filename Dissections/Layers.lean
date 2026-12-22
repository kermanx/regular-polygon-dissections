module

public import Dissections.Selection
public import Dissections.Gap

/-!
# Independent movements of the cut lines

Moving an outer edge by changing its length from d to d' moves
the endpoints by |d-d'|. Conversely, looking at the distance of a
single endpoint from the common apex recovers the signed change.
A fixed positive gap separates different layers.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

theorem Nearby.split {A B U V : Set Plane} {r : ℝ} (h : Nearby (A ∪ B) (U ∪ V) r)
    (h₁ : ∀ x ∈ A, ∀ y ∈ V, r < dist x y) (h₂ : ∀ x ∈ U, ∀ y ∈ B, r < dist x y) :
    Nearby A U r ∧ Nearby B V r := by
  constructor
  · intro x hx
    obtain ⟨y,hy,hd⟩ := h x (Or.inl hx)
    exact ⟨y,hy.resolve_right fun h => (h₁ x hx y h).not_ge hd,hd⟩
  · intro y hy
    obtain ⟨x,hx,hd⟩ := h y (Or.inr hy)
    rw [dist_comm] at hd
    exact ⟨x,hx.resolve_left fun h => (h₂ x h y hy).not_ge hd,(dist_comm _ _).le.trans hd⟩

theorem Nearby.unmap {A B : Set Plane} {r : ℝ} (f : Plane ≃ᵃⁱ[ℝ] Plane)
    (h : Nearby (f '' A) (f '' B) r) : Nearby A B r := by
  intro x hx
  obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := h (f x) (mem_image_of_mem _ hx)
  exact ⟨y,hy,(f.isometry.dist_eq x y).ge.trans hd⟩

namespace Dodecagon.Family

theorem sides_move {s t r : ℝ} (h : |s-t| * length ≤ r) :
    dist (triangle.cap s).b (triangle.cap t).b ≤ r ∧
    dist (triangle.cap s).c (triangle.cap t).c ≤ r := by
  simp only [Tri.cap,along_change,equilateral.2.1]
  exact ⟨h,h⟩

theorem chip_move {s t r : ℝ} (hr : 0 ≤ r) (h : |s-t| * length ≤ r) :
    Nearby (chip s) (chip t) r :=
  Tri.nearby ((dist_self _).le.trans hr) (sides_move h).1 (sides_move h).2

theorem band_move {a b c d r : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h₁ : |a-c| * length ≤ r) (h₂ : |b-d| * length ≤ r) :
    Nearby (band a b) (band c d) r := by
  have e₁ := congrArg Tri.b (twice a hb)
  have e₂ := congrArg Tri.c (twice a hb)
  have e₃ := congrArg Tri.b (twice c hd)
  have e₄ := congrArg Tri.c (twice c hd)
  have he : dist ((triangle.cap b).cap (a/b)).b ((triangle.cap d).cap (c/d)).b ≤ r := by
    rw [e₁,e₃]; exact (sides_move h₁).1
  have hf : dist ((triangle.cap b).cap (a/b)).c ((triangle.cap d).cap (c/d)).c ≤ r := by
    rw [e₂,e₄]; exact (sides_move h₁).2
  obtain ⟨hg,hh⟩ := sides_move h₂
  unfold band Tri.band
  apply Nearby.union
  · exact Tri.nearby he hg hh
  · exact Tri.nearby hh hf he

theorem signed_change {s t r : ℝ} {A B : Set Plane} (hs : 0 < s) (ht : 0 < t)
    (ha : (triangle.cap s).b ∈ A) (hb : B ⊆ chip t) (h : Nearby A B r) :
    s*length - t*length ≤ r := by
  obtain ⟨y,hy,hd⟩ := h _ ha
  have hy' := dist_le_diam_of_mem (triangle.cap t).compact.isBounded
    (triangle.cap t).member_a (hb hy)
  rw [Tri.cap_diam ht.le rfl equilateral.2.1 equilateral.2.2] at hy'
  have hv : dist triangle.a (triangle.cap s).b = s*length := along_dist_start _ _ hs.le
  change dist triangle.a y ≤ t*length at hy'
  have he := dist_triangle triangle.a y (triangle.cap s).b
  rw [hv,dist_comm y] at he
  linarith

/-- The input is an increment in absolute length, not a scale factor. -/
def level (a t : ℝ) := a + t/length

theorem level_length (a t : ℝ) : level a t * length = a * length + t := by
  rw [level,add_mul,div_mul_cancel₀ _ equilateral.1.ne']

theorem level_diff (a x y : ℝ) : |level a x - level a y| * length = |x-y| := by
  rw [← abs_of_pos equilateral.1, ← abs_mul,sub_mul]
  rw [level_length,level_length,add_sub_add_left_eq_sub]

/-- Each layer uses a slot of width 4h in scale coordinates. -/
theorem level_bounds {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hu : t ≤ h*length) (b : ℝ) :
    b - 4*h < level (b - 3*h) t ∧ level (b - 3*h) t ≤ b - 2*h := by
  have h₁ := (div_le_iff₀ equilateral.1).mpr hu
  unfold level
  constructor <;> linarith [div_nonneg ht equilateral.1.le]

end Dodecagon.Family
end Dissections
