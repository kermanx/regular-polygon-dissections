module

public import Dissections.Banks

/-!
# Connectedness of the open corridor around the cut

Travel within a transverse slice to one of two slanting segments,
follow it to height 1/8, and cross to the axis above the last tip.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family.Chain
open Set Metric Slivers

theorem bank_height {x : Plane} (hx : x ∈ bank) : level x ∈ Ioo 0 (1/6) :=
  ⟨by linarith only [hx.2,abs_nonneg (offset x)],hx.1⟩

theorem bank_convex : Convex ℝ bank := by
  apply convex_iff_pairwise_pos.mpr
  intro x hx y hy _ s t hs ht he
  change level _ < (1:ℝ)/6 ∧ |offset _| < level _ / 2
  rw [affine_level _ _ _ _ he,affine_offset _ _ _ _ he]
  constructor
  · linarith only [he,mul_lt_mul_of_pos_left hx.1 hs,mul_lt_mul_of_pos_left hy.1 ht]
  have g := abs_add_le (s * offset x) (t * offset y)
  rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_pos ht] at g
  linarith only [g,mul_lt_mul_of_pos_left hx.2 hs,mul_lt_mul_of_pos_left hy.2 ht]

variable {n : ℕ} {p : Fin n → ℝ} {a t : ℝ}

/-- A half of a transverse slice below the last tip, or the full slice above it. -/
def passage (p : Fin n → ℝ) (a t : ℝ) :=
  {x ∈ bank | level x = t ∧ (t ∈ spanAxis → profile p t < a*offset x)}

theorem passage_convex (p : Fin n → ℝ) (a t : ℝ) : Convex ℝ (passage p a t) := by
  apply convex_iff_pairwise_pos.mpr
  intro x hx y hy _ u v hu hv he
  refine ⟨bank_convex hx.1 hy.1 hu.le hv.le he,?_,fun h => ?_⟩
  · rw [affine_level _ _ _ _ he,hx.2.1,hy.2.1,← add_mul,he,one_mul]
  rw [affine_offset _ _ _ _ he]
  linarith only [mul_lt_mul_of_pos_left (hx.2.2 h) hu,mul_lt_mul_of_pos_left (hy.2.2 h) hv,
    congrArg (· * profile p t) he]

theorem passage_sub (hp : InBox (capWidth n) p) (ha : a = 1 ∨ a = -1) (t : ℝ) :
    passage p a t ⊆ bank \ row p := by
  rintro x ⟨hx,he,h⟩
  refine ⟨hx,fun e => ?_⟩
  have g := (row_coords hp).mp e
  rw [he] at g
  have w := h g.1
  rcases ha with rfl|rfl
  · linarith only [w,g.2,le_abs_self (offset x)]
  · linarith only [w,g.2,neg_le_abs (offset x)]

theorem on_rail (hp : InBox (capWidth n) p) (ha : a = 1 ∨ a = -1)
    (ht : t ∈ Ioo (0:ℝ) (1/6)) : point t (a * rail t) ∈ passage p a t := by
  have h : |a*rail t| = rail t := by
    rw [abs_mul,abs_of_pos (show 0 < rail t from mul_pos (by norm_num) ht.1)]
    rcases ha with rfl|rfl <;> simp
  refine ⟨(rail_in hp ht h).1,level_point _ _,?_⟩
  intro he
  rw [offset_point,← mul_assoc,show a*a = 1 by rcases ha with rfl|rfl <;> norm_num,one_mul,rail]
  linarith only [profile_slope hp he,ht.1]

theorem route (hp : InBox (capWidth n) p) {x : Plane} (hx : x ∈ bank \ row p) :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ x ∈ passage p a (level x) := by
  have h (ht : level x ∈ spanAxis) : profile p (level x) < |offset x| :=
    lt_of_not_ge fun g => hx.2 ((row_coords hp).mpr ⟨ht,g⟩)
  rcases le_total 0 (offset x) with e|e
  · exact ⟨1,Or.inl rfl,hx.1,rfl,fun ht => by simpa only [one_mul,abs_of_nonneg e] using h ht⟩
  exact ⟨-1,Or.inr rfl,hx.1,rfl,fun ht => by simpa only [neg_one_mul,abs_of_nonpos e] using h ht⟩

theorem corridor (hp : InBox (capWidth n) p) : IsConnected (bank \ row p) := by
  have h₀ : (1:ℝ)/8 ∈ Ioo 0 (1/6) := by constructor <;> norm_num
  have h₁ : (1:ℝ)/8 ∉ spanAxis := fun e => by linarith only [e.2]
  have anchor (a : ℝ) : point (1/8) 0 ∈ passage p a (1/8) :=
    ⟨bank_iff.mpr ⟨h₀.2,by norm_num⟩,level_point _ _,fun h => False.elim (h₁ h)⟩
  refine ⟨⟨_,passage_sub hp (Or.inl rfl) _ (anchor 1)⟩,?_⟩
  apply isPreconnected_of_forall (point (1/8) 0)
  intro x hx
  obtain ⟨a,ha,hy⟩ := route hp hx
  let f := fun t => point t (a*rail t)
  let P := f '' Ioo 0 (1/6)
  have h : Continuous f :=
    continuous_point continuous_id (continuous_const.mul (continuous_const.mul continuous_id))
  have g : IsPreconnected P := isPreconnected_Ioo.image _ h.continuousOn
  have s : P ⊆ bank \ row p := by
    rintro _ ⟨t,ht,rfl⟩
    exact passage_sub hp ha t (on_rail hp ha ht)
  have ht := bank_height hx.1
  refine ⟨(passage p a (1/8) ∪ P) ∪ passage p a (level x),
    union_subset (union_subset (passage_sub hp ha _) s) (passage_sub hp ha _),
    Or.inl (Or.inl (anchor _)),Or.inr hy,?_⟩
  exact IsPreconnected.union (f (level x)) (Or.inr ⟨_,ht,rfl⟩) (on_rail hp ha ht)
    (IsPreconnected.union (f (1/8)) (on_rail hp ha h₀) ⟨_,h₀,rfl⟩
      (passage_convex _ _ _).isPreconnected g) (passage_convex _ _ _).isPreconnected

end Dissections.Dodecagon.Family.Chain
