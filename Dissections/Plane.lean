module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Signed areas in the Euclidean plane

The geometric layer has no computability assumptions on its points.
-/

@[expose] public section
noncomputable section
namespace Dissections

open Set
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def xy (x y : ℝ) : Plane := !₂[x, y]
@[simp] theorem xy_fst (x y : ℝ) : xy x y 0 = x := rfl
@[simp] theorem xy_snd (x y : ℝ) : xy x y 1 = y := rfl

theorem xy_ext {p q : Plane} (h : p 0 = q 0) (h' : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h
  · exact h'

@[simp] theorem add_f (p q : Plane) (i : Fin 2) : (p+q) i = p i + q i := rfl
@[simp] theorem sub_f (p q : Plane) (i : Fin 2) : (p-q) i = p i - q i := rfl
@[simp] theorem smul_f (t : ℝ) (p : Plane) (i : Fin 2) : (t • p) i = t * p i := rfl
@[simp] theorem zero_f (i : Fin 2) : (0 : Plane) i = 0 := rfl

theorem coord_cont (i : Fin 2) : Continuous (fun p : Plane => p i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))

def side (a b p : Plane) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

theorem side_cont (a b : Plane) : Continuous (side a b) :=
  (continuous_const.mul ((coord_cont 1).sub continuous_const)).sub
    (continuous_const.mul ((coord_cont 0).sub continuous_const))

theorem side_cycle (a b p : Plane) : side a b p = side b p a := by
  unfold side
  ring

theorem side_flip (a b p : Plane) : side b a p = - side a b p := by
  unfold side
  ring

@[simp] theorem side_left (a b : Plane) : side a b a = 0 := by simp [side]
@[simp] theorem side_right (a b : Plane) : side a b b = 0 := by simp [side, mul_comm]

theorem side_combo (a b p q : Plane) {s t : ℝ} (h : s + t = 1) :
    side a b (s • p + t • q) = s * side a b p + t * side a b q := by
  rw [show t = 1-s by linarith]
  simp only [side, add_f, smul_f]
  ring

theorem side_hull (a b : Plane) {s : Set Plane} (h : ∀ p ∈ s, 0 ≤ side a b p) :
    ∀ p ∈ convexHull ℝ s, 0 ≤ side a b p := by
  apply show convexHull ℝ s ⊆ {q | 0 ≤ side a b q} from ?_
  refine convexHull_min (fun p hp => h p hp) ?_
  intro x hx y hy s t hs ht hst
  change 0 ≤ side a b (s • x + t • y)
  rw [side_combo _ _ _ _ hst]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)

theorem strict_on_interior {a b p q : Plane} {S : Set Plane}
    (hq : 0 < side a b q) (hS : ∀ x ∈ S, 0 ≤ side a b x) (hp : p ∈ interior S) :
    0 < side a b p := by
  obtain HE | HE := (hS p (interior_subset hp)).eq_or_lt
  · have hc : Continuous (fun t : ℝ => (1+t) • p + (-t) • q) := by fun_prop
    have hopen := (show IsOpen (interior S) from isOpen_interior).preimage hc
    have h0 : (0 : ℝ) ∈ (fun t : ℝ => (1+t) • p + (-t) • q) ⁻¹' interior S := by
      simpa using hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have he : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]
      linarith
    have h := hS _ (interior_subset (hball he))
    change 0 ≤ side a b ((1+ε/2) • p + (-(ε/2)) • q) at h
    rw [side_combo _ _ _ _ (by ring), ← HE, mul_zero, zero_add, neg_mul] at h
    exact False.elim ((not_lt_of_ge h) (neg_neg_of_pos (mul_pos (by positivity) hq)))
  · exact HE

structure Tri (α : Type) where
  a : α
  b : α
  c : α
  deriving Inhabited, Repr, DecidableEq

def Tri.map {α β : Type} (f : α → β) (T : Tri α) : Tri β :=
  ⟨f T.a, f T.b, f T.c⟩

def Tri.swap {α : Type} (T : Tri α) : Tri α := ⟨T.a, T.c, T.b⟩

def Tri.region (T : Tri Plane) : Set Plane := convexHull ℝ {T.a, T.b, T.c}
def Tri.good (T : Tri Plane) : Prop := 0 < side T.a T.b T.c

theorem Tri.compact (T : Tri Plane) : IsCompact T.region :=
  (show ({T.a, T.b, T.c} : Set Plane).Finite by simp).isCompact_convexHull ℝ

theorem Tri.swap_region (T : Tri Plane) : T.swap.region = T.region := by
  simp only [Tri.region, Tri.swap]
  congr 1
  ext
  simp [or_comm]

theorem area_sum (a b c p : Plane) :
    side b c p + side c a p + side a b p = side a b c := by unfold side; ring

theorem coord_area (a b c p : Plane) (i : Fin 2) :
    a i * side b c p + b i * side c a p + c i * side a b p = p i * side a b c := by
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, side] <;> ring

theorem Tri.mem_of_sides {T : Tri Plane} (h : T.good) {p : Plane}
    (ha : 0 ≤ side T.b T.c p) (hb : 0 ≤ side T.c T.a p) (hc : 0 ≤ side T.a T.b p) :
    p ∈ T.region := by
  let d := side T.a T.b T.c
  have hd : 0 < d := h
  let w : Fin 3 → ℝ := ![side T.b T.c p / d, side T.c T.a p / d, side T.a T.b p / d]
  let v : Fin 3 → Plane := ![T.a, T.b, T.c]
  have h₀ : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact div_nonneg ha hd.le
    · exact div_nonneg hb hd.le
    · exact div_nonneg hc hd.le
  have h₁ : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    change side T.b T.c p / d + side T.c T.a p / d + side T.a T.b p / d = 1
    rw [← add_div, ← add_div, area_sum, div_self hd.ne']
  have h₂ : ∀ i ∈ Finset.univ, v i ∈ T.region := by
    intro i _
    apply subset_convexHull ℝ {T.a,T.b,T.c}
    fin_cases i <;> simp [v]
  have he : ∑ i, w i • v i = p := by
    apply xy_ext <;> simp [Fin.sum_univ_three, w, v] <;>
      field_simp <;> unfold d side <;> ring
  exact he ▸ (convex_convexHull ℝ _).sum_mem h₀ h₁ h₂

theorem Tri.side₃ {T : Tri Plane} (h : T.good) :
    ∀ p ∈ T.region, 0 ≤ side T.a T.b p := by
  apply side_hull
  rintro p (rfl|rfl|hp)
  · simp
  · simp
  · rw [mem_singleton_iff.mp hp]
    exact le_of_lt h

theorem Tri.sides {T : Tri Plane} (h : T.good) :
    (∀ p ∈ T.region, 0 ≤ side T.b T.c p) ∧
    (∀ p ∈ T.region, 0 ≤ side T.c T.a p) ∧
    (∀ p ∈ T.region, 0 ≤ side T.a T.b p) := by
  refine ⟨side_hull _ _ ?_, side_hull _ _ ?_, Tri.side₃ h⟩
  · rintro p (rfl|rfl|hp)
    · rw [← side_cycle]
      exact le_of_lt h
    · simp
    · simp [mem_singleton_iff.mp hp]
  · rintro p (rfl|rfl|hp)
    · simp
    · rw [side_cycle]
      exact le_of_lt h
    · simp [mem_singleton_iff.mp hp]

theorem Tri.strict {T : Tri Plane} (h : T.good) {p : Plane} (hp : p ∈ interior T.region) :
    0 < side T.b T.c p ∧ 0 < side T.c T.a p ∧ 0 < side T.a T.b p := by
  have hh := Tri.sides h
  refine ⟨strict_on_interior (q := T.a) ?_ hh.1 hp,
          strict_on_interior (q := T.b) ?_ hh.2.1 hp,
          strict_on_interior (q := T.c) h hh.2.2 hp⟩
  · rw [← side_cycle]; exact h
  · rw [side_cycle]; exact h

theorem Tri.hasInterior {T : Tri Plane} (h : T.good) : (interior T.region).Nonempty := by
  let p := (1/3 : ℝ) • (T.a + T.b + T.c)
  let U := {x | 0 < side T.b T.c x} ∩
    ({x | 0 < side T.c T.a x} ∩ {x | 0 < side T.a T.b x})
  have hop : IsOpen U := (isOpen_lt continuous_const (side_cont _ _)).inter
    ((isOpen_lt continuous_const (side_cont _ _)).inter (isOpen_lt continuous_const (side_cont _ _)))
  have sub : U ⊆ T.region := fun _ hx =>
    mem_of_sides h (le_of_lt hx.1) (le_of_lt hx.2.1) (le_of_lt hx.2.2)
  refine ⟨p, interior_maximal sub hop ?_⟩
  change 0 < side T.b T.c p ∧ 0 < side T.c T.a p ∧ 0 < side T.a T.b p
  unfold good side at h
  simp only [p, side, smul_f, add_f]
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h]

/-- Two finite assemblies of closed sets with overlapping interiors have a pair
of constituent sets with overlapping interiors. -/
theorem find_open_piece {α : Type} (f : α → Set Plane) (hc : ∀ t, IsClosed (f t))
    {U : Set Plane} (ho : IsOpen U) (hn : U.Nonempty)
    {ts : List α} (hs : ∀ p ∈ U, ∃ t ∈ ts, p ∈ f t) :
    ∃ t ∈ ts, (U ∩ interior (f t)).Nonempty := by
  induction ts generalizing U with
  | nil =>
    obtain ⟨p,hp⟩ := hn
    obtain ⟨_,h,_⟩ := hs p hp
    exact False.elim (List.not_mem_nil h)
  | cons t ts ih =>
    by_cases h : U ⊆ f t
    · exact ⟨t, List.mem_cons_self, hn.mono (subset_inter (Subset.refl _) (interior_maximal h ho))⟩
    obtain ⟨u,hu,hu'⟩ := not_subset.mp h
    obtain ⟨s,hs',hw⟩ := ih (ho.sdiff (hc t)) ⟨u,hu,hu'⟩ (by
      intro p hp
      obtain ⟨s,hmem,hp'⟩ := hs p hp.1
      rcases List.mem_cons.mp hmem with rfl|hmem
      · exact False.elim (hp.2 hp')
      · exact ⟨s,hmem,hp'⟩)
    obtain ⟨p,hp,hp'⟩ := hw
    exact ⟨s,List.mem_cons_of_mem _ hs',p,hp.1,hp'⟩

end Dissections
