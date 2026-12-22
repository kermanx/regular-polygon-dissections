module

public import Dissections.Boundary

/-!
# From equality of boundary counts to a dissection of closed sets

For each triangle, positive ray count implies containment and strict interior
implies count one. The intermediate value on shared edges is immaterial.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set

def Tri.edges {α : Type} (T : Tri α) : List (Edge α) :=
  [(T.a,T.b),(T.b,T.c),(T.c,T.a)]

abbrev Patch (α : Type) := List (Tri α)

namespace Patch
def region (A : Patch Plane) : Set Plane := {p | ∃ T ∈ A, p ∈ T.region}
def weight (A : Patch Plane) (p : Plane) : ℤ :=
  (A.map (fun T => turns p T.a T.b T.c)).sum
def valid (A : Patch Plane) := ∀ T ∈ A, T.good

theorem weight_eq (A : Patch Plane) (p : Plane) :
    weight A p = Outline.score p (A.flatMap Tri.edges) := by
  induction A with
  | nil => rfl
  | cons t A ih =>
    unfold weight Outline.score at *
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,Tri.edges,List.cons_append,
      List.nil_append,turns] at *
    rw [ih]
    omega

theorem closed (A : Patch Plane) : IsClosed (region A) := by
  induction A with
  | nil =>
    have he : region ([] : Patch Plane) = ∅ := by ext; simp [region]
    rw [he]; exact isClosed_empty
  | cons T A ih =>
    have he : region (T :: A) = T.region ∪ region A := by ext; simp [region]
    rw [he]; exact T.compact.isClosed.union ih

theorem hasInterior {A : Patch Plane} (h : valid A) (hne : A ≠ []) :
    (interior (region A)).Nonempty := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil A hne
  exact (Tri.hasInterior (h t ht)).mono (interior_mono (fun _ hp => ⟨t,ht,hp⟩))

theorem spec {A : Patch Plane} (h : valid A) (p : Plane) :
    0 ≤ weight A p ∧ (0 < weight A p → p ∈ region A) ∧
      (∀ T ∈ A, p ∈ interior T.region → 1 ≤ weight A p) := by
  induction A with
  | nil => simp [weight]
  | cons T A ih =>
    obtain ⟨hA,hA',hA''⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hT := h T List.mem_cons_self
    obtain ⟨h₁,h₂,h₃⟩ := scan_triangle p T.a T.b T.c hT
    have he : weight (T :: A) p = turns p T.a T.b T.c + weight A p := by simp [weight]
    rw [he]
    refine ⟨by omega, fun hw => ?_, fun t ht hp => ?_⟩
    · by_cases h' : 0 < turns p T.a T.b T.c
      · obtain ⟨ha,hb,hc⟩ := h₂ h'
        exact ⟨T,List.mem_cons_self,Tri.mem_of_sides hT ha hb hc⟩
      · obtain ⟨t,ht,hp⟩ := hA' (by omega)
        exact ⟨t,List.mem_cons_of_mem _ ht,hp⟩
    · rcases List.mem_cons.mp ht with rfl|ht
      · obtain ⟨ha,hb,hc⟩ := Tri.strict hT hp
        rw [h₃ ha hb hc]
        omega
      · have := hA'' t ht hp
        omega

/-- All points of a good closed triangle are limits of its interior points. -/
theorem extend_closed {T : Tri Plane} (h : T.good) {S : Set Plane}
    (hs : IsClosed S) (hh : interior T.region ⊆ S) : T.region ⊆ S := by
  have hcv : Convex ℝ T.region := convex_convexHull ℝ _
  exact subset_closure.trans ((hcv.closure_interior_eq_closure_of_nonempty_interior
    (Tri.hasInterior h)) ▸ closure_minimal hh hs : closure T.region ⊆ S)

end Patch

/-- A partition is an assertion about the actual Euclidean sets. -/
structure Tiling {k : ℕ} (parts : Fin k → Set Plane) (target : Set Plane) : Prop where
  cover : (⋃ i, parts i) = target
  separate : Pairwise (fun i j => Disjoint (interior (parts i)) (interior (parts j)))
  closed : ∀ i, IsClosed (parts i)
  thick : ∀ i, (interior (parts i)).Nonempty

def allCells {k : ℕ} {α : Type} (A : Fin k → Patch α) : Patch α :=
  (List.finRange k).flatMap A

theorem all_weight {k : ℕ} (A : Fin k → Patch Plane) (p : Plane) :
    Patch.weight (allCells A) p = ∑ i, Patch.weight (A i) p := by
  have aux (l : List (Fin k)) :
      Patch.weight (l.flatMap A) p = (l.map (fun i => Patch.weight (A i) p)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      unfold Patch.weight at *
      simp [ih]
  rw [allCells,aux]
  rw [← List.sum_toFinset _ (List.nodup_finRange k), List.toFinset_finRange]

theorem assembly {k : ℕ} (A : Fin k → Patch Plane) {B : Outline Plane} (hb : B.Valid)
    (hk : 0 < k) (hv : ∀ i, Patch.valid (A i)) (hn : ∀ i, A i ≠ [])
    (hw : ∀ p, Outline.score p ((allCells A).flatMap Tri.edges) = B.count p) :
    Tiling (fun i => Patch.region (A i)) B.hull := by
  have total (p : Plane) : ∑ i, Patch.weight (A i) p = B.count p := by
    rw [← all_weight, Patch.weight_eq,hw]
  have bound (p : Plane) : ∑ i, Patch.weight (A i) p ≤ 1 := by
    rw [total]; exact (Outline.count_spec hb p).1
  have pos (p : Plane) (i : Fin k) : 0 ≤ Patch.weight (A i) p := (Patch.spec (hv i) p).1
  have contains : (⋃ i, Patch.region (A i)) ⊆ B.hull := by
    apply iUnion_subset
    intro i p hp
    obtain ⟨t,ht,hp⟩ := hp
    have hcl : IsClosed B.hull :=
      ((show {z | z ∈ B.verts}.Finite by simp).isCompact_convexHull ℝ).isClosed
    refine Patch.extend_closed (hv i t ht) hcl ?_ hp
    intro q hq
    apply (Outline.count_spec hb q).2.1
    rw [← total]
    exact lt_of_lt_of_le (show (0 : ℤ) < 1 by decide)
      (le_trans ((Patch.spec (hv i) q).2.2 t ht hq)
        (Finset.single_le_sum (f := fun j => Patch.weight (A j) q)
        (fun j _ => pos q j) (Finset.mem_univ i)))
  have thick (i : Fin k) := Patch.hasInterior (hv i) (hn i)
  refine ⟨Subset.antisymm contains ?_, ?_, fun _ => Patch.closed _, thick⟩
  · have htop : (interior B.hull).Nonempty :=
      (thick ⟨0,hk⟩).mono (interior_mono ((subset_iUnion _ _).trans contains))
    have hc : Convex ℝ B.hull := convex_convexHull ℝ _
    apply subset_closure.trans
    rw [← hc.closure_interior_eq_closure_of_nonempty_interior htop]
    refine closure_minimal ?_ (isClosed_iUnion_of_finite fun i => Patch.closed (A i))
    intro p hp
    have hone := (Outline.count_spec hb p).2.2 hp
    rw [← total] at hone
    by_contra h
    have hz : ∀ i, Patch.weight (A i) p = 0 := by
      intro i
      have h' : ¬ 0 < Patch.weight (A i) p :=
        fun h₀ => h (mem_iUnion.mpr ⟨i,(Patch.spec (hv i) p).2.1 h₀⟩)
      exact le_antisymm (le_of_not_gt h') (pos p i)
    simp [hz] at hone
  · intro i j hij
    rw [Set.disjoint_iff_inter_eq_empty]
    apply eq_empty_of_forall_notMem
    intro p hp
    let U := interior (Patch.region (A i)) ∩ interior (Patch.region (A j))
    have hu : IsOpen U := isOpen_interior.inter isOpen_interior
    obtain ⟨t,ht,hut⟩ := find_open_piece Tri.region (fun t => t.compact.isClosed)
      hu ⟨p,hp⟩ (ts := A i) (fun _ h => interior_subset h.1)
    obtain ⟨s,hs,q,hq,hq'⟩ := find_open_piece Tri.region (fun s => s.compact.isClosed)
      (hu.inter isOpen_interior) hut (ts := A j) (fun _ h => interior_subset h.1.2)
    have hi := (Patch.spec (hv i) q).2.2 t ht hq.2
    have hj := (Patch.spec (hv j) q).2.2 s hs hq'
    have hsum : (∑ x ∈ ({i,j} : Finset (Fin k)), Patch.weight (A x) q) ≤
        ∑ x, Patch.weight (A x) q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => pos q x)
    rw [Finset.sum_pair hij] at hsum
    have := bound q
    omega

end Dissections
