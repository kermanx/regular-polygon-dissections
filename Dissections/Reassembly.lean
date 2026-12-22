module

public import Dissections.Result

/-!
# Reassigning subregions in a closed tiling

If every tile splits into two closed regions with disjoint interiors, a
permutation of the second regions preserves coverage and non-overlap.
This lemma does not require the new tiles to be connected.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set

abbrev Apart (A B : Set Plane) := Disjoint (interior A) (interior B)

theorem Apart.smaller {A B C D : Set Plane} (h : Apart A B) (l : C ⊆ A) (r : D ⊆ B) :
    Apart C D := h.mono (interior_mono l) (interior_mono r)

theorem Apart.join {A B C : Set Plane} (h : Apart A B) (h' : Apart A C)
    (hb : IsClosed B) : Apart A (B ∪ C) := by
  apply disjoint_left.mpr
  intro x hx hx'
  let U := interior A ∩ interior (B ∪ C)
  have ho : IsOpen U := isOpen_interior.inter isOpen_interior
  by_cases hs : U ⊆ B
  · exact disjoint_left.mp h hx (interior_maximal hs ho ⟨hx,hx'⟩)
  obtain ⟨p,hp,hn⟩ := not_subset.mp hs
  have hs' : U \ B ⊆ C := fun _ hq => (interior_subset hq.1.2).resolve_left hq.2
  exact disjoint_left.mp h' hp.1 (interior_maximal hs' (ho.sdiff hb) ⟨hp,hn⟩)

theorem Apart.image {A B : Set Plane} (h : Apart A B) (e : Plane ≃ₜ Plane) :
    Apart (e '' A) (e '' B) := by
  unfold Apart
  rw [← e.image_interior,← e.image_interior]
  exact (disjoint_image_iff e.injective).mpr h

theorem Tiling.reassign {k : ℕ} {A B : Fin k → Set Plane} {S : Set Plane}
    (h : Tiling (fun i => A i ∪ B i) S) (ha : ∀ i, IsClosed (A i))
    (hb : ∀ i, IsClosed (B i)) (hi : ∀ i, (interior (B i)).Nonempty)
    (hd : ∀ i, Apart (A i) (B i))
    {σ : Fin k → Fin k} (hs : Function.Bijective σ) :
    Tiling (fun i => A i ∪ B (σ i)) S := by
  have ab (i j : Fin k) : Apart (A i) (B j) := by
    by_cases hn : i = j
    · exact hn ▸ hd i
    exact Apart.smaller (h.separate hn) subset_union_left subset_union_right
  refine ⟨?_,?_,fun i => (ha i).union (hb (σ i)),fun i =>
    (hi (σ i)).mono (interior_mono subset_union_right)⟩
  · rw [iUnion_union_distrib,hs.2.iUnion_comp B,← iUnion_union_distrib]
    exact h.cover
  · intro i j hij
    have aa : Apart (A i) (A j) :=
      Apart.smaller (h.separate hij) subset_union_left subset_union_left
    have bb : Apart (B (σ i)) (B (σ j)) :=
      Apart.smaller (h.separate (hs.1.ne hij)) subset_union_right subset_union_right
    have h₁ : Apart (A i) (A j ∪ B (σ j)) := aa.join (ab i _) (ha j)
    have h₂ : Apart (B (σ i)) (A j ∪ B (σ j)) :=
      Apart.join (ab j _).symm bb (ha j)
    exact (Apart.join h₁.symm h₂.symm (ha i)).symm

theorem Patch.union_cons (T : Tri Plane) (A : Patch Plane) :
    region (T :: A) = T.region ∪ region A := by ext; simp [region]

theorem Patch.union_append (A B : Patch Plane) :
    region (A ++ B) = region A ∪ region B := by
  ext p
  simp only [region,mem_ofPred_eq,List.mem_append,mem_union]
  grind

theorem Patch.equal_of_counts {A B : Patch Plane} (ha : valid A) (hb : valid B)
    (he : ∀ p, weight A p = weight B p) : region A = region B := by
  have aux : ∀ {L R : Patch Plane}, valid L → valid R →
      (∀ p, weight L p = weight R p) → region L ⊆ region R := by
    intro L R hl hr hw p hp
    obtain ⟨t,ht,htp⟩ := hp
    refine extend_closed (hl t ht) (closed R) ?_ htp
    intro q hq
    apply (spec hr q).2.1
    rw [← hw]
    exact lt_of_lt_of_le (by decide : (0 : ℤ) < 1) ((spec hl q).2.2 t ht hq)
  exact Subset.antisymm (aux ha hb he) (aux hb ha fun p => (he p).symm)

theorem Tri.member_a (T : Tri Plane) : T.a ∈ T.region :=
  subset_convexHull ℝ {T.a,T.b,T.c} (by simp)
theorem Tri.member_b (T : Tri Plane) : T.b ∈ T.region :=
  subset_convexHull ℝ {T.a,T.b,T.c} (by simp)
theorem Tri.member_c (T : Tri Plane) : T.c ∈ T.region :=
  subset_convexHull ℝ {T.a,T.b,T.c} (by simp)

theorem Tri.image_region (f : Plane ≃ᵃⁱ[ℝ] Plane) (T : Tri Plane) :
    f '' T.region = (T.map f).region := by
  change ⇑f.toAffineEquiv.toAffineMap '' convexHull ℝ {T.a,T.b,T.c} = _
  rw [AffineMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton]
  rfl

end Dissections
