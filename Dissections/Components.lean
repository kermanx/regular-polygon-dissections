module

public import Dissections.Result

/-!
# Counting connected components of the *interior*

A finite closed cover with preconnected, nonempty interiors suffices
provided that intersections of distinct members avoid the ambient interior.
This accounts for closed pieces that touch at a single vertex.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set

def innerComponents (S : Set Plane) : Set (Set Plane) :=
  connectedComponentIn (interior S) '' interior S

theorem innerComponents_image (H : Plane ≃ₜ Plane) (S : Set Plane) :
    innerComponents (H '' S) = (fun A => H '' A) '' innerComponents S := by
  unfold innerComponents
  rw [← H.image_interior]
  ext V
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,H.image_connectedComponentIn hp⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,(H.image_connectedComponentIn hp).symm⟩

theorem innerComponents_ncard (H : Plane ≃ₜ Plane) (S : Set Plane) :
    (innerComponents (H '' S)).ncard = (innerComponents S).ncard := by
  rw [innerComponents_image]
  apply Set.ncard_image_of_injective
  exact Set.image_injective.mpr H.injective

theorem count_components {n : ℕ} (S : Set Plane) (F : Fin n → Set Plane)
    (hc : ∀ i, IsClosed (F i))
    (hne : ∀ i, (interior (F i)).Nonempty)
    (hcon : ∀ i, IsPreconnected (interior (F i)))
    (hmem : ∀ p, p ∈ S ↔ ∃ i, p ∈ F i)
    (hsep : Pairwise fun i j => ∀ p ∈ interior S, p ∈ F i → p ∉ F j) :
    (innerComponents S).ncard = n := by
  let U (i : Fin n) := interior (F i)
  have hs (i) : U i ⊆ interior S :=
    interior_mono fun p hp => (hmem p).mpr ⟨i,hp⟩
  have local_in (i) {p : Plane} (hp : p ∈ interior S) (hi : p ∈ F i) : p ∈ U i := by
    let V := ⋃ j ∈ ({i}ᶜ : Set (Fin n)), F j
    have hcl : IsClosed V := (Set.toFinite _).isClosed_biUnion fun j _ => hc j
    have he : interior S \ V ⊆ F i := by
      rintro x ⟨hx,hx'⟩
      obtain ⟨j,hj⟩ := (hmem x).mp (interior_subset hx)
      by_cases e : j = i
      · exact e ▸ hj
      · exact False.elim (hx' (mem_iUnion₂.mpr ⟨j,e,hj⟩))
    refine interior_maximal he (isOpen_interior.sdiff hcl) ⟨hp,?_⟩
    intro hv
    obtain ⟨j,hj,hp'⟩ := mem_iUnion₂.mp hv
    exact hsep (Ne.symm hj) p hp hi hp'
  have eq (i) {p : Plane} (hp : p ∈ U i) : connectedComponentIn (interior S) p = U i := by
    have cover : connectedComponentIn (interior S) p ⊆ U i ∪ (F i)ᶜ := by
      intro q hq
      by_cases h : q ∈ F i
      · exact .inl (local_in i (connectedComponentIn_subset _ _ hq) h)
      · exact .inr h
    have hd : Disjoint (U i) (F i)ᶜ := disjoint_left.mpr fun _ hx hy => hy (interior_subset hx)
    refine Subset.antisymm ?_ ((hcon i).subset_connectedComponentIn hp (hs i))
    rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior
        (hc i).isOpen_compl hd cover with h|h
    · exact h
    · exact False.elim (h (mem_connectedComponentIn (hs i hp)) (interior_subset hp))
  have hr : innerComponents S = range U := by
    ext W
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨i,hi⟩ := (hmem p).mp (interior_subset hp)
      exact ⟨i,(eq i (local_in i hp hi)).symm⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨p,hp⟩ := hne i
      exact ⟨p,hs i hp,eq i hp⟩
  have inj : Function.Injective U := by
    intro i j he
    obtain ⟨p,hp⟩ := hne i
    have hj : p ∈ U j := he ▸ (show p ∈ U i from hp)
    by_contra h
    exact hsep h p (hs i hp) (interior_subset hp) (interior_subset hj)
  rw [hr,Set.ncard_range_of_injective inj,Nat.card_fin]

theorem Patch.dense {A : Patch Plane} (hv : Patch.valid A) :
    Patch.region A ⊆ closure (interior (Patch.region A)) := by
  rintro p ⟨t,ht,hp⟩
  exact Patch.extend_closed (hv t ht) isClosed_closure
    ((interior_mono (fun _ h => (show _ ∈ Patch.region A from ⟨t,ht,h⟩))).trans
      subset_closure) hp

theorem glue_interiors {A B : Set Plane} {p : Plane}
    (ha : A ⊆ closure (interior A)) (hb : B ⊆ closure (interior B))
    (hca : IsPreconnected (interior A)) (hcb : IsPreconnected (interior B))
    (hpa : p ∈ A) (hpb : p ∈ B) (hp : p ∈ interior (A ∪ B)) :
    IsPreconnected (interior (A ∪ B)) := by
  have hi (V : Set Plane) (hv : V ⊆ closure (interior V)) (hc : IsPreconnected (interior V))
      (h : p ∈ V) : IsPreconnected (insert p (interior V)) :=
    hc.subset_closure (subset_insert _ _) (insert_subset (hv h) subset_closure)
  have hc := IsPreconnected.union p (mem_insert _ _) (mem_insert _ _)
    (hi A ha hca hpa) (hi B hb hcb hpb)
  refine hc.subset_closure (union_subset (insert_subset hp (interior_mono subset_union_left))
    (insert_subset hp (interior_mono subset_union_right))) ?_
  apply interior_subset.trans
  exact union_subset (ha.trans (closure_mono ((subset_insert _ _).trans subset_union_left)))
    (hb.trans (closure_mono ((subset_insert _ _).trans subset_union_right)))

end Dissections
