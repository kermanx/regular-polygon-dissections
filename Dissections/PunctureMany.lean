module

public import Dissections.PunctureCount

/-! # A finite collection of mutually disjoint triangular holes -/

@[expose] public section
noncomputable section
namespace Dissections.Puncture
open Set
variable {n : ℕ} (T : Fin n → Tri Plane)

def regions (I : Finset (Fin n)) := ⋃ i ∈ I, (T i).region

theorem many {A : Set Plane} (ha : IsPreconnected A) (ht : ∀ i, (T i).good)
    (hs : ∀ i, (T i).region ⊆ interior A)
    (hd : Pairwise fun i j => Disjoint (T i).region (T j).region) (I : Finset (Fin n)) :
    Polygonal (regions T I) ∧ Counts (regions T I) I.card ∧
    componentsOf (regions T I) = (fun i => (T i).region) '' ↑I ∧
    IsPreconnected (A \ regions T I) ∧
    (componentsOf (interior A \ regions T I)).encard = (innerComponents A).encard := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [regions,Finset.notMem_empty,iUnion_of_empty,iUnion_empty,Finset.card_empty,
      Finset.coe_empty,image_empty,sdiff_empty]
    exact ⟨Polygonal.empty, Counts.empty, by simp [componentsOf],ha,rfl⟩
  | @insert i I hi ih =>
    obtain ⟨hp,hc,he,hn,hn'⟩ := ih
    have hg : regions T (insert i I) = (T i).region ∪ regions T I := by
      simp [regions]
    have dis : Disjoint (T i).region (regions T I) := by
      apply disjoint_left.mpr
      intro p hm hx
      obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hx
      exact disjoint_left.mp (hd (i := i) (j := j) (fun h => hi (h.symm ▸ hj))) hm hj'
    have sub : (T i).region ⊆ interior A \ regions T I :=
      fun _ hx => ⟨hs i hx,disjoint_left.mp dis hx⟩
    have op : IsOpen (interior A \ regions T I) := isOpen_interior.sdiff hp.closed
    rw [hg]
    refine ⟨(Polygonal.tri (ht i)).union hp (dis.mono interior_subset interior_subset),
      ?_,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi,add_comm]
      exact (Solid.tri (ht i)).count.union hc dis
    · rw [(componentsOf.union (T i).compact.isClosed hp.closed dis (Subset.refl _)
        (Subset.refl _)).1,componentsOf.single (Solid.tri (ht i)).connected
          ⟨_,(T i).member_a⟩,he,Finset.coe_insert,image_insert_eq,singleton_union]
    · rw [union_comm,← Set.sdiff_sdiff]
      exact connected hn (ht i)
        (sub.trans (interior_maximal (fun _ hx => ⟨interior_subset hx.1,hx.2⟩) op))
    · rw [union_comm,← Set.sdiff_sdiff,count (ht i) (sub.trans (interior_maximal (Subset.refl _) op))]
      exact hn'

def holes := ⋃ i, (T i).region

theorem cut {A : Set Plane} (ha : Polygonal A) (hcon : IsPreconnected A) (ht : ∀ i, (T i).good)
    (hs : ∀ i, (T i).region ⊆ interior A)
    (hd : Pairwise fun i j => Disjoint (T i).region (T j).region) :
    Polygonal (holes T) ∧ Counts (holes T) n ∧
    componentsOf (holes T) = range (fun i => (T i).region) ∧
    Polygonal (closure (A \ holes T)) ∧ IsPreconnected (closure (A \ holes T)) ∧
    (innerComponents (closure (A \ holes T))).encard = (innerComponents A).encard ∧
    A = closure (A \ holes T) ∪ holes T ∧ Apart (closure (A \ holes T)) (holes T) := by
  have h := many T hcon ht hs hd Finset.univ
  have hu : regions T Finset.univ = holes T := by simp [regions,holes]
  rw [hu,Finset.coe_univ,image_univ,Finset.card_univ,Fintype.card_fin] at h
  obtain ⟨hp,hc,he,hn,hg⟩ := h
  have sub : holes T ⊆ A := iUnion_subset fun i => (hs i).trans interior_subset
  obtain ⟨hy,he',hd'⟩ := ha.remove hp sub
  refine ⟨hp,hc,he,hy,hn.closure,?_,he',hd'⟩
  rw [innerComponents,interior_cut ha hp sub]
  exact hg

theorem left_open {U V : Set Plane} (hu : IsOpen U) (hv : IsOpen V)
    (hd : Disjoint U V) {x : Plane} (hx : x ∈ U) :
    connectedComponentIn (U ∪ V) x = connectedComponentIn U x := by
  have h : x ∈ U ∪ V := Or.inl hx
  refine Subset.antisymm ?_ (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) ((connectedComponentIn_subset _ _).trans subset_union_left))
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn h)
  rcases isPreconnected_connectedComponentIn.subset_or_subset hu hv hd
      (connectedComponentIn_subset (U ∪ V) x) with e|e
  · exact e
  exact False.elim (disjoint_left.mp hd hx (e (mem_connectedComponentIn h)))

theorem open_count {U V : Set Plane} (hu : IsOpen U) (hv : IsOpen V)
    (hd : Disjoint U V) :
    (componentsOf (U ∪ V)).encard = (componentsOf U).encard + (componentsOf V).encard := by
  have a : connectedComponentIn (U ∪ V) '' U = componentsOf U :=
    image_congr (fun _ hx => left_open hu hv hd hx)
  have b : connectedComponentIn (U ∪ V) '' V = componentsOf V := by
    rw [union_comm]
    exact image_congr (fun _ hx => left_open hv hu hd.symm hx)
  have he : Disjoint (componentsOf U) (componentsOf V) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    have h' : x ∈ connectedComponentIn V y := h.symm ▸ mem_connectedComponentIn hx
    exact disjoint_left.mp hd hx (connectedComponentIn_subset _ _ h')
  rw [componentsOf,image_union,a,b,encard_union_eq he]

theorem touch {S U : Set Plane} (hs : IsClosed S) (hu : IsClosed U)
    (hd : ∀ x ∈ interior (S ∪ U), x ∈ S → x ∉ U) :
    (innerComponents (S ∪ U)).encard = (innerComponents S).encard + (innerComponents U).encard := by
  have he : interior (S ∪ U) = interior S ∪ interior U := by
    refine Subset.antisymm ?_ (union_subset (interior_mono subset_union_left)
      (interior_mono subset_union_right))
    intro p hp
    rcases interior_subset hp with h|h
    · have hsub : interior (S ∪ U) \ U ⊆ S :=
        fun _ hx => (interior_subset hx.1).resolve_right hx.2
      exact Or.inl (interior_maximal hsub (isOpen_interior.sdiff hu)
        ⟨hp,hd _ hp h⟩)
    · have hsub : interior (S ∪ U) \ S ⊆ U :=
        fun _ hx => (interior_subset hx.1).resolve_left hx.2
      exact Or.inr (interior_maximal hsub (isOpen_interior.sdiff hs)
        ⟨hp,fun e => hd _ hp e h⟩)
  have g : Disjoint (interior S) (interior U) := disjoint_left.mpr fun _ hx hy =>
    hd _ (interior_mono subset_union_left hx) (interior_subset hx) (interior_subset hy)
  change (componentsOf (interior (S ∪ U))).encard = _
  rw [he,open_count isOpen_interior isOpen_interior g]
  rfl

theorem inner_union {S U : Set Plane} (hs : IsClosed S) (hu : IsClosed U) (hd : Disjoint S U) :
    (innerComponents (S ∪ U)).encard = (innerComponents S).encard + (innerComponents U).encard :=
  touch hs hu (fun _ _ e => disjoint_left.mp hd e)

end Dissections.Puncture
