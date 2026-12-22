module

public import Dissections.Bands

/-!
# Counting components with and without the boundary

Components of a set and of its interior need not agree. A decomposition
into disjoint closed pieces, each with dense connected interior, gives an
exact count for both. We keep the cardinalities extended until the end.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

def componentsOf (S : Set Plane) : Set (Set Plane) :=
  connectedComponentIn S '' S

theorem diameters_eq (S : Set Plane) :
    componentDiameters S = diam '' componentsOf S := by
  rw [componentsOf,image_image]
  rfl

theorem componentsOf.image (H : Plane ≃ₜ Plane) (S : Set Plane) :
    componentsOf (H '' S) = (fun A => H '' A) '' componentsOf S := by
  ext V
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,H.image_connectedComponentIn hp⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,mem_image_of_mem _ hp,(H.image_connectedComponentIn hp).symm⟩

theorem componentsOf.left {A B U V : Set Plane}
    (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B)
    (hu : U ⊆ A) (hv : V ⊆ B) {p : Plane} (hp : p ∈ U) :
    connectedComponentIn (U ∪ V) p = connectedComponentIn U p := by
  let W := connectedComponentIn (U ∪ V) p
  have hw : IsPreconnected W := isPreconnected_connectedComponentIn
  have hmem : p ∈ W := mem_connectedComponentIn (Or.inl hp)
  have hsub : W ⊆ U ∪ V := connectedComponentIn_subset _ _
  have hA : W ⊆ A := by
    have hc : W ⊆ A ∪ B := hsub.trans (union_subset_union hu hv)
    have he : W ∩ (A ∩ B) = ∅ := by rw [disjoint_iff_inter_eq_empty.mp hd,inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hw A B ha hb hc he with h|h
    · exact h
    · exact False.elim (disjoint_left.mp hd (hu hp) (h hmem))
  exact Subset.antisymm
    (hw.subset_connectedComponentIn hmem fun _ hx =>
      (hsub hx).resolve_right fun hh => disjoint_left.mp hd (hA hx) (hv hh))
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hp) ((connectedComponentIn_subset _ _).trans subset_union_left))

theorem componentsOf.union {A B U V : Set Plane}
    (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) (hu : U ⊆ A) (hv : V ⊆ B) :
    componentsOf (U ∪ V) = componentsOf U ∪ componentsOf V ∧
      Disjoint (componentsOf U) (componentsOf V) := by
  have h₁ := fun {x} (hx : x ∈ U) => componentsOf.left ha hb hd hu hv hx
  have h₂ {x} (hx : x ∈ V) :
      connectedComponentIn (U ∪ V) x = connectedComponentIn V x := by
    rw [union_comm,componentsOf.left hb ha hd.symm hv hu hx]
  constructor
  · ext W
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases hx with hx|hx
      · exact Or.inl ⟨x,hx,(h₁ hx).symm⟩
      · exact Or.inr ⟨x,hx,(h₂ hx).symm⟩
    · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
      · exact ⟨x,Or.inl hx,h₁ hx⟩
      · exact ⟨x,Or.inr hx,h₂ hx⟩
  · apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    have hh : p ∈ connectedComponentIn V q := he.symm ▸ mem_connectedComponentIn hp
    exact disjoint_left.mp hd (hu hp) (hv (connectedComponentIn_subset _ _ hh))

theorem componentsOf.single {S : Set Plane} (hc : IsPreconnected S) (hn : S.Nonempty) :
    componentsOf S = {S} := by
  have he {p : Plane} (hp : p ∈ S) : connectedComponentIn S p = S :=
    Subset.antisymm (connectedComponentIn_subset _ _) (hc.subset_connectedComponentIn hp (Subset.refl _))
  ext K
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact he hp
  · rintro rfl
    obtain ⟨p,hp⟩ := hn
    exact ⟨p,hp,he hp⟩

structure Counts (S : Set Plane) (n : ℕ) : Prop where
  closed : IsClosed S
  whole : (componentsOf S).encard = n
  inner : (innerComponents S).encard = n

namespace Counts
variable {S T : Set Plane} {n m : ℕ}

theorem empty : Counts ∅ 0 := by
  constructor <;> simp [componentsOf,innerComponents]

theorem ncard (h : Counts S n) :
    (componentsOf S).ncard = n ∧ (innerComponents S).ncard = n := by
  simp only [ncard_def,h.whole,h.inner,ENat.toNat_natCast,and_self]

theorem image (H : Plane ≃ₜ Plane) (h : Counts S n) : Counts (H '' S) n := by
  have hi := Set.image_injective.mpr H.injective
  refine ⟨H.isClosedMap S h.closed,?_,?_⟩
  · rw [componentsOf.image,hi.encard_image,h.whole]
  · rw [innerComponents_image,hi.encard_image,h.inner]

theorem union (h : Counts S n) (g : Counts T m) (hd : Disjoint S T) : Counts (S ∪ T) (n + m) := by
  have he : interior (S ∪ T) = interior S ∪ interior T := by
    refine Subset.antisymm ?_ (union_subset (interior_mono subset_union_left)
      (interior_mono subset_union_right))
    intro p hp
    rcases interior_subset hp with hs|ht
    · have hsub : interior (S ∪ T) \ T ⊆ S :=
        fun _ hx => (interior_subset hx.1).resolve_right hx.2
      exact Or.inl (interior_maximal hsub (isOpen_interior.sdiff g.closed)
        ⟨hp,disjoint_left.mp hd hs⟩)
    · have hsub : interior (S ∪ T) \ S ⊆ T :=
        fun _ hx => (interior_subset hx.1).resolve_left hx.2
      exact Or.inr (interior_maximal hsub (isOpen_interior.sdiff h.closed)
        ⟨hp,disjoint_left.mp hd.symm ht⟩)
  refine ⟨h.closed.union g.closed,?_,?_⟩
  · obtain ⟨hu,hv⟩ := componentsOf.union h.closed g.closed hd (Subset.refl _) (Subset.refl _)
    rw [hu,encard_union_eq hv,h.whole,g.whole,Nat.cast_add]
  · obtain ⟨hu,hv⟩ := componentsOf.union h.closed g.closed hd interior_subset interior_subset
    change (componentsOf (interior (S ∪ T))).encard = _
    rw [he,hu,encard_union_eq hv]
    exact congrArg₂ (· + ·) h.inner g.inner |>.trans (Nat.cast_add n m).symm

end Counts

/-- A closed set with a nonempty, dense, connected interior. -/
structure Solid (S : Set Plane) : Prop where
  closed : IsClosed S
  dense : S ⊆ closure (interior S)
  thick : (interior S).Nonempty
  inside : IsPreconnected (interior S)

namespace Solid
variable {S T : Set Plane}

theorem connected (h : Solid S) : IsPreconnected S :=
  h.inside.subset_closure interior_subset h.dense

theorem count (h : Solid S) : Counts S 1 := by
  refine ⟨h.closed,?_,?_⟩
  · rw [componentsOf.single h.connected (h.thick.mono interior_subset),encard_singleton,Nat.cast_one]
  · change (componentsOf (interior S)).encard = _
    rw [componentsOf.single h.inside h.thick,encard_singleton,Nat.cast_one]

theorem block {L : Patch Plane} (h : Patch.ConnectedBlock L) : Solid (Patch.region L) :=
  ⟨Patch.closed _,Patch.dense h.valid,Patch.hasInterior h.valid h.nonempty,h.connected⟩

theorem tri {t : Tri Plane} (h : t.good) : Solid t.region := by
  simpa only [Patch.region_single] using block (Patch.ConnectedBlock.single h)

theorem glue (hs : Solid S) (ht : Solid T) {u v : Tri Plane} {a b : Plane}
    (hu : u.good) (hv : v.good) (hU : u.region ⊆ S) (hV : v.region ⊆ T)
    (he : (a,b) ∈ u.edges) (hf : (b,a) ∈ v.edges) : Solid (S ∪ T) := by
  obtain ⟨p,hp,hq,hi⟩ := midpoint_link hu hv he hf
  have hi' := interior_mono (union_subset_union hU hV) hi
  refine ⟨hs.closed.union ht.closed,?_,⟨p,hi'⟩,
    glue_interiors hs.dense ht.dense hs.inside ht.inside (hU hp) (hV hq) hi'⟩
  exact union_subset (hs.dense.trans (closure_mono (interior_mono subset_union_left)))
    (ht.dense.trans (closure_mono (interior_mono subset_union_right)))

end Solid

theorem Patch.blocks_counts (L : List (Patch Plane))
    (hc : ∀ A ∈ L, ConnectedBlock A)
    (hd : L.Pairwise (fun A B => Disjoint (region A) (region B))) :
    Counts (region L.flatten) L.length := by
  induction L with
  | nil =>
    have he : region ([] : Patch Plane) = ∅ := by ext; simp [region]
    rw [List.flatten_nil,List.length_nil,he]
    exact Counts.empty
  | cons A L ih =>
    obtain ⟨ha,hL⟩ := List.pairwise_cons.mp hd
    have gap : Disjoint (region A) (region L.flatten) := by
      apply disjoint_left.mpr
      rintro p hp ⟨T,hT,hq⟩
      obtain ⟨B,hB,ht⟩ := List.mem_flatten.mp hT
      exact disjoint_left.mp (ha B hB) hp ⟨T,ht,hq⟩
    rw [List.flatten_cons,union_append,List.length_cons,Nat.add_comm]
    exact (Solid.block (hc A List.mem_cons_self)).count.union
      (ih (fun B hB => hc B (List.mem_cons_of_mem _ hB)) hL) gap

end Dissections
