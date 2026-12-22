module

public import Dissections.Blocks

/-!
# Finite polygonal assemblies and component diameters

Empty assemblies are allowed as intermediate objects. Every nonempty
assembly is a union of genuine closed triangles with disjoint interiors.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

def Polygonal (S : Set Plane) : Prop :=
  ∃ L : Patch Plane, Patch.valid L ∧ noOverlaps L ∧ S = Patch.region L

/-- There is a presentation using exactly n closed triangles, with
positive areas and pairwise disjoint interiors. This does not assert minimality. -/
def Triangulated (S : Set Plane) (n : ℕ) : Prop :=
  ∃ L : Patch Plane, L.length = n ∧ Patch.valid L ∧ noOverlaps L ∧ S = Patch.region L

namespace Triangulated

theorem poly {S : Set Plane} {n : ℕ} (h : Triangulated S n) : Polygonal S := by
  obtain ⟨L,_,hL⟩ := h
  exact ⟨L,hL⟩

theorem empty : Triangulated ∅ 0 :=
  ⟨[],rfl,by simp [Patch.valid],.nil,by ext; simp [Patch.region]⟩

theorem tri {T : Tri Plane} (h : T.good) : Triangulated T.region 1 :=
  ⟨[T],rfl,by simpa [Patch.valid],by simp [noOverlaps],(Patch.region_single _).symm⟩

theorem union {A B : Set Plane} {a b : ℕ} (h : Triangulated A a) (g : Triangulated B b)
    (hd : Apart A B) : Triangulated (A ∪ B) (a + b) := by
  obtain ⟨L,rfl,hv,hp,rfl⟩ := h
  obtain ⟨R,rfl,gv,gp,rfl⟩ := g
  refine ⟨L ++ R,List.length_append,?_, List.pairwise_append.mpr ⟨hp,gp,?_⟩,(Patch.union_append _ _).symm⟩
  · intro T ht
    exact (List.mem_append.mp ht).elim (hv T) (gv T)
  · intro T ht U hu
    exact hd.smaller (fun _ hx => ⟨T,ht,hx⟩) (fun _ hx => ⟨U,hu,hx⟩)

theorem reflect {S : Set Plane} {n : ℕ} (h : Triangulated S n) :
    Triangulated (Dodecagon.Family.mirror '' S) n := by
  let f := Dodecagon.Family.mirror
  obtain ⟨L,rfl,hv,hp,rfl⟩ := h
  let m := fun T : Tri Plane => (T.map f).swap
  have he (T : Tri Plane) : (m T).region = f '' T.region :=
    (Tri.swap_region _).trans (Tri.image_region _ _).symm
  refine ⟨L.map m,List.length_map m,?_,?_,?_⟩
  · intro U hU
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hU
    exact Dodecagon.Family.mirror_good (hv _ hT)
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hp
    intro T U hTU
    rw [he,he]
    exact Apart.image hTU f.toHomeomorph
  · ext p
    constructor
    · rintro ⟨q,⟨T,hT,hq⟩,rfl⟩
      refine ⟨m T,List.mem_map_of_mem hT,?_⟩
      rw [he]
      exact mem_image_of_mem _ hq
    · rintro ⟨U,hU,hp⟩
      obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hU
      rw [he] at hp
      obtain ⟨q,hq,rfl⟩ := hp
      exact ⟨q,⟨T,hT,hq⟩,rfl⟩

end Triangulated

namespace Polygonal

theorem empty : Polygonal ∅ :=
  ⟨[],by simp [Patch.valid],.nil,by ext; simp [Patch.region]⟩

theorem tri {T : Tri Plane} (h : T.good) : Polygonal T.region :=
  ⟨[T], by simpa [Patch.valid], by simp [noOverlaps], (Patch.region_single _).symm⟩

theorem compact {S : Set Plane} (h : Polygonal S) : IsCompact S := by
  obtain ⟨L,_,_,rfl⟩ := h
  exact Patch.compact L

theorem closed {S : Set Plane} (h : Polygonal S) : IsClosed S := h.compact.isClosed

theorem dense {S : Set Plane} (h : Polygonal S) : S ⊆ closure (interior S) := by
  obtain ⟨L,hv,_,rfl⟩ := h
  exact Patch.dense hv

theorem thick {S : Set Plane} (h : Polygonal S) (he : S.Nonempty) :
    (interior S).Nonempty := by
  obtain ⟨L,hv,_,rfl⟩ := h
  obtain ⟨_,T,hT,_⟩ := he
  exact Patch.hasInterior hv (List.ne_nil_of_mem hT)

theorem union {A B : Set Plane} (h : Polygonal A) (g : Polygonal B)
    (hd : Apart A B) : Polygonal (A ∪ B) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨R,hR⟩ := g
  have ha : Triangulated A L.length := ⟨L,rfl,hL⟩
  have hb : Triangulated B R.length := ⟨R,rfl,hR⟩
  exact (ha.union hb hd).poly

theorem reflect {S : Set Plane} (h : Polygonal S) :
    Polygonal (Dodecagon.Family.mirror '' S) := by
  obtain ⟨L,hL⟩ := h
  have hs : Triangulated S L.length := ⟨L,rfl,hL⟩
  exact hs.reflect.poly

theorem closure_cut {A B : Set Plane} (ha : Polygonal A) (hb : Polygonal B)
    (hd : Apart A B) : closure ((A ∪ B) \ B) = A := by
  have hsub : B ⊆ (interior A)ᶜ := hb.dense.trans
    (closure_minimal (fun _ hq hp => disjoint_left.mp hd hp hq) isOpen_interior.isClosed_compl)
  exact Subset.antisymm (closure_minimal (fun _ hp => hp.1.resolve_right hp.2) ha.closed)
    (ha.dense.trans (closure_mono fun _ hp => ⟨Or.inl (interior_subset hp),
        fun h => hsub h hp⟩))

end Polygonal

/-- All diameters of connected components of a closed shape, as a set. -/
def componentDiameters (S : Set Plane) : Set ℝ :=
  {d | ∃ p ∈ S, diam (connectedComponentIn S p) = d}

namespace componentDiameters

theorem eq_on_left {A B : Set Plane} (ha : IsClosed A) (hb : IsClosed B)
    (hd : Disjoint A B) {x : Plane} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn A x := by
  let W := connectedComponentIn (A ∪ B) x
  have hp : x ∈ W := mem_connectedComponentIn (Or.inl hx)
  have hw : IsPreconnected W := isPreconnected_connectedComponentIn
  have hs : W ⊆ A ∪ B := connectedComponentIn_subset _ _
  have he : W ∩ (A ∩ B) = ∅ := by rw [disjoint_iff_inter_eq_empty.mp hd,inter_empty]
  have hW : W ⊆ A := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hw A B ha hb hs he with h|h
    · exact h
    · exact False.elim (disjoint_left.mp hd hx (h hp))
  exact Subset.antisymm (hw.subset_connectedComponentIn hp hW)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) ((connectedComponentIn_subset _ _).trans subset_union_left))

theorem union {A B : Set Plane} (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) :
    componentDiameters (A ∪ B) = componentDiameters A ∪ componentDiameters B := by
  have h₁ := fun {x} (hx : x ∈ A) => eq_on_left ha hb hd hx
  have h₂ {x} (hx : x ∈ B) :
      connectedComponentIn (A ∪ B) x = connectedComponentIn B x := by
    rw [union_comm,eq_on_left hb ha hd.symm hx]
  ext d
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases hx with hx|hx
    · exact Or.inl ⟨x,hx,congrArg diam (h₁ hx).symm⟩
    · exact Or.inr ⟨x,hx,congrArg diam (h₂ hx).symm⟩
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨x,Or.inl hx,congrArg diam (h₁ hx)⟩
    · exact ⟨x,Or.inr hx,congrArg diam (h₂ hx)⟩

theorem image (S : Set Plane) (f : Plane ≃ᵢ Plane) :
    componentDiameters (f '' S) = componentDiameters S := by
  have he {p : Plane} (hp : p ∈ S) :
      diam (connectedComponentIn (f '' S) (f p)) = diam (connectedComponentIn S p) :=
    (congrArg diam (f.toHomeomorph.image_connectedComponentIn hp).symm).trans (f.diam_image _)
  ext d
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,(he hp).symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨f p,mem_image_of_mem _ hp,he hp⟩

theorem single {S : Set Plane} (hc : IsPreconnected S) (hn : S.Nonempty) :
    componentDiameters S = {diam S} := by
  have he {p : Plane} (hp : p ∈ S) : connectedComponentIn S p = S :=
    Subset.antisymm (connectedComponentIn_subset _ _) (hc.subset_connectedComponentIn hp (Subset.refl _))
  ext d
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [he hp]
    rfl
  · rintro rfl
    obtain ⟨p,hp⟩ := hn
    exact ⟨p,hp,congrArg diam (he hp)⟩

theorem lower {S : Set Plane} {d r : ℝ} (hc : IsCompact S) (h : Spans S d)
    (hr : r ∈ componentDiameters S) : d ≤ r := by
  obtain ⟨p,hp,rfl⟩ := hr
  obtain ⟨W,hs,hw,hc',hd⟩ := h p hp
  exact hd.trans (diam_mono (hc'.subset_connectedComponentIn hw hs)
    (hc.isBounded.subset (connectedComponentIn_subset _ _)))

end componentDiameters
end Dissections
