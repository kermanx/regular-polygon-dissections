module

public import Dissections.Counts
public import Dissections.Puncture

/-! # Removing a set surrounded by a connected open collar preserves component counts -/

@[expose] public section
noncomputable section
namespace Dissections.Puncture
open Set

structure Collar (A B H : Set Plane) : Prop where
  closed : IsClosed B
  opens : IsOpen H
  connected : IsPreconnected H
  covers : A ∩ B ⊆ H
  inside : H ⊆ A
  rest : IsConnected (H \ B)

namespace Collar
variable {A B H : Set Plane} (g : Collar A B H)
include g

theorem part {C : Set Plane} (hc : C ∈ componentsOf A) :
    IsConnected (C \ B) := by
  obtain ⟨p,hp,rfl⟩ := hc
  let C := connectedComponentIn A p
  by_cases h : (C ∩ B).Nonempty
  · obtain ⟨x,hx,hx'⟩ := h
    have bs : C ∩ B ⊆ H := fun _ hm => g.covers ⟨connectedComponentIn_subset _ _ hm.1,hm.2⟩
    have sub : H ⊆ C := by
      rw [show C = connectedComponentIn A x from connectedComponentIn_eq hx]
      exact g.connected.subset_connectedComponentIn (bs ⟨hx,hx'⟩) g.inside
    obtain ⟨z,hz,hz'⟩ := g.rest.nonempty
    exact ⟨⟨z,sub hz,hz'⟩,
      connected_core isPreconnected_connectedComponentIn g.closed g.opens bs sub g.rest⟩
  have he : C \ B = C := Subset.antisymm sdiff_subset
    (fun x hx => ⟨hx,fun hm => h ⟨x,hx,hm⟩⟩)
  change IsConnected (C \ B)
  rw [he]
  exact ⟨⟨p,mem_connectedComponentIn hp⟩,isPreconnected_connectedComponentIn⟩

theorem component {p : Plane} (hp : p ∈ A \ B) :
    connectedComponentIn (A \ B) p = connectedComponentIn A p \ B := by
  have sub := connectedComponentIn_subset (A \ B) p
  have sub' : connectedComponentIn (A \ B) p ⊆ connectedComponentIn A p :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hp) (sub.trans sdiff_subset)
  exact Subset.antisymm (fun _ hx => ⟨sub' hx,(sub hx).2⟩)
    ((g.part (show connectedComponentIn A p ∈ componentsOf A from
      ⟨p,hp.1,rfl⟩)).isPreconnected.subset_connectedComponentIn
        ⟨mem_connectedComponentIn hp.1,hp.2⟩
        (fun _ hx => ⟨connectedComponentIn_subset _ _ hx.1,hx.2⟩))

theorem count : (componentsOf (A \ B)).encard = (componentsOf A).encard := by
  let f (C : Set Plane) := C \ B
  have he : componentsOf (A \ B) = f '' componentsOf A := by
    ext C
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,⟨p,hp.1,rfl⟩,(g.component hp).symm⟩
    · rintro ⟨_,hc,rfl⟩
      obtain ⟨q,hq,hq'⟩ := (g.part hc).nonempty
      obtain ⟨p,hp,rfl⟩ := hc
      have hm : q ∈ A \ B := ⟨connectedComponentIn_subset _ _ hq,hq'⟩
      refine ⟨q,hm,?_⟩
      rw [g.component hm,← connectedComponentIn_eq hq]
  have hi : InjOn f (componentsOf A) := by
    rintro C hc D hd eq
    obtain ⟨x,hx⟩ := (g.part hc).nonempty
    have hx' : x ∈ f D := eq ▸ (show x ∈ f C from hx)
    obtain ⟨p,_,rfl⟩ := hc
    obtain ⟨q,_,rfl⟩ := hd
    exact (connectedComponentIn_eq hx.1).trans (connectedComponentIn_eq hx'.1).symm
  rw [he,hi.encard_image]

end Collar

theorem count {A : Set Plane} {T : Tri Plane} (ht : T.good) (hs : T.region ⊆ interior A) :
    (componentsOf (A \ T.region)).encard = (componentsOf A).encard := by
  obtain ⟨H,ho,hv,bs,ha,hd⟩ := neighborhood ht hs
  exact (show Collar A T.region H from ⟨T.compact.isClosed,ho,hv.isPreconnected,
    inter_subset_right.trans bs,ha,hd⟩).count

theorem interior_cut {A B : Set Plane} (ha : Polygonal A) (hb : Polygonal B) (hs : B ⊆ A) :
    interior (closure (A \ B)) = interior A \ B := by
  have hd := (ha.remove hb hs).2.2
  have hsub : B ⊆ (interior (closure (A \ B)))ᶜ := hb.dense.trans
    (closure_minimal (fun _ hq hp => disjoint_left.mp hd hp hq) isOpen_interior.isClosed_compl)
  exact Subset.antisymm
    (fun _ hp => ⟨interior_mono (closure_minimal sdiff_subset ha.closed) hp,fun h => hsub h hp⟩)
    (interior_maximal (fun _ hp => subset_closure ⟨interior_subset hp.1,hp.2⟩)
      (isOpen_interior.sdiff hb.closed))

theorem inner {A : Set Plane} {T : Tri Plane} (ha : Polygonal A)
    (ht : T.good) (hs : T.region ⊆ interior A) :
    (innerComponents (closure (A \ T.region))).encard = (innerComponents A).encard := by
  change (componentsOf (interior (closure (A \ T.region)))).encard = _
  rw [interior_cut ha (Polygonal.tri ht) (hs.trans interior_subset)]
  exact count ht (by rwa [interior_interior])

end Dissections.Puncture
