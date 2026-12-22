module

public import Dissections.WindowDisk

/-!
# A literal copy of any polygonal pattern

Every input is a finite union of closed triangles, with interior-disjoint
triangulation, contained in the same disk. The output is another such
union. The 16 motions are fixed once and for all. The prescribed drawing
is an isolated subassembly, including all its boundary points.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

theorem isolated_components {A B : Set Plane}
    (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) :
    componentsOf A ⊆ componentsOf (A ∪ B) ∧
    innerComponents A ⊆ innerComponents (A ∪ B) := by
  have he : interior (A ∪ B) = interior A ∪ interior B := by
    refine Subset.antisymm ?_ (union_subset (interior_mono subset_union_left)
      (interior_mono subset_union_right))
    intro p hp
    rcases interior_subset hp with hs|ht
    · have hsub : interior (A ∪ B) \ B ⊆ A :=
        fun _ hx => (interior_subset hx.1).resolve_right hx.2
      exact Or.inl (interior_maximal hsub (isOpen_interior.sdiff hb)
        ⟨hp,disjoint_left.mp hd hs⟩)
    · have hsub : interior (A ∪ B) \ A ⊆ B :=
        fun _ hx => (interior_subset hx.1).resolve_left hx.2
      exact Or.inr (interior_maximal hsub (isOpen_interior.sdiff ha)
        ⟨hp,disjoint_left.mp hd.symm ht⟩)
  constructor
  · rw [(componentsOf.union ha hb hd (Subset.refl _) (Subset.refl _)).1]
    exact subset_union_left
  · change componentsOf (interior A) ⊆ componentsOf (interior (A ∪ B))
    rw [he,(componentsOf.union ha hb hd interior_subset interior_subset).1]
    exact subset_union_left

namespace Dodecagon.Family

def pairRegion (S : Set Plane) :=
  mirror.symm '' S ∪ flipBD '' (mirror.symm '' S)

def retained (S : Set Plane) := closure (proto \ pairRegion S)

def imprint (S : Set Plane) := retained S ∪ mirror '' pairRegion S

def mate := (mirror.symm.trans flipBD).trans mirror

theorem pair_eq (S : Set Plane) : mirror '' pairRegion S = S ∪ mate '' S := by
  rw [pairRegion,image_union,image_image,image_image,image_image]
  simp only [AffineIsometryEquiv.apply_symm_apply,image_id']
  rfl

theorem pair_exchange (S : Set Plane) : Exchangeable (pairRegion S) := by
  apply invariant_exchange
  rw [pairRegion,image_union,image_image flipBD flipBD]
  simp only [flip_twice,image_id']
  rw [union_comm]

theorem pullback {S : Set Plane} (h : S ⊆ window) : mirror.symm '' S ⊆ disk := by
  rw [window_eq] at h
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨q,hq,rfl⟩ := h hp
  rwa [mirror.symm_apply_apply]

theorem pair_poly {S : Set Plane} (hs : Polygonal S) (h : S ⊆ window) :
    Polygonal (pairRegion S) := by
  have u := hs.map mirror.symm
  have d := disks_disjoint.mono (pullback h) (image_mono (f := flipBD) (pullback h))
  exact u.union (u.map flipBD) (d.mono interior_subset interior_subset)

theorem pair_sub {S : Set Plane} (h : S ⊆ window) : pairRegion S ⊆ chip (1/2) := by
  have hu := (pullback h).trans disk_sub
  exact union_subset hu ((image_mono (f := flipBD) hu).trans (flip_chip _).subset)

theorem half_sub : chip (1/2) ⊆ proto := by
  rw [(split_proto (by norm_num : (0:ℝ) < 1/2) (by norm_num)).1]
  exact subset_union_right

theorem removal {S : Set Plane} (hs : Polygonal S) (h : S ⊆ window) :
    Polygonal (retained S) ∧ proto = retained S ∪ pairRegion S ∧
    Apart (retained S) (pairRegion S) :=
  original_mesh.poly.remove (pair_poly hs h) ((pair_sub h).trans half_sub)

theorem retained_sub (S : Set Plane) : retained S ⊆ proto :=
  closure_minimal sdiff_subset original_mesh.poly.closed

theorem imprint_bounds {S : Set Plane} (h : S ⊆ window) :
    proto \ chip (1/2) ⊆ imprint S ∧ imprint S ⊆ proto ∪ mirror '' chip (1/2) := by
  refine ⟨?_,union_subset_union (retained_sub S) (image_mono (pair_sub h))⟩
  exact fun _ hp => Or.inl (subset_closure ⟨hp.1,fun e => hp.2 (pair_sub h e)⟩)

theorem imprint_poly {S : Set Plane} (hs : Polygonal S) (h : S ⊆ window) :
    Polygonal (imprint S) := by
  have hd := outside_half.mono (retained_sub S) (image_mono (f := mirror) (pair_sub h))
  exact (removal hs h).1.union (pair_poly hs h).reflect (hd.mono interior_subset interior_subset)

theorem imprint_tiling {S : Set Plane} (hs : Polygonal S) (h : S ⊆ window) :
    Tiling (fun i => place i '' imprint S) (regularPolygon 12) := by
  obtain ⟨hu,he,hd⟩ := removal hs h
  exact assemble hu (pair_poly hs h) he hd (pair_exchange S)

theorem apart_mate : Disjoint window (mate '' window) := by
  have he : mate '' window = mirror '' (flipBD '' disk) := by
    rw [window_eq,image_image,image_image]
    have hm (p : Plane) : mate (mirror p) = mirror (flipBD p) := by
      change mirror (flipBD (mirror.symm (mirror p))) = _
      rw [mirror.symm_apply_apply]
    simp only [hm]
  rw [he,window_eq]
  exact (disjoint_image_iff mirror.injective).mpr disks_disjoint

theorem imprint_extract {S : Set Plane} (hs : Polygonal S) (h : S ⊆ window) :
    imprint S ∩ window = S ∧ componentsOf S ⊆ componentsOf (imprint S) ∧
      innerComponents S ⊆ innerComponents (imprint S) := by
  have he : imprint S = S ∪ (retained S ∪ mate '' S) := by
    rw [imprint,pair_eq,union_left_comm]
  have hd : Disjoint window (retained S ∪ mate '' S) := by
    refine disjoint_union_right.mpr ⟨?_,apart_mate.mono_right (image_mono h)⟩
    rw [window_eq]
    exact outside_half.symm.mono (image_mono disk_sub) (retained_sub S)
  rw [he]
  refine ⟨?_,isolated_components hs.closed
    ((removal hs h).1.closed.union (hs.map mate).closed) (hd.mono_left h)⟩
  exact Subset.antisymm
    (fun _ hp => hp.1.resolve_right (disjoint_left.mp hd hp.2)) (subset_inter subset_union_left h)

end Dodecagon.Family
end Dissections
