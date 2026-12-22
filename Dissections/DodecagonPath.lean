module

public import Dissections.PathCheck
public import Dissections.DodecagonPathWalk
public import Dissections.DodecagonPathComp

/-! # Path-connected parts with the very same sixteen isometries -/

@[expose] public section
noncomputable section
namespace Dissections
open Set MeasureTheory

namespace DodecagonPath
open Dodecagon (grid place)

theorem certificate : accepts grid Dodecagon.boundary Dodecagon.motions prototype joins := checked

def proto := Patch.region (prototype.map (Tri.map grid.read))

theorem tiling : Tiling (fun i => place i '' proto) (regularPolygon 12) := by
  rw [← Dodecagon.target]
  exact certificate.tiling

theorem path : IsPathConnected proto := by
  rw [proto,region_perm (G := grid.toChart) walk_perm]
  exact vertexChain_path _ walk_connected

theorem part_path (i : Fin 16) : IsPathConnected (place i '' proto) :=
  path.image (place i).continuous

theorem part_mesh (i : Fin 16) : Triangulated (place i '' proto) 151 :=
  certificate.triangulated i

theorem mesh : Triangulated proto 151 := by
  have h : ⇑(place 0) = id := funext fun p => (Dodecagon.placement 0 p).trans rfl
  simpa only [h,image_id] using part_mesh 0

theorem component_count : (innerComponents proto).ncard = 91 :=
  accepts.componentsWith (L := blocks) certificate 0
    (witnesses steps) (witnesses_subset steps) blocks_checked

theorem part_components (i : Fin 16) : (innerComponents (place i '' proto)).ncard = 91 :=
  (innerComponents_ncard (place i).toHomeomorph proto).trans component_count

theorem part_closed_components (i : Fin 16) : (componentsOf (place i '' proto)).ncard = 1 :=
  one_closed_component (part_path i)

theorem part_area (i : Fin 16) :
    0 < volume (place i '' proto) ∧ volume (place i '' proto) < ⊤ ∧
      volume (regularPolygon 12) = 16 * volume (place i '' proto) := by
  rw [← Dodecagon.target]
  have h := certificate.area i
  change _ ∧ _ ∧ _ = ((16 : ℕ) : ENNReal) * _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end DodecagonPath

open Dodecagon (place)
open DodecagonPath in
/-- The same maps used for the seventeen-triangle dissection can move a
path-connected prototype instead. All the point contacts remain in the set. -/
theorem dodecagon_connected :
    ∃ X : Set Plane, Triangulated X 151 ∧ IsPathConnected X ∧
      Tiling (fun i => place i '' X) (regularPolygon 12) ∧
      ∀ i, IsPathConnected (place i '' X) ∧
        (componentsOf (place i '' X)).ncard = 1 ∧
        (innerComponents (place i '' X)).ncard = 91 ∧
        0 < volume (place i '' X) ∧ volume (place i '' X) < ⊤ ∧
        volume (regularPolygon 12) = 16 * volume (place i '' X) :=
  ⟨proto,mesh,path,tiling,
   fun i => ⟨part_path i,part_closed_components i,part_components i,part_area i⟩⟩

theorem dodecagon_connected_triangles : noOverlaps (allCells fun i =>
    ((Dodecagon.motions i).patch 3 DodecagonPath.prototype).map
      (Tri.map Dodecagon.grid.out.read)) :=
  DodecagonPath.certificate.all_triangles

end Dissections
