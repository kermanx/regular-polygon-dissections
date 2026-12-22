module

public import Dissections.Pentagon
public import Dissections.PentagonComp

/-! # Topology and area of the four pentagon parts -/

@[expose] public section
noncomputable section
namespace Dissections
open Set MeasureTheory

namespace Pentagon

theorem component_count : (innerComponents proto).ncard = 91 :=
  accepts.componentsWith (L := blocks) certificate 0
    (witnesses steps) (witnesses_subset steps) blocks_checked

theorem part_components (i : Fin 4) : (innerComponents (place i '' proto)).ncard = 91 :=
  (innerComponents_ncard (place i).toHomeomorph proto).trans component_count

theorem part_closed_components (i : Fin 4) : (componentsOf (place i '' proto)).ncard = 1 :=
  one_closed_component (part_path i)

end Pentagon

theorem pentagon_in_four : HasDissection (regularPolygon 5) 4 175 :=
  Pentagon.certificate.dissection Pentagon.target (by rfl) Pentagon.prototype_positive

theorem pentagon_triangles : noOverlaps (allCells fun i =>
    ((Pentagon.motions i).patch 5 Pentagon.prototype).map (Tri.map Pentagon.grid.out.read)) :=
  Pentagon.certificate.all_triangles

open Pentagon in
/-- The prototype and all four parts are path connected as closed sets,
including point contacts. The theorem also counts interior components. -/
theorem pentagon_connected :
    ∃ (X : Set Plane) (g : Fin 4 → Plane ≃ᵢ Plane),
      Triangulated X 175 ∧ IsPathConnected X ∧
      Tiling (fun i => g i '' X) (regularPolygon 5) ∧
      ∀ i, IsPathConnected (g i '' X) ∧
        (componentsOf (g i '' X)).ncard = 1 ∧
        (innerComponents (g i '' X)).ncard = 91 ∧
        0 < volume (g i '' X) ∧ volume (g i '' X) < ⊤ ∧
        volume (regularPolygon 5) = 4 * volume (g i '' X) :=
  ⟨proto,fun i => (place i).toIsometryEquiv,mesh,path,tiling,
   fun i => ⟨part_path i,part_closed_components i,part_components i,part_area i⟩⟩

end Dissections
