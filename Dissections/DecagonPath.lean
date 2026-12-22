module

public import Dissections.Formula
public import Dissections.DecagonPathWalk
public import Dissections.DecagonPathComp
public import Dissections.PathCheck

/-! # Eight path-connected parts of the regular decagon

Here the second seed rotates clockwise through 36 degrees and moves
half a unit to the right. The two seeds and their half-turns are reflected.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Real Set MeasureTheory

namespace DecagonPath

def grid : Grid where
  d := 5
  den := 80
  s := sin (π/5)
  hd := by decide
  hden := by decide
  hs := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  m := 8
  g := 8
  h := ⟨5,-1⟩
  hm := by decide
  hg := by decide
  metric := by norm_num [Quad.val,Decagon.sine_metric]; ring

def rot : MatrixCode := ⟨⟨2,2⟩,⟨-5,1⟩,⟨8,0⟩,⟨2,2⟩⟩

theorem read_vertex (i : Fin 10) : grid.out.read (vertex i) = vertexOnCircle 10 i := by
  refine orbit (n := 9) grid.out vertex 8 rot ?_ ?_ ?_ i
  · rw [show 2 * π / ((9+1 : ℕ) : ℝ) = π / 5 by norm_num; ring]
    constructor <;> norm_num [grid,Grid.out,rot,Quad.val,cos_pi_div_five]
    · ring
    · linear_combination Decagon.sine_metric
    · ring
    · ring
  · change grid.out.read (pt 640 0 0 0) = _
    norm_num [Chart.read,grid,Grid.out,pt,Quad.val]
  · change ∀ i : Fin 9, rot.step.run 5 (vertex i.castSucc) = (vertex i.succ).times 8
    decide +kernel

theorem target : (boundary.map grid.out.read).hull = regularPolygon 10 := by
  apply outline_hull _ vertex boundary _ read_vertex
  decide +kernel

theorem certificate : accepts grid boundary motions prototype joins := checked

def proto := Patch.region (prototype.map (Tri.map grid.read))

def place (i : Fin 8) : Plane ≃ᵃⁱ[ℝ] Plane :=
  grid.motion (motions i) (certificate.matrix_ok i)

theorem tiling : Tiling (fun i => place i '' proto) (regularPolygon 10) := by
  rw [← target]
  exact certificate.tiling

theorem path : IsPathConnected proto := by
  rw [proto,region_perm (G := grid.toChart) walk_perm]
  exact vertexChain_path _ walk_connected

theorem part_path (i : Fin 8) : IsPathConnected (place i '' proto) :=
  path.image (place i).continuous

/-- Clockwise rotation through 36 degrees, followed by a half-unit translation. -/
def second (p : Plane) : Plane := turn (-(π/5)) p + xy (1/2) 0

def formula (i : Fin 8) (p : Plane) : Plane :=
  let q := if i.val % 2 = 1 then second p else p
  let r := if i.val / 2 % 2 = 1 then -q else q
  if 4 ≤ i.val then reflectX r else r

set_option maxHeartbeats 1600000 in
theorem placement (i : Fin 8) (p : Plane) : place i p = formula i p := by
  change grid.linear (motions i) p + grid.out.read (motions i).offset = _
  have hs : 0 < sin (π/5) := grid.hs
  have hb : 5 + -√5 = 8 * sin (π/5)^2 := by linarith [Decagon.sine_metric]
  fin_cases i <;> apply xy_ext <;>
    norm_num [formula, second, reflectX, turn, grid, motions, Grid.linear,
      Grid.out, Chart.read, pt, Quad.val, hb, cos_pi_div_five]
  all_goals field_simp
  all_goals try ring1
  all_goals linear_combination -8 * p 1 * hb

set_option maxRecDepth 8192

theorem part_mesh (i : Fin 8) : Triangulated (place i '' proto) 295 :=
  certificate.triangulated i

theorem mesh : Triangulated proto 295 := by
  have h : ⇑(place 0) = id := funext fun p => (placement 0 p).trans rfl
  simpa only [h,image_id] using part_mesh 0

theorem part_area (i : Fin 8) :
    0 < volume (place i '' proto) ∧ volume (place i '' proto) < ⊤ ∧
      volume (regularPolygon 10) = 8 * volume (place i '' proto) := by
  rw [← target]
  have h := certificate.area i
  change _ ∧ _ ∧ _ = ((8 : ℕ) : ENNReal) * _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem component_count : (innerComponents proto).ncard = 165 :=
  accepts.componentsWith (L := blocks) certificate 0
    (witnesses steps) (witnesses_subset steps) blocks_checked

theorem part_components (i : Fin 8) : (innerComponents (place i '' proto)).ncard = 165 :=
  (innerComponents_ncard (place i).toHomeomorph proto).trans component_count

theorem part_closed_components (i : Fin 8) : (componentsOf (place i '' proto)).ncard = 1 :=
  one_closed_component (part_path i)

end DecagonPath

theorem decagon_connected_triangles : noOverlaps (allCells fun i =>
    ((DecagonPath.motions i).patch 5 DecagonPath.prototype).map (Tri.map DecagonPath.grid.out.read)) :=
  DecagonPath.certificate.all_triangles

open DecagonPath in
/-- The prototype and all eight parts are path connected as closed sets,
including point contacts. The theorem also counts interior components. -/
theorem decagon_connected :
    ∃ (X : Set Plane) (g : Fin 8 → Plane ≃ᵢ Plane),
      Triangulated X 295 ∧ IsPathConnected X ∧
      Tiling (fun i => g i '' X) (regularPolygon 10) ∧
      ∀ i, IsPathConnected (g i '' X) ∧
        (componentsOf (g i '' X)).ncard = 1 ∧
        (innerComponents (g i '' X)).ncard = 165 ∧
        0 < volume (g i '' X) ∧ volume (g i '' X) < ⊤ ∧
        volume (regularPolygon 10) = 8 * volume (g i '' X) :=
  ⟨proto,fun i => (place i).toIsometryEquiv,mesh,path,tiling,
   fun i => ⟨part_path i,part_closed_components i,part_components i,part_area i⟩⟩

end Dissections
