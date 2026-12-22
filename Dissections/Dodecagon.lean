module

public import Dissections.Regular
public import Dissections.DodecagonData

/-! # Sixteen congruent parts of the unit regular dodecagon -/

@[expose] public section

noncomputable section
namespace Dissections.Dodecagon
open Real

def grid : Grid where
  d := 3
  den := 24
  s := 1
  hd := by decide
  hden := by decide
  hs := by norm_num
  m := 2
  g := 1
  h := ⟨1,0⟩
  hm := by decide
  hg := by decide
  metric := by norm_num [Quad.val]

def rot : MatrixCode := ⟨⟨0,1⟩,⟨-1,0⟩,⟨1,0⟩,⟨0,1⟩⟩

theorem read_vertex (i : Fin 12) : grid.out.read (vertex i) = vertexOnCircle 12 i := by
  refine orbit (n := 11) grid.out vertex 2 rot ?_ ?_ ?_ i
  · rw [show 2 * π / ((11+1 : ℕ) : ℝ) = π / 6 by norm_num; ring]
    constructor <;> norm_num [grid,Grid.out,rot,Quad.val,cos_pi_div_six,sin_pi_div_six] <;> ring
  · change grid.out.read (pt 48 0 0 0) = _
    norm_num [Chart.read,grid,Grid.out,pt,Quad.val]
  · change ∀ i : Fin 11, rot.step.run 3 (vertex i.castSucc) = (vertex i.succ).times 2
    decide +kernel

theorem target : (boundary.map grid.out.read).hull = regularPolygon 12 := by
  apply outline_hull _ vertex boundary _ read_vertex
  decide +kernel

theorem certificate : accepts grid boundary motions prototype joins := checked

def proto := Patch.region (prototype.map (Tri.map grid.read))

def place (i : Fin 16) : Plane ≃ᵃⁱ[ℝ] Plane :=
  grid.motion (motions i) (certificate.matrix_ok i)

theorem tiling : Tiling (fun i => place i '' proto) (regularPolygon 12) := by
  rw [← target]
  exact certificate.tiling

theorem component_count : (innerComponents proto).ncard = 10 :=
  accepts.components (L := blocks) certificate 0 blocks_checked

theorem part_components (i : Fin 16) : (innerComponents (place i '' proto)).ncard = 10 :=
  (innerComponents_ncard (place i).toHomeomorph proto).trans component_count

end Dissections.Dodecagon
