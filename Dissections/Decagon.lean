module

public import Dissections.Regular
public import Dissections.DecagonData

/-! # Eight congruent parts of the unit regular decagon -/

@[expose] public section

noncomputable section
namespace Dissections.Decagon
open Real

theorem sine_metric : 8 * sin (π / 5)^2 = 5 - √5 := by
  have h := sin_sq_add_cos_sq (π/5)
  rw [cos_pi_div_five] at h
  linear_combination 8*h - (1/2)*Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)

def grid : Grid where
  d := 5
  den := 16
  s := sin (π/5)
  hd := by decide
  hden := by decide
  hs := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  m := 8
  g := 8
  h := ⟨5,-1⟩
  hm := by decide
  hg := by decide
  metric := by norm_num [Quad.val,sine_metric]; ring

def rot : MatrixCode := ⟨⟨2,2⟩,⟨-5,1⟩,⟨8,0⟩,⟨2,2⟩⟩

theorem read_vertex (i : Fin 10) : grid.out.read (vertex i) = vertexOnCircle 10 i := by
  refine orbit (n := 9) grid.out vertex 8 rot ?_ ?_ ?_ i
  · rw [show 2 * π / ((9+1 : ℕ) : ℝ) = π / 5 by norm_num; ring]
    constructor <;> norm_num [grid,Grid.out,rot,Quad.val,cos_pi_div_five]
    · ring
    · linear_combination sine_metric
    · ring
    · ring
  · change grid.out.read (pt 128 0 0 0) = _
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

theorem component_count : (innerComponents proto).ncard = 24 :=
  accepts.components (L := blocks) certificate 0 blocks_checked

theorem part_components (i : Fin 8) : (innerComponents (place i '' proto)).ncard = 24 :=
  (innerComponents_ncard (place i).toHomeomorph proto).trans component_count

end Dissections.Decagon
