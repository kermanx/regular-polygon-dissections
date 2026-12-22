module

public import Dissections.Formula
public import Dissections.PentagonWalk
public import Dissections.PathCheck

/-! # A path-connected prototype for four congruent parts of the regular pentagon

The four placements are the ones used by dtq1997. Here the prototype
is a different finite union of triangles. Point contacts are essential.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Real Set MeasureTheory

namespace Pentagon

def grid : Grid where
  d := 5
  den := 32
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

def rot : MatrixCode := ⟨⟨-2,2⟩,⟨0,-2⟩,⟨4,4⟩,⟨-2,2⟩⟩

theorem cos_step : cos (2*(π/5)) = (√5 - 1) / 4 := by
  rw [cos_two_mul,cos_pi_div_five]
  linear_combination (1/8) * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)

theorem read_vertex (i : Fin 5) : grid.out.read (vertex i) = vertexOnCircle 5 i := by
  refine orbit (n := 4) grid.out vertex 8 rot ?_ ?_ ?_ i
  · rw [show 2 * π / ((4+1 : ℕ) : ℝ) = 2 * (π / 5) by norm_num; ring]
    constructor <;> norm_num [grid,Grid.out,rot,Quad.val,cos_step,sin_two_mul,cos_pi_div_five]
    · ring
    · linear_combination -((1 + √5) / 2) * Decagon.sine_metric +
        (1/2) * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    · ring
    · ring
  · change grid.out.read (pt 256 0 0 0) = _
    norm_num [Chart.read,grid,Grid.out,pt,Quad.val]
  · change ∀ i : Fin 4, rot.step.run 5 (vertex i.castSucc) = (vertex i.succ).times 8
    decide +kernel

theorem target : (boundary.map grid.out.read).hull = regularPolygon 5 := by
  apply outline_hull _ vertex boundary _ read_vertex
  decide +kernel

theorem certificate : accepts grid boundary motions prototype joins := checked

def proto := Patch.region (prototype.map (Tri.map grid.read))

def place (i : Fin 4) : Plane ≃ᵃⁱ[ℝ] Plane :=
  grid.motion (motions i) (certificate.matrix_ok i)

theorem tiling : Tiling (fun i => place i '' proto) (regularPolygon 5) := by
  rw [← target]
  exact certificate.tiling

theorem path : IsPathConnected proto := by
  rw [proto,region_perm (G := grid.toChart) walk_perm]
  exact vertexChain_path _ walk_connected

theorem part_path (i : Fin 4) : IsPathConnected (place i '' proto) :=
  path.image (place i).continuous

/-- Rotate through 144 degrees, then translate by one quarter of the
vector from the lower right vertex to the rightmost vertex. -/
def second (p : Plane) : Plane :=
  turn (π - π/5) p + xy ((1 - cos (2*(π/5))) / 4) (sin (2*(π/5)) / 4)

def formula (i : Fin 4) (p : Plane) : Plane :=
  let q := if i.val % 2 = 1 then second p else p
  if 2 ≤ i.val then reflectX q else q

set_option maxHeartbeats 1600000 in
theorem placement (i : Fin 4) (p : Plane) : place i p = formula i p := by
  change grid.linear (motions i) p + grid.out.read (motions i).offset = _
  have hs : 0 < sin (π/5) := grid.hs
  have hb : -5 + √5 = -(8 * sin (π/5)^2) := by linarith [Decagon.sine_metric]
  fin_cases i <;> apply xy_ext <;>
    norm_num [formula, second, reflectX, turn, grid, motions, Grid.linear,
      Grid.out, Chart.read, pt, Quad.val, cos_step, hb, cos_pi_sub, sin_pi_sub,
      sin_two_mul, cos_pi_div_five]
  all_goals field_simp
  all_goals ring_nf

theorem part_mesh (i : Fin 4) : Triangulated (place i '' proto) 175 :=
  certificate.triangulated i

theorem mesh : Triangulated proto 175 := by
  have h : ⇑(place 0) = id := funext fun p => (placement 0 p).trans rfl
  simpa only [h,image_id] using part_mesh 0

theorem part_area (i : Fin 4) :
    0 < volume (place i '' proto) ∧ volume (place i '' proto) < ⊤ ∧
      volume (regularPolygon 5) = 4 * volume (place i '' proto) := by
  rw [← target]
  have h := certificate.area i
  change _ ∧ _ ∧ _ = ((4 : ℕ) : ENNReal) * _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Pentagon
end Dissections
