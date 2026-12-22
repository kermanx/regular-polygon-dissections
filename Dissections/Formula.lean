module

public import Dissections.Decagon
public import Dissections.Dodecagon

/-!
# Short formulas for all copies

For zero-based index 2r+j, apply the second seed if j=1, then an
origin-centred rotation indexed by r. The second half of the placement
list reflects the first half in a single line.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Real

def turn (θ : ℝ) (p : Plane) : Plane :=
  xy (cos θ * p 0 - sin θ * p 1) (sin θ * p 0 + cos θ * p 1)

def reflectX (p : Plane) : Plane := xy (p 0) (-p 1)

namespace Decagon

/-- Rotate 36 degrees, then translate half a unit at angle 72 degrees. -/
def second (p : Plane) : Plane :=
  turn (π/5) p + xy (cos (2*(π/5))/2) (sin (2*(π/5))/2)

def formula (i : Fin 8) (p : Plane) : Plane :=
  let q := if i.val % 2 = 1 then second p else p
  let r := if i.val / 2 % 2 = 1 then -q else q
  if 4 ≤ i.val then reflectX r else r

set_option maxHeartbeats 1600000 in
theorem placement (i : Fin 8) (p : Plane) : place i p = formula i p := by
  change grid.linear (motions i) p + grid.out.read (motions i).offset = _
  have hs : 0 < sin (π/5) := grid.hs
  have hb : -5 + √5 = -(8 * sin (π/5)^2) := by linarith [sine_metric]
  have hc : 5 + -√5 = 8 * sin (π/5)^2 := by linarith [sine_metric]
  have hx : cos (2*(π/5)) = (√5 - 1) / 4 := by
    rw [cos_two_mul,cos_pi_div_five]
    linear_combination (1/8) * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  fin_cases i <;> apply xy_ext <;>
    norm_num [formula, second, reflectX, turn, grid, motions, Grid.linear,
      Grid.out, Chart.read, pt, Quad.val, hx, hb, hc, sin_two_mul, cos_pi_div_five]
  all_goals field_simp
  all_goals ring_nf

end Decagon

namespace Dodecagon

/-- Rotate 30 degrees, then move half a unit right and half a unit down. -/
def second (p : Plane) : Plane := turn (π/6) p + xy (1/2) (-1/2)

def formula (i : Fin 16) (p : Plane) : Plane :=
  let q := if i.val % 2 = 1 then second p else p
  let r := if i.val / 2 % 2 = 1 then xy (-q 1) (q 0) else q
  let t := if i.val / 4 % 2 = 1 then -r else r
  if 8 ≤ i.val then turn (π/6) (reflectX t) else t

set_option maxHeartbeats 2200000 in
theorem placement (i : Fin 16) (p : Plane) : place i p = formula i p := by
  change grid.linear (motions i) p + grid.out.read (motions i).offset = _
  fin_cases i <;> apply xy_ext <;>
    norm_num [formula, second, reflectX, turn, grid, motions, Grid.linear,
      Grid.out, Chart.read, pt, Quad.val, cos_pi_div_six, sin_pi_div_six] <;>
    ring_nf
  all_goals
    rw [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    ring

end Dodecagon
end Dissections
