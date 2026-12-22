module

public import Dissections.Seams

/-!
# Integer arithmetic for two quadratic coordinate systems

A code `⟨a,b⟩` denotes `a + b √d`. We only need soundness of positive and
zero tests, so no irrationality assumption is necessary. The y-coordinate
may have an additional positive real scale, e.g. sin(π/5).
-/

@[expose] public section
namespace Dissections

structure Quad where
  a : Int
  b : Int
  deriving Repr, Inhabited, DecidableEq

namespace Quad
def zero : Quad := ⟨0,0⟩
def ofInt (x : Int) : Quad := ⟨x,0⟩
def add (x y : Quad) : Quad := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Quad) : Quad := ⟨x.a - y.a, x.b - y.b⟩
def mul (d : Nat) (x y : Quad) : Quad :=
  ⟨x.a*y.a + (d : Int)*x.b*y.b, x.a*y.b + x.b*y.a⟩
def eqb (x y : Quad) : Bool := x.a == y.a && x.b == y.b
def pos (d : Nat) (x : Quad) : Bool :=
  if 0 ≤ x.b then
    if 0 ≤ x.a then decide (0 < x.a + x.b)
    else decide (x.a*x.a < (d : Int)*x.b*x.b)
  else decide (0 < x.a) && decide ((d : Int)*x.b*x.b < x.a*x.a)
def nn (d : Nat) (x : Quad) : Bool := x.eqb zero || pos d x

noncomputable def val (d : Nat) (x : Quad) : ℝ := (x.a : ℝ) + x.b * Real.sqrt d

@[simp] theorem eqb_iff (x y : Quad) : eqb x y = true ↔ x = y := by
  cases x; cases y; simp [eqb]

@[simp] theorem val_zero (d : Nat) : val d zero = 0 := by simp [val,zero]
@[simp] theorem val_ofInt (d : Nat) (x : Int) : val d (ofInt x) = x := by simp [val,ofInt]
@[simp] theorem val_add (d : Nat) (x y : Quad) :
    val d (add x y) = val d x + val d y := by simp [val,add]; ring
@[simp] theorem val_sub (d : Nat) (x y : Quad) :
    val d (sub x y) = val d x - val d y := by simp [val,sub]; ring
@[simp] theorem val_mul (d : Nat) (x y : Quad) :
    val d (mul d x y) = val d x * val d y := by
  simp [val,mul]
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)

theorem pos_val {d : Nat} (hd : 0 < d) {x : Quad} (hx : pos d x = true) :
    0 < val d x := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hs2 : ((x.b : ℝ) * Real.sqrt d)^2 = d * (x.b : ℝ) * x.b := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  unfold pos at hx
  unfold val
  split at hx
  next hb =>
    have hb' : (0 : ℝ) ≤ x.b := by exact_mod_cast hb
    split at hx
    next ha =>
      have h : 0 < x.a + x.b := of_decide_eq_true hx
      have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
      rcases lt_or_eq_of_le ha' with h₁ | h₁
      · exact add_pos_of_pos_of_nonneg h₁ (mul_nonneg hb' hs.le)
      · have hbpos : (0 : ℝ) < x.b := by
          have h' : (0 : ℝ) < x.a + x.b := by exact_mod_cast h
          linarith
        exact add_pos_of_nonneg_of_pos ha' (mul_pos hbpos hs)
    next =>
      have he : (x.a : ℝ) * x.a < d * (x.b : ℝ) * x.b := by
        exact_mod_cast of_decide_eq_true hx
      rw [← hs2] at he
      have h₁ := mul_nonneg hb' hs.le
      nlinarith [sq_nonneg (x.a : ℝ)]
  next hb =>
    obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp hx
    have ha' : (0 : ℝ) < x.a := by exact_mod_cast of_decide_eq_true ha
    have he' : d * (x.b : ℝ) * x.b < (x.a : ℝ) * x.a := by
      exact_mod_cast of_decide_eq_true he
    rw [← hs2] at he'
    nlinarith [sq_nonneg ((x.b : ℝ) * Real.sqrt d)]

theorem nn_val {d : Nat} (hd : 0 < d) {x : Quad} (hx : nn d x = true) :
    0 ≤ val d x := by
  rcases Bool.or_eq_true_iff.mp hx with he|hp
  · rw [(eqb_iff _ _).mp he,val_zero]
  · exact (pos_val hd hp).le

end Quad

structure Pt where
  x : Quad
  y : Quad
  deriving Repr, Inhabited, DecidableEq

def pt (a b c d : Int) : Pt := ⟨⟨a,b⟩,⟨c,d⟩⟩

namespace Pt
def origin := pt 0 0 0 0
def sub (p q : Pt) : Pt := ⟨p.x.sub q.x,p.y.sub q.y⟩
def det (d : Nat) (p q : Pt) := (Quad.mul d p.x q.y).sub (Quad.mul d p.y q.x)
def area (d : Nat) (a b p : Pt) := det d (b.sub a) (p.sub a)
def heightLE (d : Nat) (a b : Pt) := Quad.nn d (b.y.sub a.y)
def eqb (p q : Pt) : Bool := p.x.eqb q.x && p.y.eqb q.y
@[simp] theorem eqb_iff (p q : Pt) : eqb p q = true ↔ p = q := by
  cases p; cases q; simp [eqb]
end Pt

/-- Integer scale and positive ordinate multiplier. -/
structure Chart where
  d : Nat
  den : Nat
  s : ℝ
  hd : 0 < d
  hden : 0 < den
  hs : 0 < s

namespace Chart
variable (C : Chart)

noncomputable def read (p : Pt) : Plane :=
  xy (p.x.val C.d / C.den) (C.s * p.y.val C.d / C.den)

@[simp] theorem read_zero : C.read Pt.origin = 0 := by
  apply xy_ext <;> simp [read,Pt.origin,pt,Quad.val]

theorem side_read (a b p : Pt) :
    side (C.read a) (C.read b) (C.read p) =
    (C.s / (C.den : ℝ)^2) * (Pt.area C.d a b p).val C.d := by
  simp [side,read,Pt.area,Pt.det,Pt.sub]
  ring

theorem area_pos {a b p : Pt} (h : Quad.pos C.d (Pt.area C.d a b p) = true) :
    0 < side (C.read a) (C.read b) (C.read p) := by
  rw [C.side_read]
  exact mul_pos (div_pos C.hs (pow_pos (by exact_mod_cast C.hden) _)) (Quad.pos_val C.hd h)

theorem area_nn {a b p : Pt} (h : Quad.nn C.d (Pt.area C.d a b p) = true) :
    0 ≤ side (C.read a) (C.read b) (C.read p) := by
  rw [C.side_read]
  exact mul_nonneg (div_nonneg C.hs.le (sq_nonneg _)) (Quad.nn_val C.hd h)

theorem height_le {a b : Pt} (h : Pt.heightLE C.d a b = true) :
    C.read a 1 ≤ C.read b 1 := by
  have h' := Quad.nn_val C.hd h
  rw [Quad.val_sub,sub_nonneg] at h'
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' C.hs.le) (Nat.cast_nonneg _)

theorem height_pos {a : Pt} (h : Quad.pos C.d a.y = true) :
    0 < C.read a 1 :=
  div_pos (mul_pos C.hs (Quad.pos_val C.hd h)) (by exact_mod_cast C.hden)

end Chart
end Dissections
