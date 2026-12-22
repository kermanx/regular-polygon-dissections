module

public import Dissections.Motion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The target is the usual regular polygon on the unit circle

The finite vertex table is checked using the angle addition formulas.
Only the trigonometric functions of one step need to be evaluated.
-/

@[expose] public section
namespace Dissections

open Real Set

noncomputable def vertexOnCircle (n : ℕ) (i : Fin n) : Plane :=
  xy (cos (2 * π * (i.val : ℝ) / n)) (sin (2 * π * (i.val : ℝ) / n))

noncomputable def regularPolygon (n : ℕ) : Set Plane :=
  convexHull ℝ (range (vertexOnCircle n))

def Pt.times (m : Nat) (p : Pt) : Pt :=
  ⟨⟨m*p.x.a,m*p.x.b⟩,⟨m*p.y.a,m*p.y.b⟩⟩

def MatrixCode.step (A : MatrixCode) : Move := ⟨A,Pt.origin,false⟩

/-- Check the *Euclidean* action after the positive vertical scale is restored. -/
structure RotationCode (C : Chart) (m : Nat) (A : MatrixCode) (θ : ℝ) : Prop where
  hm : 0 < m
  a : A.a.val C.d = m * cos θ
  b : A.b.val C.d = -(m * C.s * sin θ)
  c : C.s * A.c.val C.d = m * sin θ
  d : A.d.val C.d = m * cos θ

theorem RotationCode.run {C : Chart} {m : Nat} {A : MatrixCode} {θ : ℝ}
    (ha : RotationCode C m A θ) {p q : Pt}
    (he : A.step.run C.d p = q.times m) :
    C.read q = xy (cos θ * C.read p 0 - sin θ * C.read p 1)
      (sin θ * C.read p 0 + cos θ * C.read p 1) := by
  have hx := congrArg (fun u : Pt => u.x.val C.d) he
  have hy := congrArg (fun u : Pt => u.y.val C.d) he
  have hx' (v : Pt) : (v.times m).x.val C.d = m * v.x.val C.d := by
    simp [Pt.times,Quad.val]; ring
  have hy' (v : Pt) : (v.times m).y.val C.d = m * v.y.val C.d := by
    simp [Pt.times,Quad.val]; ring
  have hz : Pt.origin.x = Quad.zero := rfl
  have hz' : Pt.origin.y = Quad.zero := rfl
  simp only [MatrixCode.step,Move.run,Quad.val_add,Quad.val_mul,hz,hz',Quad.val_zero,
    add_zero,hx',hy',ha.a,ha.b,ha.d] at hx hy
  have hm : 0 < (m : ℝ) := by exact_mod_cast ha.hm
  have hn : 0 < (C.den : ℝ) := by exact_mod_cast C.hden
  apply xy_ext
  · simp only [Chart.read,xy_fst,xy_snd]
    field_simp
    apply mul_left_cancel₀ hm.ne'
    linear_combination -hx
  · simp only [Chart.read,xy_fst,xy_snd]
    field_simp
    apply mul_left_cancel₀ hm.ne'
    linear_combination -C.s * hy + p.x.val C.d * ha.c

theorem orbit {n : ℕ} (C : Chart) (v : Fin (n+1) → Pt)
    (m : Nat) (A : MatrixCode)
    (ha : RotationCode C m A (2 * π / ((n+1 : ℕ) : ℝ)))
    (h0 : C.read (v 0) = xy 1 0)
    (hr : ∀ i : Fin n, A.step.run C.d (v i.castSucc) = (v i.succ).times m)
    (i : Fin (n+1)) : C.read (v i) = vertexOnCircle (n+1) i := by
  induction i using Fin.induction with
  | zero => simpa [vertexOnCircle] using h0
  | succ i ih =>
    rw [ha.run (hr i),ih]
    simp only [vertexOnCircle,xy_fst,xy_snd,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,
      Nat.cast_one]
    rw [show 2 * π * ((i.val : ℝ) + 1) / (n+1) =
        2 * π / (n+1) + 2 * π * (i.val : ℝ) / (n+1) by ring,cos_add,sin_add]

theorem outline_hull {n : ℕ} (C : Chart) (v : Fin n → Pt) (B : Outline Pt)
    (hp : B.verts.Perm ((List.finRange n).map v))
    (hv : ∀ i, C.read (v i) = vertexOnCircle n i) :
    (B.map C.read).hull = regularPolygon n := by
  unfold Outline.hull regularPolygon
  congr 1
  ext p
  simp only [mem_ofPred_eq, Outline.map_verts, List.mem_map,hp.mem_iff,mem_range,
    List.mem_finRange,true_and]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(hv i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,hv i⟩

end Dissections
