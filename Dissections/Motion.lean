module

public import Dissections.Numbers

/-!
# Motions on encoded points

A matrix acts on the unscaled coordinates. The metric in these coordinates
is proportional to `diag(g, h)`, where `h/g = s²`. Multiplying the output
grid denominator by `m` absorbs the denominator of the matrix.
-/

@[expose] public section
namespace Dissections

structure MatrixCode where
  a : Quad
  b : Quad
  c : Quad
  d : Quad
  deriving Repr, Inhabited

structure Move where
  mat : MatrixCode
  offset : Pt
  flip : Bool
  deriving Repr, Inhabited

def Move.run (D : Nat) (M : Move) (p : Pt) : Pt :=
  let mul := Quad.mul D
  ⟨((mul M.mat.a p.x).add (mul M.mat.b p.y)).add M.offset.x,
   ((mul M.mat.c p.x).add (mul M.mat.d p.y)).add M.offset.y⟩

def Move.tri (D : Nat) (M : Move) (t : Tri Pt) : Tri Pt :=
  let u := t.map (M.run D)
  if M.flip then u.swap else u

def Move.patch (D : Nat) (M : Move) (A : Patch Pt) : Patch Pt := A.map (M.tri D)

def MatrixCode.check (D m g : Nat) (h : Quad) (A : MatrixCode) : Bool :=
  let mul := Quad.mul D
  let innerQ (x y z w : Quad) :=
    (mul (Quad.ofInt g) (mul x z)).add (mul h (mul y w))
  (innerQ A.a A.c A.a A.c).eqb (Quad.ofInt (g*m*m : Nat)) &&
  (innerQ A.b A.d A.b A.d).eqb (mul h (Quad.ofInt (m*m : Nat))) &&
  (innerQ A.a A.c A.b A.d).eqb Quad.zero

structure Grid extends Chart where
  m : Nat
  g : Nat
  h : Quad
  hm : 0 < m
  hg : 0 < g
  metric : (g : ℝ) * s^2 = h.val d

namespace Grid
variable (G : Grid)

def out : Chart :=
  { G.toChart with den := G.den * G.m, hden := Nat.mul_pos G.hden G.hm }

theorem out_d : G.out.d = G.d := rfl

def ok (M : Move) := M.mat.check G.d G.m G.g G.h

noncomputable def linear (M : Move) : Plane →ₗ[ℝ] Plane where
  toFun p := xy
    ((M.mat.a.val G.d * p 0 + M.mat.b.val G.d * (p 1 / G.s)) / G.m)
    (G.s * (M.mat.c.val G.d * p 0 + M.mat.d.val G.d * (p 1 / G.s)) / G.m)
  map_add' p q := by apply xy_ext <;> simp <;> ring
  map_smul' r p := by apply xy_ext <;> simp <;> ring

theorem norm_linear (M : Move) (hm : G.ok M = true) (p : Plane) :
    ‖G.linear M p‖ = ‖p‖ := by
  let a := M.mat.a.val G.d
  let b := M.mat.b.val G.d
  let c := M.mat.c.val G.d
  let d := M.mat.d.val G.d
  have hg : 0 < (G.g : ℝ) := by exact_mod_cast G.hg
  have hk : 0 < (G.m : ℝ) := by exact_mod_cast G.hm
  have hs := G.hs
  simp only [ok,MatrixCode.check,Bool.and_eq_true,Quad.eqb_iff] at hm
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hm
  replace h₁ := congrArg (Quad.val G.d) h₁
  replace h₂ := congrArg (Quad.val G.d) h₂
  replace h₃ := congrArg (Quad.val G.d) h₃
  simp [← G.metric] at h₁ h₂ h₃
  have ha : a*a + G.s^2 * (c*c) = G.m * (G.m : ℝ) := by
    apply mul_left_cancel₀ hg.ne'
    unfold a c
    linear_combination h₁
  have hb : b*b + G.s^2 * (d*d) = G.s^2 * (G.m * (G.m : ℝ)) := by
    apply mul_left_cancel₀ hg.ne'
    unfold b d
    linear_combination h₂
  have hc : a*b + G.s^2 * (c*d) = 0 := by
    apply mul_left_cancel₀ hg.ne'
    unfold a b c d
    linear_combination h₃
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two,Fin.sum_univ_two]
  change ((a*p 0 + b*(p 1/G.s))/G.m)^2 +
    (G.s * (c*p 0 + d*(p 1/G.s))/G.m)^2 = (p 0)^2 + (p 1)^2
  field_simp
  linear_combination (p 0)^2 * G.s^2 * ha + (p 1)^2 * hb + 2 * G.s * p 0 * p 1 * hc

noncomputable def motion (M : Move) (hm : G.ok M = true) : Plane ≃ᵃⁱ[ℝ] Plane :=
  let f : Plane →ₗᵢ[ℝ] Plane := ⟨G.linear M,G.norm_linear M hm⟩
  (f.toLinearIsometryEquiv rfl).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (G.out.read M.offset))

theorem motion_read (M : Move) (hm : G.ok M = true) (p : Pt) :
    G.motion M hm (G.read p) = G.out.read (M.run G.d p) := by
  change G.linear M (G.read p) + G.out.read M.offset = _
  have hs := G.hs
  have hn : 0 < (G.den : ℝ) := by exact_mod_cast G.hden
  have hk : 0 < (G.m : ℝ) := by exact_mod_cast G.hm
  apply xy_ext <;> simp [linear,Chart.read,out,Move.run] <;> field_simp

theorem motion_region (M : Move) (hm : G.ok M = true) (t : Tri Pt) :
    (G.motion M hm) '' (t.map G.read).region =
      ((M.tri G.d t).map G.out.read).region := by
  have h : (G.motion M hm) '' (t.map G.read).region =
      ((t.map (M.run G.d)).map G.out.read).region := by
    let f := (G.motion M hm).toAffineEquiv.toAffineMap
    change ⇑f '' convexHull ℝ {G.read t.a, G.read t.b, G.read t.c} = _
    rw [AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,Set.image_singleton]
    change convexHull ℝ {G.motion M hm (G.read t.a),G.motion M hm (G.read t.b),
      G.motion M hm (G.read t.c)} = _
    rw [G.motion_read,G.motion_read,G.motion_read]
    rfl
  unfold Move.tri
  split
  · rw [h]
    exact (Tri.swap_region _).symm
  · exact h

theorem motion_patch (M : Move) (hm : G.ok M = true) (A : Patch Pt) :
    (G.motion M hm) '' Patch.region (A.map (Tri.map G.read)) =
      Patch.region ((M.patch G.d A).map (Tri.map G.out.read)) := by
  ext q
  constructor
  · rintro ⟨p,⟨t,ht,hp⟩,rfl⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hu), ?_⟩
    rw [← G.motion_region M hm]
    exact ⟨p,hp,rfl⟩
  · rintro ⟨t,ht,hq⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    rw [← G.motion_region M hm] at hq
    obtain ⟨p,hp,rfl⟩ := hq
    exact ⟨p,⟨_,List.mem_map_of_mem hv,hp⟩,rfl⟩

end Grid
end Dissections
