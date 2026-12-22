module

public import Dissections.Refinement
public import Dissections.Formula

/-!
# A local exchange on all sixteen copies

The new prototype replaces a subtriangle by its reflection. The sixteen
reflected triangles are the original sixteen in a new order. The following
permutation works for every real scale because the three endpoints agree
and all placements are affine.
-/

@[expose] public section
namespace Dissections.Dodecagon.Family
open Set

/-- Zero-based indices. This is a product of eight transpositions. -/
def partner : Fin 16 → Fin 16 := ![12,5,10,7,8,1,14,3,4,13,2,15,0,9,6,11]

theorem partner_involutive : Function.Involutive partner := by
  change ∀ i, partner (partner i) = i
  decide +kernel

def C' := pt 18 (-6) 30 (-6)
def B' := pt 6 2 18 2
def D' := pt 24 (-8) 12 4

theorem vertices : ∀ i : Fin 16,
    (motions i).run 3 C' = (motions (partner i)).run 3 C ∧
    (motions i).run 3 B' = (motions (partner i)).run 3 (if i.val % 2 = 0 then B else D) ∧
    (motions i).run 3 D' = (motions (partner i)).run 3 (if i.val % 2 = 0 then D else B) := by
  decide +kernel

noncomputable section
/-- Reflection in the line making an angle of 105 degrees with the x-axis. -/
def mirror : Plane ≃ᵃⁱ[ℝ] Plane := place 12

theorem mirror_vertices :
    mirror triangle.a = grid.read C' ∧
    mirror triangle.b = grid.read B' ∧
    mirror triangle.c = grid.read D' := by
  change place 12 (grid.read C) = _ ∧ place 12 (grid.read B) = _ ∧ place 12 (grid.read D) = _
  simp only [place, Grid.motion_read]
  change grid.out.read (C'.times 2) = _ ∧ grid.out.read (B'.times 2) = _ ∧
    grid.out.read (D'.times 2) = _
  refine ⟨?_,?_,?_⟩ <;> apply xy_ext <;>
    norm_num [grid,Grid.out,Chart.read,C',B',D',pt,Pt.times,Quad.val] <;> ring

theorem mirror_good {T : Tri Plane} (h : T.good) : (T.map mirror).swap.good := by
  have he : side (mirror T.a) (mirror T.c) (mirror T.b) = side T.a T.b T.c := by
    simp only [side,mirror,placement]
    norm_num [formula, turn, reflectX, Real.cos_pi_div_six,Real.sin_pi_div_six]
    ring_nf
    rw [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    ring
  change 0 < side (mirror T.a) (mirror T.c) (mirror T.b)
  rw [he]
  exact h

theorem edge_action {p q : Pt} {i j : Fin 16}
    (h : (motions i).run 3 p = (motions j).run 3 q) :
    place i (grid.read p) = place j (grid.read q) := by
  simp only [place,Grid.motion_read]
  exact congrArg grid.out.read h

def chip (t : ℝ) : Set Plane := (triangle.cap t).region

theorem exchange (i : Fin 16) (t : ℝ) :
    place i '' (mirror '' chip t) = place (partner i) '' chip t := by
  unfold chip
  rw [Tri.image_region,Tri.image_region,Tri.image_region]
  simp only [Tri.map, Tri.cap, along_map, mirror_vertices.1, mirror_vertices.2.1,
    mirror_vertices.2.2]
  obtain ⟨h₁,h₂,h₃⟩ := vertices i
  rw [edge_action h₁,edge_action h₂,edge_action h₃]
  by_cases h : i.val % 2 = 0
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]
    have he := Tri.swap_region ((triangle.cap t).map (place (partner i)))
    simp only [Tri.swap,Tri.cap,Tri.map,along_map] at he
    exact he

def remainder (t : ℝ) : Set Plane := triangle.band t ∪ Patch.region rest
def shape (t : ℝ) : Set Plane := remainder t ∪ mirror '' chip t

theorem remainder_closed (t : ℝ) : IsClosed (remainder t) :=
  (((triangle.band₁ t).compact.isClosed).union (triangle.band₂ t).compact.isClosed).union
    (Patch.closed rest)

theorem split_proto {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    proto = remainder t ∪ chip t ∧ Apart (remainder t) (chip t) := by
  obtain ⟨_,_,_,he,hs⟩ := Tri.cut triangle_good ht hu
  have hj : Apart (chip t) (Patch.region rest) :=
    Apart.smaller separate (he.symm ▸ subset_union_right) (Subset.refl _)
  constructor
  · rw [refinement,he]
    unfold remainder chip
    exact union_right_comm _ _ _
  · exact (Apart.join hs.symm hj
      ((triangle.band₁ t).compact.isClosed.union (triangle.band₂ t).compact.isClosed)).symm

theorem tiling {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    Tiling (fun i => place i '' shape t) (regularPolygon 12) := by
  obtain ⟨he,hs⟩ := split_proto ht hu
  have hi := Tri.hasInterior (Tri.cut triangle_good ht hu).1
  let L := fun i => place i '' remainder t
  let R := fun i => place i '' chip t
  have hc : IsClosed (chip t) := (triangle.cap t).compact.isClosed
  have h : Tiling (fun i => L i ∪ R i) (regularPolygon 12) := by
    have old := Dodecagon.tiling
    simp_rw [he, image_union] at old
    exact old
  have h' := h.reassign (fun i => (place i).toHomeomorph.isClosedMap _ (remainder_closed t))
    (fun i => (place i).toHomeomorph.isClosedMap _ hc)
    (fun i => by
      change (interior ((place i).toHomeomorph '' chip t)).Nonempty
      rw [← Homeomorph.image_interior]
      exact hi.image _)
    (fun i => Apart.image hs (place i).toHomeomorph) partner_involutive.bijective
  simp_rw [shape, image_union, exchange]
  exact h'

end
end Dissections.Dodecagon.Family
