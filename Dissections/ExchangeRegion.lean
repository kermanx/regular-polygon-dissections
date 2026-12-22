module

public import Dissections.Clipping
public import Dissections.Gap
public import Dissections.Prescribe

/-!
# Exchange of an arbitrary symmetric region

In the original construction the partner permutation maps vertices
to vertices. On the entire plane the only possible discrepancy is
reflection about the symmetry axis of the equilateral triangle.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Dodecagon.Family

theorem three_distances {a b c x y : Plane} (h : side a b c ≠ 0)
    (ha : dist x a = dist y a) (hb : dist x b = dist y b) (hc : dist x c = dist y c) :
    x = y := by
  have form (p : Plane) (hp : dist x p = dist y p) :
      (x 0 - y 0) * (p 0 - a 0) + (x 1 - y 1) * (p 1 - a 1) = 0 := by
    have e := congrArg (· ^ 2) ha
    have g := congrArg (· ^ 2) hp
    simp only [euclidean_sq] at e g
    linear_combination (e - g) / 2
  apply xy_ext
  · apply mul_right_cancel₀ h
    unfold side
    linear_combination (c 1 - a 1) * form b hb - (b 1 - a 1) * form c hc
  · apply mul_right_cancel₀ h
    unfold side
    linear_combination (b 0 - a 0) * form c hc - (c 0 - a 0) * form b hb

theorem same_motion {a b c : Plane} (h : side a b c ≠ 0)
    (f g : Plane ≃ᵢ Plane) (ha : f a = g a) (hb : f b = g b) (hc : f c = g c)
    (x : Plane) : f x = g x := by
  have hq (p : Plane) (he : f p = g p) : dist (g.symm (f x)) p = dist x p := by
    rw [← g.isometry.dist_eq,g.apply_symm_apply,← he,f.isometry.dist_eq]
  have he := three_distances h (hq a ha) (hq b hb) (hq c hc)
  exact (g.apply_symm_apply (f x)).symm.trans (congrArg g he)

theorem Polygonal.map {S : Set Plane} (h : Polygonal S) (f : Plane ≃ᵃⁱ[ℝ] Plane) :
    Polygonal (f '' S) := by
  apply h.fold (P := fun S => Polygonal (f '' S))
  · rw [image_empty]; exact .empty
  · intro T ht
    rw [Tri.image_region]
    have hn : side (f T.a) (f T.b) (f T.c) ≠ 0 := by
      intro he
      have h₁ := determinant_sq (f T.a) (f T.b) (f T.c)
      rw [he,f.isometry.dist_eq,f.isometry.dist_eq,f.isometry.dist_eq,
        ← determinant_sq] at h₁
      change 0 < side T.a T.b T.c at ht
      nlinarith [sq_pos_of_pos ht]
    rcases hn.lt_or_gt with hh|hh
    · rw [← Tri.swap_region]
      apply Polygonal.tri
      change 0 < side (f T.a) (f T.c) (f T.b)
      rw [side_cycle,side_flip,← side_cycle]
      exact neg_pos.mpr hh
    · exact Polygonal.tri (T := T.map f) hh
  · intro A B _ _ hd hA hB
    rw [image_union]
    exact hA.union hB (hd.image f.toHomeomorph)

namespace Dodecagon.Family

/-- Pull the discrepancy of the odd placements back to the original tile. -/
def flipBD : Plane ≃ᵃⁱ[ℝ] Plane :=
  (mirror.trans (place 1)).trans (place (partner 1)).symm

theorem partner_vertices (i : Fin 16) :
    place i (mirror triangle.a) = place (partner i) triangle.a ∧
    place i (mirror triangle.b) =
      place (partner i) (if i.val % 2 = 0 then triangle.b else triangle.c) ∧
    place i (mirror triangle.c) =
      place (partner i) (if i.val % 2 = 0 then triangle.c else triangle.b) := by
  obtain ⟨h₁,h₂,h₃⟩ := vertices i
  rw [mirror_vertices.1,mirror_vertices.2.1,mirror_vertices.2.2,edge_action h₁,
    edge_action h₂,edge_action h₃]
  by_cases h : i.val % 2 = 0 <;> simp only [h,↓reduceIte] <;> exact ⟨rfl,rfl,rfl⟩

/-- Work with abstract isometries while composing maps. This keeps the
kernel from reducing the coordinate definitions of the 16 placements. -/
theorem trans_value (f g : Plane ≃ᵃⁱ[ℝ] Plane) (x : Plane) : (f.trans g) x = g (f x) := rfl

theorem swap_from (f g h : Plane ≃ᵃⁱ[ℝ] Plane) (a b c : Plane)
    (ha : g (f a) = h a) (hb : g (f b) = h c) (hc : g (f c) = h b) :
    let k := (f.trans g).trans h.symm
    k a = a ∧ k b = c ∧ k c = b := by
  simp only [trans_value,ha,hb,hc,AffineIsometryEquiv.symm_apply_apply,and_self]

theorem swap_twice (a b c : Plane) (h : side a b c ≠ 0) (k : Plane ≃ᵃⁱ[ℝ] Plane)
    (ha : k a = a) (hb : k b = c) (hc : k c = b) (p : Plane) : k (k p) = p :=
  same_motion h (k.trans k).toIsometryEquiv (IsometryEquiv.refl Plane)
    (show k (k a) = a by rw [ha,ha])
    (show k (k b) = b by rw [hb,hc])
    (show k (k c) = c by rw [hc,hb]) p

theorem action_even (a b c : Plane) (h : side a b c ≠ 0) (f g h' : Plane ≃ᵃⁱ[ℝ] Plane)
    (ha : g (f a) = h' a) (hb : g (f b) = h' b) (hc : g (f c) = h' c) (V : Set Plane) :
    g '' (f '' V) = h' '' V := by
  have he : ∀ p, g (f p) = h' p :=
    same_motion h (f.trans g).toIsometryEquiv h'.toIsometryEquiv ha hb hc
  rw [image_image]
  simp only [he]

theorem action_odd (a b c : Plane) (h : side a b c ≠ 0) (f g h' k : Plane ≃ᵃⁱ[ℝ] Plane)
    (ha : g (f a) = h' a) (hb : g (f b) = h' c) (hc : g (f c) = h' b)
    (ka : k a = a) (kb : k b = c) (kc : k c = b) (V : Set Plane) (hv : k '' V = V) :
    g '' (f '' V) = h' '' V := by
  have he : ∀ p, g (f p) = h' (k p) :=
    same_motion h (f.trans g).toIsometryEquiv (k.trans h').toIsometryEquiv
      (ha.trans (congrArg _ ka.symm)) (hb.trans (congrArg _ kb.symm)) (hc.trans (congrArg _ kc.symm))
  rw [image_image]
  simp only [he]
  rw [← image_image,hv]

theorem flip_vertices :
    flipBD triangle.a = triangle.a ∧ flipBD triangle.b = triangle.c ∧
    flipBD triangle.c = triangle.b := by
  obtain ⟨ha,hb,hc⟩ := partner_vertices 1
  have h : (1 : Fin 16).val % 2 ≠ 0 := by decide
  simp only [h,↓reduceIte] at hb hc
  exact swap_from mirror (place 1) (place (partner 1)) _ _ _ ha hb hc

theorem flip_twice (p : Plane) : flipBD (flipBD p) = p := by
  have hg : 0 < side triangle.a triangle.b triangle.c := triangle_good
  exact swap_twice _ _ _ hg.ne' flipBD flip_vertices.1 flip_vertices.2.1 flip_vertices.2.2 p

theorem flip_chip (t : ℝ) : flipBD '' chip t = chip t := by
  rw [chip,Tri.image_region,← Tri.swap_region]
  simp only [Tri.swap,Tri.map,Tri.cap,along_map,flip_vertices.1,flip_vertices.2.1,
    flip_vertices.2.2]

theorem invariant_exchange {V : Set Plane} (hv : flipBD '' V = V) : Exchangeable V := by
  intro i
  obtain ⟨ha,hb,hc⟩ := partner_vertices i
  have hg : 0 < side triangle.a triangle.b triangle.c := triangle_good
  by_cases h : i.val % 2 = 0
  · simp only [h,↓reduceIte] at hb hc
    exact action_even _ _ _ hg.ne' mirror (place i) (place (partner i)) ha hb hc V
  · simp only [h,↓reduceIte] at hb hc
    exact action_odd _ _ _ hg.ne' mirror (place i) (place (partner i)) flipBD ha hb hc
      flip_vertices.1 flip_vertices.2.1 flip_vertices.2.2 V hv

end Dodecagon.Family
end Dissections
