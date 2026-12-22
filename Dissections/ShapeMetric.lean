module

public import Dissections.StripMotion
public import Dissections.Distances

/-!
# Universality modulo all Euclidean motions

The coordinate frame can be discarded. Even if one of the prototypes
can be moved arbitrarily before comparison, the least Hausdorff
distance is the requested one. The identity always attains this minimum.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric Dodecagon.Family Dodecagon.Family.Strip

/-- A closed cube, with its sup norm, in the space of congruence classes
of polygonal solutions. The least distance is attained in the common frame. -/
theorem dodecagon_shape_cubes (n : ℕ) :
    ∃ (ε : ℝ) (X : (Fin n → ℝ) → Set Plane), 0 < ε ∧
      ε = 1 / (32768 * ((n:ℝ)+1)^2) ∧
      (∀ u, InBox ε u →
        Polygonal (X u) ∧ Tiling (fun i => Dodecagon.place i '' X u) (regularPolygon 12)) ∧
      (∀ u v, InBox ε u → InBox ε v →
        hausdorffDist (X u) (X v) = dist u v ∧
        IsLeast (range fun f : Plane ≃ᵢ Plane => hausdorffDist (f '' X u) (X v)) (dist u v) ∧
        ∀ f : Plane ≃ᵢ Plane, f '' X u = X v → u = v ∧ ∀ p, f p = p) := by
  refine ⟨step n,fun u => imprint (drawing u),step_pos n,?_,?_,?_⟩
  · exact step_eq n
  · intro u hu
    exact ⟨imprint_poly (poly hu) (fits hu),imprint_tiling (poly hu) (fits hu)⟩
  · intro u v hu hv
    refine ⟨Strip.metric hu hv,⟨⟨IsometryEquiv.refl _,?_⟩,?_⟩,?_⟩
    · change hausdorffDist (id '' imprint (drawing u)) (imprint (drawing v)) = dist u v
      rw [image_id]
      exact Strip.metric hu hv
    · rintro _ ⟨f,rfl⟩
      exact Strip.lower hu hv f
    · intro f he
      refine ⟨?_,(imprint_rigidity (poly hu) (poly hv) (fits hu) (fits hv) f he).2⟩
      have h := Strip.lower hu hv f
      rw [he,hausdorffDist_self_zero] at h
      exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

/-- Every finite metric is, after one explicit positive rescaling, exactly
the best-alignment Hausdorff metric of solutions with the same placements. -/
theorem dodecagon_shape_metric (A : Type*) [MetricSpace A] [Fintype A] :
    ∃ (c : ℝ) (X : A → Set Plane), 0 < c ∧
      c = 1 / (32768 * ((Fintype.card A:ℝ)+1)^2) /
        max (diam (univ : Set A)) 1 ∧
      (∀ a, Polygonal (X a) ∧
        Tiling (fun i => Dodecagon.place i '' X a) (regularPolygon 12)) ∧
      (∀ a b, hausdorffDist (X a) (X b) = c * dist a b ∧
        IsLeast (range fun f : Plane ≃ᵢ Plane => hausdorffDist (f '' X a) (X b)) (c * dist a b) ∧
        ∀ f : Plane ≃ᵢ Plane, f '' X a = X b → a = b ∧ ∀ p, f p = p) := by
  obtain ⟨ε,Y,hε,hε',valid,isom⟩ := dodecagon_shape_cubes (Fintype.card A)
  obtain ⟨c,u,hc,scale,box,metric⟩ := distance_coordinates A hε
  refine ⟨c,fun a => Y (u a),hc,by rw [scale,hε'],fun a => valid _ (box a),?_⟩
  intro a b
  obtain ⟨hd,hl,hi⟩ := isom _ _ (box a) (box b)
  rw [metric a b] at hd hl
  refine ⟨hd,hl,fun f he => ⟨?_,(hi f he).2⟩⟩
  have h := metric a b
  rw [(hi f he).1,dist_self] at h
  exact dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hc.ne')

end Dissections
