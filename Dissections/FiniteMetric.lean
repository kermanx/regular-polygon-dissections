module

public import Dissections.Cubes
public import Dissections.Distances

/-!
# Finite metric spaces of prototypes

Compose the isometric cubes with the elementary distance-coordinate
embedding of a finite metric space. Every pairwise distance is preserved
up to one common positive factor, with the same placements for all spaces.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

/-- Up to an explicit common scaling, every finite metric space occurs as
a family of pairwise noncongruent solutions to the 12-into-16 problem.
The Hausdorff distances use a fixed coordinate frame. -/
theorem dodecagon_finite_metric (A : Type*) [MetricSpace A] [Fintype A] :
    ∃ (c : ℝ) (X : A → Set Plane), 0 < c ∧
      c = cutoff / (4 * max (Fintype.card A : ℝ) 1) / max (diam (univ : Set A)) 1 ∧
      (∀ a, Triangulated (X a) (17+4*Fintype.card A) ∧
        Tiling (fun i => Dodecagon.place i '' X a) (regularPolygon 12) ∧
        ∀ i, (componentsOf (Dodecagon.place i '' X a)).ncard = 10+Fintype.card A ∧
          (innerComponents (Dodecagon.place i '' X a)).ncard = 10+Fintype.card A) ∧
      (∀ a b, hausdorffDist (X a) (X b) = c * dist a b ∧
        ∀ f : Plane ≃ᵢ Plane, f '' X a = X b → a = b) := by
  obtain ⟨ε,Y,hε,hε',valid,isom⟩ := dodecagon_isometric_cubes (Fintype.card A)
  obtain ⟨c,u,hc,scale,box,metric⟩ := distance_coordinates A hε
  refine ⟨c,fun a => Y (u a),hc,by rw [scale,hε'],fun a => valid _ (box a),?_⟩
  intro a b
  obtain ⟨hd,hi⟩ := isom _ _ (box a) (box b)
  refine ⟨hd.trans (metric _ _),fun f he => ?_⟩
  have h := metric a b
  rw [hi f he,dist_self] at h
  exact dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hc.ne')

end Dissections
