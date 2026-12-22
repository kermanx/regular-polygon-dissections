module

public import Dissections.PathMetric
public import Dissections.RowCounts

/-!
# Prescribed topology and an isometric family of solutions

For any k > 0 and b ≥ k + 90 one obtains k closed components and b
interior components. Above the lower edge of this range, the same
construction gives entire cubes with those counts.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric MeasureTheory Dodecagon.Family Dodecagon.Family.Chain DodecagonPath.Rows
open Dodecagon (place)

/-- Every placement has the specified components. The list d gives all the
small components, including multiplicities. -/
def Prescribed {m : ℕ} (d : Fin m → ℝ) (b : ℕ) (X : Set Plane) : Prop :=
  Polygonal X ∧ Tiling (fun i => place i '' X) (regularPolygon 12) ∧
    ∀ i, WithIslands (place i '' X) d ∧
      (componentsOf (place i '' X)).ncard = 1+m ∧
      (innerComponents (place i '' X)).ncard = b ∧
      0 < volume (place i '' X) ∧ volume (place i '' X) < ⊤ ∧
      volume (regularPolygon 12) = 16 * volume (place i '' X)

theorem DodecagonPath.Rows.full {m n : ℕ} {d : Fin m → ℝ} {p : Fin n → ℝ}
    (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    Prescribed d (92+n+m) (tile d p) := by
  obtain ⟨hs,ht⟩ := tiled hd hp
  obtain ⟨hc,h₁,h₂⟩ := census hd hp
  refine ⟨hs,ht,fun i => ⟨hc.image (place i),?_,?_,Dodecagon.area_of_polygonal hs ht i⟩⟩
  · change (componentsOf ((place i).toHomeomorph '' tile d p)).ncard = _
    rw [componentsOf.image,ncard_image_of_injective _ (Set.image_injective.mpr
      (place i).toHomeomorph.injective),h₁]
  · exact (innerComponents_ncard (place i).toHomeomorph _).trans (h₂.trans (by omega))

/-- The cube scale does not depend on how many islands are prescribed,
nor on the lengths chosen for them. -/
theorem dodecagon_prescribed_cubes (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {m : ℕ} (d : Fin m → ℝ), (∀ i, d i ∈ Ioo 0 islandLimit) →
        ∃ X : (Fin n → ℝ) → Set Plane,
          (∀ p, InBox ε p → Prescribed d (92+n+m) (X p)) ∧
          (∀ p q, InBox ε p → InBox ε q →
            hausdorffDist (X p) (X q) = dist p q ∧
            IsLeast (range fun f : Plane ≃ᵢ Plane => hausdorffDist (f '' X p) (X q)) (dist p q) ∧
            ∀ f : Plane ≃ᵢ Plane, f '' X p = X q → p = q ∧ ∀ x, f x = x) := by
  obtain ⟨ε,hε,he,h⟩ := optimal n
  refine ⟨ε,hε,?_⟩
  intro m d hd
  rw [islandLimit_eq] at hd
  exact ⟨tile d,fun _ hp => full hd (hp.weaken he),fun _ _ hp hq => h hd hp hq⟩

/-- The entire region b ≥ 91 + m, with all m prescribed diameters, is attained. -/
theorem dodecagon_prescribed_counts {m : ℕ} (d : Fin m → ℝ)
    (hd : ∀ j, d j ∈ Ioo 0 islandLimit) (b : ℕ) (hb : 91+m ≤ b) :
    ∃ X : Set Plane, Prescribed d b X := by
  by_cases h : b = 91+m
  · rw [h]
    exact dodecagon_islands d hd
  let n := b - (92+m)
  have he : b = 92+n+m := by unfold n; omega
  rw [islandLimit_eq] at hd
  refine ⟨tile d (fun _ : Fin n => 0),?_⟩
  rw [he]
  exact full hd (fun _ => ⟨le_rfl,(capWidth_pos n).le⟩)

/-- The closed count and interior count can be chosen independently in
the stated range. No optimality of 90 is asserted. -/
theorem dodecagon_component_pairs (k b : ℕ) (hk : 0 < k) (hb : k+90 ≤ b) :
    ∃ X : Set Plane, Polygonal X ∧ Tiling (fun i => place i '' X) (regularPolygon 12) ∧
      ∀ i, (componentsOf (place i '' X)).ncard = k ∧
           (innerComponents (place i '' X)).ncard = b := by
  obtain ⟨X,hp,ht,h⟩ := dodecagon_prescribed_counts
    (fun _ : Fin (k-1) => islandLimit / 2)
    (fun _ => ⟨half_pos islandLimit_pos,half_lt_self islandLimit_pos⟩) b (by omega)
  exact ⟨X,hp,ht,fun i => ⟨(h i).2.1.trans (by omega),(h i).2.2.1⟩⟩

end Dissections
