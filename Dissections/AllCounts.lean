module

public import Dissections.Islands

/-!
# All positive numbers of components, with independent diameters

There is exactly one large component. The remaining diameters can be
specified with arbitrary multiplicities in a fixed open interval.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric MeasureTheory DodecagonPath Dodecagon.Family
open Dodecagon (place)

def islandLimit : ℝ := (2 - Real.sqrt 3) / (3 * Real.sqrt 6)

theorem islandLimit_eq : islandLimit = length/3 := by
  rw [islandLimit,length_exact]
  ring

theorem islandLimit_pos : 0 < islandLimit := by
  rw [islandLimit_eq]
  exact div_pos equilateral.1 (by norm_num)

def atDiameter (S : Set Plane) (x : ℝ) := {K ∈ componentsOf S | diam K = x}

theorem WithIslands.census {n : ℕ} {d : Fin n → ℝ} {X : Set Plane}
    (h : WithIslands X d) (f : Plane ≃ᵢ Plane) {x : ℝ} (hx : x < 1) :
    (atDiameter (f '' X) x).ncard = {i | d i = x}.ncard := by
  obtain ⟨Y,K,hy,hk,he,hs⟩ := h
  have he' : componentsOf (f '' X) = (fun J => f '' J) '' ({Y} ∪ range K) := by
    rw [← he]
    exact componentsOf.image f.toHomeomorph X
  have eq : atDiameter (f '' X) x = (fun i => f '' K i) '' {i | d i = x} := by
    unfold atDiameter
    rw [he']
    ext J
    constructor
    · rintro ⟨⟨H,hh,rfl⟩,hd⟩
      rw [f.diam_image] at hd
      rcases hh with hh|⟨i,rfl⟩
      · rw [mem_singleton_iff.mp hh] at hd
        exact False.elim (hx.not_ge (hy.trans hd.le))
      exact ⟨i,(hs i).1.symm.trans hd,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨_,Or.inr ⟨i,rfl⟩,rfl⟩,(f.diam_image _).trans ((hs i).1.trans hi)⟩
  rw [eq]
  exact ncard_image_of_injective _ (fun _ _ h => hk (Set.image_injective.mpr f.injective h))

/-- An ordered list supplies the diameters of *all* but one component.
There is no distinctness or separation hypothesis on the numbers. -/
theorem dodecagon_islands {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ j, d j ∈ Ioo 0 islandLimit) :
    ∃ X : Set Plane, Polygonal X ∧
      Tiling (fun i => place i '' X) (regularPolygon 12) ∧
      ∀ i, WithIslands (place i '' X) d ∧
        (componentsOf (place i '' X)).ncard = 1+n ∧
        (innerComponents (place i '' X)).ncard = 91+n ∧
        0 < volume (place i '' X) ∧ volume (place i '' X) < ⊤ ∧
        volume (regularPolygon 12) = 16 * volume (place i '' X) := by
  rw [islandLimit_eq] at hd
  obtain ⟨hX,ht,hs,hc,hi⟩ := island_data hd
  refine ⟨archipelago d,hX,ht,fun i =>
    ⟨hs.image (place i),?_,(innerComponents_ncard (place i).toHomeomorph _).trans hi,
      Dodecagon.area_of_polygonal hX ht i⟩⟩
  change (componentsOf ((place i).toHomeomorph '' archipelago d)).ncard = _
  rw [componentsOf.image,ncard_image_of_injective _ (Set.image_injective.mpr
    (place i).toHomeomorph.injective),hc]

/-- Diameters can be read with multiplicity after any isometry. -/
theorem dodecagon_multiplicities {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ j, d j ∈ Ioo 0 islandLimit) :
    ∃ X : Set Plane, Polygonal X ∧
      Tiling (fun i => place i '' X) (regularPolygon 12) ∧
      ∀ i, (componentsOf (place i '' X)).ncard = 1+n ∧
        ∀ (f : Plane ≃ᵢ Plane) (x : ℝ), x < 1 →
          (atDiameter (f '' (place i '' X)) x).ncard = {j | d j = x}.ncard := by
  obtain ⟨X,hX,ht,hs⟩ := dodecagon_islands d hd
  exact ⟨X,hX,ht,fun i => ⟨(hs i).2.1,fun f _ hx => (hs i).1.census f hx⟩⟩

/-- No positive number is missing. The sixteen motions are fixed in advance. -/
theorem dodecagon_all_positive_counts (k : ℕ) (hk : 0 < k) :
    ∃ X : Set Plane, Polygonal X ∧
      Tiling (fun i => place i '' X) (regularPolygon 12) ∧
      ∀ i, (componentsOf (place i '' X)).ncard = k ∧
           (innerComponents (place i '' X)).ncard = k + 90 := by
  obtain ⟨X,hX,ht,hs⟩ := dodecagon_islands (fun _ : Fin (k-1) => islandLimit/2)
    (fun _ => ⟨half_pos islandLimit_pos,half_lt_self islandLimit_pos⟩)
  refine ⟨X,hX,ht,fun i => ?_⟩
  rw [(hs i).2.1,(hs i).2.2.1]
  omega

end Dissections
