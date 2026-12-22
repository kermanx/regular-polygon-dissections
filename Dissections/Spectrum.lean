module

public import Dissections.Selection

/-!
# The small connected components, with no multiplicity ambiguity

Counting the reflected components and their distinct diameters shows
that each of the prescribed diameters occurs exactly once.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

/-- Components of S with diameter strictly smaller than r. -/
def smallComponents (S : Set Plane) (r : ℝ) :=
  {K ∈ componentsOf S | diam K < r}

theorem smallComponents.diameters (S : Set Plane) (r : ℝ) :
    diam '' smallComponents S r = componentDiameters S ∩ Iio r := by
  rw [diameters_eq]
  ext d
  constructor
  · rintro ⟨K,⟨h,h'⟩,rfl⟩
    exact ⟨⟨K,h,rfl⟩,h'⟩
  · rintro ⟨⟨K,h,rfl⟩,h'⟩
    exact ⟨K,⟨h,h'⟩,rfl⟩

theorem smallComponents.image (G : Plane ≃ᵢ Plane) (S : Set Plane) (r : ℝ) :
    smallComponents (G '' S) r = (fun A => G '' A) '' smallComponents S r := by
  have he := componentsOf.image G.toHomeomorph S
  change componentsOf (G '' S) = (fun A => G '' A) '' componentsOf S at he
  unfold smallComponents
  rw [he]
  ext K
  constructor
  · rintro ⟨⟨J,hJ,rfl⟩,h⟩
    rw [G.diam_image] at h
    exact ⟨J,⟨hJ,h⟩,rfl⟩
  · rintro ⟨J,⟨hJ,h⟩,rfl⟩
    exact ⟨⟨J,hJ,rfl⟩,by rw [G.diam_image]; exact h⟩

theorem smallComponents.split {A B : Set Plane} {r : ℝ}
    (ha : IsCompact A) (hb : IsClosed B) (hd : Disjoint A B)
    (hl : Spans A r) (hs : ∀ d ∈ componentDiameters B, d < r) :
    smallComponents (A ∪ B) r = componentsOf B := by
  have he := (componentsOf.union ha.isClosed hb hd (Subset.refl _) (Subset.refl _)).1
  unfold smallComponents
  rw [he]
  ext K
  constructor
  · rintro ⟨h|h,h'⟩
    · have hm : diam K ∈ componentDiameters A := by
        rw [diameters_eq]; exact mem_image_of_mem _ h
      exact False.elim (not_le.mpr h' (componentDiameters.lower ha hl hm))
    · exact h
  · intro h
    refine ⟨Or.inr h,hs _ ?_⟩
    rw [diameters_eq]
    exact mem_image_of_mem _ h

theorem smallComponents.once {S : Set Plane} {r : ℝ} {W : Finset ℝ}
    (h : componentDiameters S ∩ Iio r = ↑W)
    (hn : (smallComponents S r).encard = W.card) :
    ∀ d ∈ W, ∃! K, K ∈ componentsOf S ∧ diam K = d := by
  rw [← smallComponents.diameters] at h
  have inj : InjOn diam (smallComponents S r) :=
    (finite_of_encard_eq_coe hn).injOn_of_encard_image_eq
      (by rw [h,encard_coe_eq_coe_finsetCard,hn])
  intro d hd
  have hm : d ∈ diam '' smallComponents S r := by rw [h]; exact hd
  obtain ⟨K,⟨hK,hl⟩,rfl⟩ := hm
  refine ⟨K,⟨hK,rfl⟩,?_⟩
  rintro J ⟨hJ,hj⟩
  exact inj ⟨hJ,hj.symm ▸ hl⟩ ⟨hK,hl⟩ hj

namespace Dodecagon
open MeasureTheory
open scoped ENNReal

theorem area_of_polygonal {X : Set Plane} (hv : Polygonal X)
    (ht : Tiling (fun i => place i '' X) (regularPolygon 12)) (i : Fin 16) :
    0 < volume (place i '' X) ∧ volume (place i '' X) < ⊤ ∧
      volume (regularPolygon 12) = 16 * volume (place i '' X) := by
  obtain ⟨L,_,_,rfl⟩ := hv
  have h := ht.area
    (fun j => (Patch.compact _).image (place j).continuous)
    (fun j => by
      change volume (frontier ((place j).toHomeomorph '' Patch.region L)) = 0
      rw [← Homeomorph.image_frontier]
      change volume (place j '' frontier (Patch.region L)) = 0
      rw [place,Grid.motion_volume _ _ _ isClosed_frontier]
      exact Patch.null_frontier _)
    (fun j l => by
      rw [place, place,Grid.motion_volume _ _ _ (Patch.closed _),
        Grid.motion_volume _ _ _ (Patch.closed _)]) i
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Dodecagon
end Dissections
