module

public import Dissections.Pattern

/-!
# Exact change of area under local editing

The two copies of a design cut out of the original piece and their two
transferred images contribute equally. Boundaries are kept throughout
the geometric construction. Only here may null sets be discarded.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set MeasureTheory
open scoped symmDiff

theorem Polygonal.null_boundary {S : Set Plane} (h : Polygonal S) :
    volume (frontier S) = 0 := by
  obtain ⟨L,_,_,rfl⟩ := h
  exact Patch.null_frontier L

theorem Polygonal.null_inter {S T : Set Plane} (h : Polygonal S) (g : Polygonal T)
    (hd : Apart S T) : volume (S ∩ T) = 0 := by
  apply measure_mono_null _ (measure_union_null h.null_boundary g.null_boundary)
  rintro p ⟨hp,hq⟩
  by_cases hi : p ∈ interior S
  · exact Or.inr ⟨subset_closure hq,disjoint_left.mp hd hi⟩
  · exact Or.inl ⟨subset_closure hp,hi⟩

theorem move_difference (f : Plane ≃ᵃⁱ[ℝ] Plane) {A B : Set Plane}
    (ha : IsClosed A) (hb : IsClosed B) :
    volume (f '' A \ f '' B) = volume (A \ B) := by
  have h : MeasurePreserving f volume volume := by
    have he : ⇑f = (· + f 0) ∘ f.linearIsometryEquiv := by
      funext p
      simpa using f.map_vadd 0 p
    rw [he]
    exact (measurePreserving_add_right volume (f 0)).comp f.linearIsometryEquiv.measurePreserving
  have hm : MeasurableSet (f '' A \ f '' B) :=
    (f.toHomeomorph.isClosedMap _ ha).measurableSet.diff (f.toHomeomorph.isClosedMap _ hb).measurableSet
  have he := h.measure_preimage hm.nullMeasurableSet
  rw [preimage_sdiff,preimage_image_eq _ f.injective,preimage_image_eq _ f.injective] at he
  exact he.symm

theorem change_union {A B P Q : Set Plane} (hp : IsClosed P) (hq : IsClosed Q)
    (hap : Disjoint A P) (haq : Disjoint A Q) (hbp : Disjoint B P) :
    volume ((A ∪ P) \ (B ∪ Q)) = volume (A \ B) + volume (P \ Q) := by
  have he : (A ∪ P) \ (B ∪ Q) = (A \ B) ∪ (P \ Q) := by
    ext p
    constructor
    · rintro ⟨h,hq⟩
      exact h.elim (fun ha => Or.inl ⟨ha,fun h => hq (Or.inl h)⟩)
        (fun hp => Or.inr ⟨hp,fun h => hq (Or.inr h)⟩)
    · rintro (⟨ha,hb⟩|⟨hp,hq⟩)
      · exact ⟨Or.inl ha,fun h => h.elim hb (disjoint_left.mp haq ha)⟩
      · exact ⟨Or.inr hp,fun h => h.elim (disjoint_left.mp hbp.symm hp) hq⟩
  rw [he,measure_union (hap.mono sdiff_subset sdiff_subset) (hp.measurableSet.diff hq.measurableSet)]

theorem complement_change {A B P Q : Set Plane} (he : A ∪ P = B ∪ Q)
    (hn : volume (A ∩ P) = 0) (hm : volume (B ∩ Q) = 0) :
    volume (A \ B) = volume (Q \ P) := by
  have le {X Y U V : Set Plane} (he : X ∪ U = Y ∪ V) (hn : volume (X ∩ U) = 0) :
      volume (X \ Y) ≤ volume (V \ U) := by
    have hs : X \ Y ⊆ (V \ U) ∪ (X ∩ U) := by
      rintro p ⟨hp,hq⟩
      by_cases hu : p ∈ U
      · exact Or.inr ⟨hp,hu⟩
      · have h : p ∈ Y ∪ V := he ▸ (show p ∈ X ∪ U from Or.inl hp)
        exact Or.inl ⟨h.resolve_left hq,hu⟩
    exact (measure_mono hs).trans ((measure_union_le _ _).trans (by rw [hn,add_zero]))
  exact le_antisymm (le he hn)
    (le (by rw [union_comm Q,union_comm P,he]) (by rwa [inter_comm]))

namespace Dodecagon.Family

variable {S T : Set Plane}

theorem doubled (hs : Polygonal S) (ht : Polygonal T) (h : S ⊆ window) (g : T ⊆ window) :
    volume (pairRegion S \ pairRegion T) = 2 * volume (S \ T) := by
  rw [← move_difference mirror (pair_poly hs h).closed (pair_poly ht g).closed,pair_eq,pair_eq,
    change_union (hs.map mate).closed (ht.map mate).closed
      (apart_mate.mono h (image_mono h)) (apart_mate.mono h (image_mono g))
      (apart_mate.mono g (image_mono h)),move_difference mate hs.closed ht.closed,two_mul]

theorem one_side (hs : Polygonal S) (ht : Polygonal T) (h : S ⊆ window) (g : T ⊆ window) :
    volume (imprint S \ imprint T) = 2 * volume (S ∆ T) := by
  obtain ⟨ha,ea,da⟩ := removal hs h
  obtain ⟨hb,eb,db⟩ := removal ht g
  have he := complement_change (ea.symm.trans eb)
    (ha.null_inter (pair_poly hs h) da) (hb.null_inter (pair_poly ht g) db)
  rw [imprint,imprint,change_union (pair_poly hs h).reflect.closed (pair_poly ht g).reflect.closed
      (outside_half.mono (retained_sub _) (image_mono (pair_sub h)))
      (outside_half.mono (retained_sub _) (image_mono (pair_sub g)))
      (outside_half.mono (retained_sub _) (image_mono (pair_sub h))),
    he,move_difference mirror (pair_poly hs h).closed (pair_poly ht g).closed,
    doubled ht hs g h,doubled hs ht h g,add_comm,← mul_add,
    measure_symmDiff_eq hs.closed.measurableSet.nullMeasurableSet ht.closed.measurableSet.nullMeasurableSet]

theorem quadrupled (hs : Polygonal S) (ht : Polygonal T) (h : S ⊆ window) (g : T ⊆ window) :
    volume (imprint S ∆ imprint T) = 4 * volume (S ∆ T) := by
  rw [measure_symmDiff_eq (imprint_poly hs h).closed.measurableSet.nullMeasurableSet
      (imprint_poly ht g).closed.measurableSet.nullMeasurableSet,
    one_side hs ht h g,one_side ht hs g h,symmDiff_comm T S,← add_mul]
  norm_num

end Dodecagon.Family
end Dissections
