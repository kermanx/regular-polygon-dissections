module

public import Dissections.Spectrum

/-!
# The small component diameters of a tile may be prescribed arbitrarily

All choices use the same sixteen placements. Nothing is assumed about
rationality of the desired sizes, or about a positive lower bound shared
by all choices. Each single construction has only finitely many faces.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family
open Set Metric

theorem assemble {U V : Set Plane} (hu : Polygonal U) (hv : Polygonal V)
    (he : proto = U ∪ V) (hd : Apart U V) (hx : Exchangeable V) :
    Tiling (fun i => place i '' (U ∪ mirror '' V)) (regularPolygon 12) := by
  have old := Dodecagon.tiling
  by_cases hn : V.Nonempty
  · have hi := hv.thick hn
    have h : Tiling (fun i => (place i '' U) ∪ (place i '' V)) (regularPolygon 12) := by
      simp_rw [he,image_union] at old
      exact old
    have h' := Tiling.reassign (A := fun i => place i '' U) (B := fun i => place i '' V)
      h (fun i => (place i).toHomeomorph.isClosedMap _ hu.closed)
      (fun i => (place i).toHomeomorph.isClosedMap _ hv.closed)
      (fun i => by
        change (interior ((place i).toHomeomorph '' V)).Nonempty
        rw [← Homeomorph.image_interior]
        exact hi.image _)
      (fun i => hd.image (place i).toHomeomorph) partner_involutive.bijective
    unfold Exchangeable at hx
    simp_rw [image_union,hx]
    exact h'
  · rw [Set.not_nonempty_iff_eq_empty.mp hn] at he ⊢
    rw [image_empty,← he]
    exact old

theorem backdrop_large {U : Set Plane} (hu : Polygonal U) (ha : IsPreconnected (U ∪ anchor.region)) :
    Spans (backdrop U) (length/2) := by
  have h₀ : Spans (Patch.region rest) (length/2) := Patch.spans long_edges
  rintro p (hp | hp)
  · have sub : U ∪ anchor.region ⊆ backdrop U := union_subset_union (Subset.refl _) anchor_sub
    -- The connected set used here is compact for a polygonal U. A direct
    -- distance bound needs boundedness of that set.
    have hm := long_edges anchor anchor_mem
    exact ⟨_,sub,Or.inl hp,ha,hm.trans (dist_le_diam_of_mem
      ((hu.compact.union anchor.compact).isBounded)
      (Or.inr anchor.member_a) (Or.inr anchor.member_b))⟩
  · obtain ⟨W,hs,hw⟩ := h₀ p hp
    exact ⟨W,hs.trans subset_union_right,hw⟩

def realize (U V : Set Plane) := backdrop U ∪ mirror '' V

theorem Selection.realization {U V : Set Plane} {W : Finset ℝ} (h : Selection 1 W U V)
    (hw : ∀ d ∈ W, d ∈ Ioo (0 : ℝ) (length/2)) :
    Triangulated (realize U V) (17 + 4*W.card) ∧
    Tiling (fun i => place i '' realize U V) (regularPolygon 12) ∧
    Counts (realize U V) (10 + W.card) ∧
    componentDiameters (realize U V) ∩ Iio (length/2) = ↑W ∧
    (smallComponents (realize U V) (length/2)).encard = W.card := by
  unfold realize
  have ht : triangle.region = U ∪ V := chip_one.symm.trans h.split
  have hU : U ⊆ triangle.region := ht.symm ▸ subset_union_left
  have hV : V ⊆ triangle.region := ht.symm ▸ subset_union_right
  have bg : Polygonal (backdrop U) := h.retained.union
    ⟨rest,rest_valid,rest_noOverlaps,rfl⟩ (separate.smaller hU (Subset.refl _))
  have he : proto = backdrop U ∪ V := by
    rw [refinement,ht,backdrop,union_right_comm]
  have hd : Apart (backdrop U) V :=
    (Apart.join h.apart.symm (separate.smaller hV (Subset.refl _)) h.retained.closed).symm
  obtain ⟨a,ha,_,ha',hsub⟩ := h.small
  have hsep : Disjoint (backdrop U) (mirror '' V) :=
    outside_half.mono (he.symm ▸ subset_union_left)
      (image_mono (hsub.trans (triangle.cap_mono ha ha')))
  have reflected := h.selected.reflect
  have him : componentDiameters (mirror '' V) = ↑W :=
    (componentDiameters.image V mirror.toIsometryEquiv).trans h.sizes
  have hc : Counts (mirror '' V) W.card := Counts.image mirror.toHomeomorph h.count
  have small : smallComponents (backdrop U ∪ mirror '' V) (length/2) = componentsOf (mirror '' V) :=
    smallComponents.split bg.compact reflected.closed hsep
      (backdrop_large h.retained h.attached.connected)
      (fun d hd => (hw d (by rw [him] at hd; exact hd)).2)
  refine ⟨?_,assemble bg h.selected he hd h.exchangeable,
    (backdrop_counts hU h.attached h.outer).union hc hsep,?_,?_⟩
  · by_cases hn : W.Nonempty
    · have hpos := Finset.card_pos.mpr hn
      obtain ⟨ht,hv⟩ := h.mesh hn
      have hr : Triangulated (Patch.region rest) 18 :=
        ⟨rest,rfl,rest_valid,rest_noOverlaps,rfl⟩
      rw [show 17+4*W.card = 2*W.card + 18 + (2*W.card - 1) by omega]
      exact (ht.union hr (separate.smaller hU (Subset.refl _))).union
        hv.reflect (hsep.mono interior_subset interior_subset)
    · have hw := Finset.not_nonempty_iff_eq_empty.mp hn
      rw [h.blank hw,union_empty] at he
      rw [h.blank hw,image_empty,union_empty,← he,hw,Finset.card_empty]
      exact original_mesh
  · rw [← smallComponents.diameters,small,← diameters_eq,him]
  · rw [small,hc.whole]

theorem prescribe (W : Finset ℝ) (hw : ∀ d ∈ W, d ∈ Ioo (0 : ℝ) (length/2)) :
    ∃ X : Set Plane, Triangulated X (17 + 4*W.card) ∧
      Tiling (fun i => place i '' X) (regularPolygon 12) ∧
      Counts X (10 + W.card) ∧ componentDiameters X ∩ Iio (length/2) = ↑W ∧
      (smallComponents X (length/2)).encard = W.card := by
  have hl := equilateral.1
  obtain ⟨U,V,h⟩ := selection W (b := 1) (by norm_num) (by norm_num)
    (fun d hd => ⟨(hw _ hd).1,by linarith [(hw _ hd).2],(hw _ hd).2⟩)
  exact ⟨_,h.realization hw⟩

end Dissections.Dodecagon.Family

namespace Dissections
open Set Metric Dodecagon.Family

/-- An explicit positive threshold, in units of the circumradius. -/
noncomputable def cutoff : ℝ := (2 - Real.sqrt 3) / (2 * Real.sqrt 6)

theorem cutoff_eq : cutoff = length / 2 := by rw [length_exact,cutoff]; ring

theorem cutoff_pos : 0 < cutoff := by rw [cutoff_eq]; exact half_pos equilateral.1

open MeasureTheory
open scoped ENNReal

/-- Quantitative statement with the explicit placements. Every prescribed
diameter occurs exactly once. Both component counts are exact, with a
linear-size triangulation even for arbitrarily close real diameters. -/
theorem dodecagon_exact (W : Finset ℝ) (hw : ∀ d ∈ W, d ∈ Ioo (0 : ℝ) cutoff) :
    ∃ X : Set Plane, Triangulated X (17 + 4*W.card) ∧
      Tiling (fun i => Dodecagon.place i '' X) (regularPolygon 12) ∧
      ∀ i, let Y := Dodecagon.place i '' X
           (componentsOf Y).ncard = 10 + W.card ∧
           (innerComponents Y).ncard = 10 + W.card ∧
           componentDiameters Y ∩ Iio cutoff = ↑W ∧
           (∀ d ∈ W, ∃! K, K ∈ componentsOf Y ∧ diam K = d) ∧
           0 < volume Y ∧ volume Y < ⊤ ∧ volume (regularPolygon 12) = 16 * volume Y := by
  rw [cutoff_eq] at hw ⊢
  obtain ⟨X,hX,ht,hc,hd,hn⟩ := prescribe W hw
  refine ⟨X,hX,ht,?_⟩
  intro i
  let g := (Dodecagon.place i).toIsometryEquiv
  have cnt := (Counts.image g.toHomeomorph hc).ncard
  have sizes : componentDiameters (g '' X) ∩ Iio (length/2) = ↑W := by
    rw [componentDiameters.image,hd]
  have num : (smallComponents (g '' X) (length/2)).encard = W.card := by
    rw [smallComponents.image,(Set.image_injective.mpr g.injective).encard_image,hn]
  exact ⟨cnt.1,cnt.2,sizes,smallComponents.once sizes num,
    Dodecagon.area_of_polygonal hX.poly ht i⟩

/-- A single collection of motions realises *every* prescribed finite set
of small component diameters. The equality holds for every placed copy. -/
theorem dodecagon_prescribed_diameters :
    ∃ g : Fin 16 → Plane ≃ᵢ Plane, ∀ W : Finset ℝ,
      (∀ d ∈ W, d ∈ Ioo (0 : ℝ) cutoff) →
      ∃ X : Set Plane, Polygonal X ∧ Tiling (fun i => g i '' X) (regularPolygon 12) ∧
        ∀ i, componentDiameters (g i '' X) ∩ Iio cutoff = ↑W := by
  refine ⟨fun i => (Dodecagon.place i).toIsometryEquiv,?_⟩
  intro W hw
  obtain ⟨X,hX,ht,hs⟩ := dodecagon_exact W hw
  exact ⟨X,hX.poly,ht,fun i => (hs i).2.2.1⟩

theorem small_values (n : ℕ) :
    ∃ d : Fin n → ℝ, Function.Injective d ∧ ∀ i, d i ∈ Ioo (0 : ℝ) cutoff := by
  let d (j : Fin n) := ((j.val : ℝ) + 1) / ((n : ℝ) + 1) * cutoff
  have hm (j : Fin n) : d j ∈ Ioo (0 : ℝ) cutoff := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    refine ⟨mul_pos (div_pos (by positivity) hn) cutoff_pos,?_⟩
    apply mul_lt_of_lt_one_left cutoff_pos
    exact (div_lt_one hn).mpr (by exact_mod_cast Nat.add_lt_add_right j.isLt 1)
  have hi : Function.Injective d := by
    intro j k h
    unfold d at h
    have h' := mul_right_cancel₀ cutoff_pos.ne' h
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h'' := add_right_cancel ((div_left_inj₀ hn.ne').mp h')
    exact Fin.ext (by exact_mod_cast h'')
  exact ⟨d,hi,hm⟩

/-- All component counts starting at ten are attainable, with the
same explicit placements, and with both notions of component. -/
theorem dodecagon_every_count (n : ℕ) :
    ∃ X : Set Plane, Triangulated X (17 + 4*n) ∧
      Tiling (fun i => Dodecagon.place i '' X) (regularPolygon 12) ∧
      ∀ i, (componentsOf (Dodecagon.place i '' X)).ncard = 10 + n ∧
        (innerComponents (Dodecagon.place i '' X)).ncard = 10 + n := by
  obtain ⟨d,hi,hm⟩ := small_values n
  have hn : (Finset.univ.image d).card = n := by
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  obtain ⟨X,hX,ht,hs⟩ := dodecagon_exact (Finset.univ.image d) (by
    intro r hr
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    exact hm j)
  rw [hn] at hX hs
  exact ⟨X,hX,ht,fun i => ⟨(hs i).1,(hs i).2.1⟩⟩

/-- From the unlabelled geometry of any isometric image one can
recover the input W, even without the placements or triangle list. -/
theorem dodecagon_recoverable :
    ∃ X : {W : Finset ℝ // ∀ d ∈ W, d ∈ Ioo (0 : ℝ) cutoff} → Set Plane,
      (∀ w, Triangulated (X w) (17 + 4*w.val.card) ∧
        Tiling (fun i => Dodecagon.place i '' X w) (regularPolygon 12) ∧
        ∀ g : Plane ≃ᵢ Plane, componentDiameters (g '' X w) ∩ Iio cutoff = ↑w.val) ∧
      ∀ v w, (∃ f : Plane ≃ᵢ Plane, f '' X v = X w) ↔ v = w := by
  let A := {W : Finset ℝ // ∀ d ∈ W, d ∈ Ioo (0 : ℝ) cutoff}
  choose X hX hT hS using (fun w : A => dodecagon_exact w.val w.property)
  have recover (w : A) (g : Plane ≃ᵢ Plane) :
      componentDiameters (g '' X w) ∩ Iio cutoff = ↑w.val := by
    have he := (hS w 0).2.2.1
    change componentDiameters ((Dodecagon.place 0).toIsometryEquiv '' X w) ∩ Iio cutoff = ↑w.val at he
    rw [componentDiameters.image] at he ⊢
    exact he
  refine ⟨X,fun w => ⟨hX w,hT w,recover w⟩,?_⟩
  intro v w
  constructor
  · rintro ⟨f,he⟩
    have h := recover v f
    rw [he] at h
    have g := recover w (IsometryEquiv.refl Plane)
    rw [componentDiameters.image] at g
    exact Subtype.ext (Finset.coe_injective (h.symm.trans g))
  · rintro rfl
    exact ⟨IsometryEquiv.refl Plane,Set.image_id _⟩

/-- In particular there is no upper bound on the number of connected
components needed to describe all these different prototypes. -/
theorem dodecagon_many_components (n : ℕ) :
    ∃ (X : Set Plane) (g : Fin 16 → Plane ≃ᵢ Plane),
      Polygonal X ∧ Tiling (fun i => g i '' X) (regularPolygon 12) ∧
      ∀ i, ∃ p : Fin n → Plane, (∀ j, p j ∈ g i '' X) ∧
        Function.Injective (fun j => connectedComponentIn (g i '' X) (p j)) := by
  obtain ⟨d,hi,hm⟩ := small_values n
  obtain ⟨g,hg⟩ := dodecagon_prescribed_diameters
  obtain ⟨X,hX,ht,he⟩ := hg (Finset.univ.image d) (by
    intro r hr
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    exact hm j)
  refine ⟨X,g,hX,ht,?_⟩
  intro i
  have hall (j : Fin n) : d j ∈ componentDiameters (g i '' X) := by
    have hh : d j ∈ componentDiameters (g i '' X) ∩ Iio cutoff := by
      rw [he i]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact hh.1
  unfold componentDiameters at hall
  simp only [mem_ofPred_eq] at hall
  choose p hp hd using hall
  exact ⟨p,hp,fun j k h => hi ((hd j).symm.trans ((congrArg Metric.diam h).trans (hd k)))⟩

end Dissections
