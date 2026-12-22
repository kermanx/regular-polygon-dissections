module

public import Dissections.PunctureMany
public import Dissections.Room

/-!
# A connected main component and labelled triangular components

Each label indexes a separate component even if two diameters agree.
The finite list need not be ordered and may be empty.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

/-- All the components of X, including multiplicities of their diameters.
The hypotheses in the realization theorem make all dᵢ less than one. -/
def WithIslands {n : ℕ} (X : Set Plane) (d : Fin n → ℝ) : Prop :=
  ∃ (Y : Set Plane) (K : Fin n → Set Plane), 1 ≤ diam Y ∧ Function.Injective K ∧
    componentsOf X = {Y} ∪ range K ∧ ∀ i, diam (K i) = d i ∧
      (interior (K i)).Nonempty ∧ ∃ a b c : Plane, K i = convexHull ℝ {a,b,c}

theorem WithIslands.image {n : ℕ} {d : Fin n → ℝ} {X : Set Plane}
    (hx : WithIslands X d) (f : Plane ≃ᵃⁱ[ℝ] Plane) : WithIslands (f '' X) d := by
  obtain ⟨Y,K,hy,hk,he,hs⟩ := hx
  have inj := Set.image_injective.mpr f.injective
  refine ⟨f '' Y,fun i => f '' K i,?_,fun _ _ e => hk (inj e),?_,?_⟩
  · exact hy.trans (f.toIsometryEquiv.diam_image Y).ge
  · change componentsOf (f.toHomeomorph '' X) = _
    rw [componentsOf.image,he,image_union,image_singleton,← range_comp]
    rfl
  intro i
  obtain ⟨hd,hi,a,b,c,ht⟩ := hs i
  refine ⟨(f.toIsometryEquiv.diam_image _).trans hd,?_,f a,f b,f c,?_⟩
  · change (interior (f.toHomeomorph '' K i)).Nonempty
    rw [← Homeomorph.image_interior]
    exact hi.image _
  change f '' K i = _
  rw [ht]
  exact Tri.image_region f ⟨a,b,c⟩

namespace DodecagonPath
open Dodecagon.Family Dodecagon.Family.Slivers
open Dodecagon (place)

theorem exchange_parts {U V : Set Plane} (hu : Polygonal U) (hv : Polygonal V)
    (he : proto = U ∪ V) (hd : Apart U V) (hx : Exchangeable V) :
    Tiling (fun i => place i '' (U ∪ mirror '' V)) (regularPolygon 12) := by
  have old := tiling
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

variable {n : ℕ} {d : Fin n → ℝ}

def mainland (d : Fin n → ℝ) := closure (proto \ Puncture.holes (island d))
def archipelago (d : Fin n → ℝ) := mainland d ∪ mirror '' Puncture.holes (island d)

theorem exchange_all (d : Fin n → ℝ) : Exchangeable (Puncture.holes (island d)) := by
  apply invariant_exchange
  simp only [Puncture.holes,image_iUnion,island,reflect_cut]

theorem enough (hd : ∀ i, d i ∈ Ioo 0 (length/3)) :
    Puncture.holes (island d) ⊆ interior (chip (2/5)) :=
  iUnion_subset (fun i => (exhibit hd i).2.1)

theorem name_components {Y : Set Plane} (hd : ∀ i, d i ∈ Ioo 0 (length/3))
    (hr : 1 ≤ diam Y)
    (he : componentsOf (Y ∪ mirror '' Puncture.holes (island d)) = {Y} ∪
      componentsOf (mirror '' Puncture.holes (island d)))
    (hf : componentsOf (Puncture.holes (island d)) = range (fun i => (island d i).region)) :
    WithIslands (Y ∪ mirror '' Puncture.holes (island d)) d := by
  refine ⟨Y, fun i => mirror '' (island d i).region, hr, ?_,?_,?_⟩
  · intro i j h
    have eq := Set.image_injective.mpr mirror.injective h
    by_contra hij
    exact disjoint_left.mp (Slivers.separate hd hij) (island d i).member_a
      (eq ▸ (island d i).member_a)
  · rw [he]
    have h := componentsOf.image mirror.toHomeomorph (Puncture.holes (island d))
    rw [hf,← range_comp] at h
    exact congrArg ({Y} ∪ ·) h
  intro i
  obtain ⟨h,_,hs⟩ := exhibit hd i
  refine ⟨(mirror.toIsometryEquiv.diam_image _).trans hs,?_,
    mirror (island d i).a,mirror (island d i).b,mirror (island d i).c,Tri.image_region _ _⟩
  change (interior (mirror.toHomeomorph '' (island d i).region)).Nonempty
  rw [← Homeomorph.image_interior]
  exact (Tri.hasInterior h).image _

theorem island_data (hd : ∀ i, d i ∈ Ioo 0 (length/3)) :
    Polygonal (archipelago d) ∧
    Tiling (fun i => place i '' archipelago d) (regularPolygon 12) ∧
    WithIslands (archipelago d) d ∧
    (componentsOf (archipelago d)).ncard = 1+n ∧ (innerComponents (archipelago d)).ncard = 91+n := by
  let V := Puncture.holes (island d)
  let Y := mainland d
  have hs : V ⊆ interior proto := (enough hd).trans (interior_mono Room.contains)
  obtain ⟨hp,hc,he,hy,hn,hi,hu,hv⟩ := Puncture.cut (island d) mesh.poly
    path.isConnected.isPreconnected (fun i => (exhibit hd i).1)
    (fun i => (exhibit hd i).2.1.trans (interior_mono Room.contains)) (Slivers.separate hd)
  change Polygonal Y at hy
  change Polygonal V at hp
  change (innerComponents Y).encard = (innerComponents proto).encard at hi
  have gap : Disjoint Y (mirror '' V) :=
    Room.avoid.mono (closure_minimal sdiff_subset mesh.poly.closed) (image_mono hs)
  have poly : Polygonal (archipelago d) := hy.union hp.reflect
    (gap.mono interior_subset interior_subset)
  obtain ⟨ha,hb⟩ := Room.persists (enough hd)
  have hr : 1 ≤ diam Y := Room.distant.trans (dist_le_diam_of_mem hy.compact.isBounded
    (subset_closure ha) (subset_closure hb))
  have hy' : componentsOf Y = {Y} := componentsOf.single hn ⟨_,subset_closure ha⟩
  obtain ⟨hj,hdj⟩ := componentsOf.union hy.closed hp.reflect.closed gap
    (Subset.refl _) (Subset.refl _)
  have hh : Counts (mirror '' V) n := Counts.image mirror.toHomeomorph hc
  refine ⟨poly,exchange_parts hy hp hu hv (exchange_all d),
    name_components hd hr (hj.trans (congrArg (· ∪ componentsOf (mirror '' V)) hy')) he,?_,?_⟩
  · change (componentsOf (Y ∪ mirror '' V)).ncard = _
    rw [ncard_def,hj,encard_union_eq hdj,hy',encard_singleton,hh.whole]
    simp
  have orig : (innerComponents proto).encard = 91 := by
    rw [← (finite_of_ncard_ne_zero (component_count ▸ (by decide : (91:ℕ) ≠ 0) :
      (innerComponents proto).ncard ≠ 0)).cast_ncard_eq,component_count]
    norm_num
  change (innerComponents (Y ∪ mirror '' V)).ncard = _
  rw [ncard_def,Puncture.inner_union hy.closed hp.reflect.closed gap,hh.inner,hi,orig]
  simp

end DodecagonPath
end Dissections
