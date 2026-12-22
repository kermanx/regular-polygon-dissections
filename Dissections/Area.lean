module

public import Dissections.Result
public import Dissections.Decagon
public import Dissections.Dodecagon
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Areas with respect to Euclidean volume

These are consequences of the set-theoretic tilings. No comparison of
computed areas is used to prove that the pieces cover the target.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set MeasureTheory

theorem Patch.null_frontier (A : Patch Plane) : volume (frontier (region A)) = 0 := by
  induction A with
  | nil =>
    have he : region ([] : Patch Plane) = ∅ := by ext; simp [region]
    simp [he]
  | cons T A ih =>
    have he : region (T :: A) = T.region ∪ region A := by ext; simp [region]
    rw [he]
    apply measure_mono_null (frontier_union_subset _ _)
    exact measure_union_null
      (measure_mono_null inter_subset_left ((convex_convexHull ℝ _).addHaar_frontier volume))
      (measure_mono_null inter_subset_right ih)

theorem Grid.motion_volume (G : Grid) (M : Move) (hm : G.ok M = true)
    {S : Set Plane} (hs : IsClosed S) : volume (G.motion M hm '' S) = volume S := by
  let f : Plane →ₗᵢ[ℝ] Plane := ⟨G.linear M, G.norm_linear M hm⟩
  have h : MeasurePreserving (G.motion M hm) volume volume :=
    (measurePreserving_add_right volume (G.out.read M.offset)).comp
      (f.toLinearIsometryEquiv rfl).measurePreserving
  have hc : IsClosed (G.motion M hm '' S) :=
    (G.motion M hm).toHomeomorph.isClosedMap _ hs
  have he := h.measure_preimage hc.measurableSet.nullMeasurableSet
  rw [preimage_image_eq _ (G.motion M hm).injective] at he
  exact he.symm

theorem Tiling.area {k : ℕ} {parts : Fin k → Set Plane} {target : Set Plane}
    (h : Tiling parts target)
    (hcomp : ∀ i, IsCompact (parts i))
    (hnull : ∀ i, volume (frontier (parts i)) = 0)
    (heq : ∀ i j, volume (parts i) = volume (parts j)) (i : Fin k) :
    0 < volume (parts i) ∧ volume (parts i) < ⊤ ∧
      volume target = k * volume (parts i) := by
  have hsep : Pairwise (Function.onFun (AEDisjoint volume) parts) := by
    intro j l hj
    apply measure_mono_null _ (measure_union_null (hnull j) (hnull l))
    rintro x ⟨hx,hy⟩
    by_cases hi : x ∈ interior (parts j)
    · exact Or.inr ⟨subset_closure hy, fun he => disjoint_left.mp (h.separate hj) hi he⟩
    · exact Or.inl ⟨subset_closure hx,hi⟩
  refine ⟨lt_of_lt_of_le (isOpen_interior.measure_pos volume (h.thick i))
    (measure_mono interior_subset),?_,?_⟩
  · exact (hcomp i).measure_lt_top
  · rw [← h.cover, measure_iUnion₀ hsep (fun j => (h.closed j).measurableSet.nullMeasurableSet),
      tsum_fintype]
    calc
      _ = ∑ _j : Fin k, volume (parts i) := Finset.sum_congr rfl fun j _ => heq j i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem accepts.area {k : ℕ} {G : Grid} {B : Outline Pt} {ms : Fin k → Move}
    {A ghosts : Patch Pt} (cert : accepts G B ms A ghosts) (i : Fin k) :
    let cell := G.motion (ms i) (cert.matrix_ok i) '' Patch.region (A.map (Tri.map G.read))
    0 < volume cell ∧ volume cell < ⊤ ∧
      volume (B.map G.out.read).hull = k * volume cell := by
  refine cert.tiling.area ?_ ?_ ?_ i
  · intro j
    exact (Patch.compact _).image (G.motion _ _).continuous
  · intro j
    rw [Grid.motion_patch]
    exact Patch.null_frontier _
  · intro j l
    rw [G.motion_volume _ _ (Patch.closed _), G.motion_volume _ _ (Patch.closed _)]

namespace Decagon

theorem part_area (i : Fin 8) :
    0 < volume (place i '' proto) ∧ volume (place i '' proto) < ⊤ ∧
      volume (regularPolygon 10) = 8 * volume (place i '' proto) := by
  rw [← target]
  have h := certificate.area i
  change _ ∧ _ ∧ _ = ((8 : ℕ) : ENNReal) * _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Decagon

namespace Dodecagon

theorem part_area (i : Fin 16) :
    0 < volume (place i '' proto) ∧ volume (place i '' proto) < ⊤ ∧
      volume (regularPolygon 12) = 16 * volume (place i '' proto) := by
  rw [← target]
  have h := certificate.area i
  change _ ∧ _ ∧ _ = ((16 : ℕ) : ENNReal) * _ at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Dodecagon

end Dissections
