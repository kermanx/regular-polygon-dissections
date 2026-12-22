module

public import Dissections.StripMarks

/-!
# The Hausdorff bound for both sides of an exchange

The pointwise escape estimate is applied in two disjoint disks. First
bound the distance for the actual set differences, then restore every
boundary by taking closures.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

theorem Nearby.punctured {X D E A B U V : Set Plane} {d : ℝ}
    (h : Nearby (D \ A) (D \ B) d) (g : Nearby (E \ U) (E \ V) d) (hd : 0 ≤ d)
    (hB : B ⊆ D) (hV : V ⊆ E) (hD : D ⊆ X) (hE : E ⊆ X) (he : Disjoint D E) :
    Nearby (X \ (A ∪ U)) (X \ (B ∪ V)) d := by
  rintro x ⟨hx,hx'⟩
  by_cases h₁ : x ∈ D
  · obtain ⟨y,⟨hy,hy'⟩,hxy⟩ := h x ⟨h₁,fun e => hx' (Or.inl e)⟩
    exact ⟨y,⟨hD hy,fun e => e.elim hy' (fun hh => disjoint_left.mp he hy (hV hh))⟩,hxy⟩
  by_cases h₂ : x ∈ E
  · obtain ⟨y,⟨hy,hy'⟩,hxy⟩ := g x ⟨h₂,fun e => hx' (Or.inr e)⟩
    exact ⟨y,⟨hE hy,fun e => e.elim (fun hh => disjoint_left.mp he (hB hh) hy) hy'⟩,hxy⟩
  exact ⟨x,⟨hx,fun e => e.elim (fun hh => h₁ (hB hh)) (fun hh => h₂ (hV hh))⟩,by simpa⟩

namespace Dodecagon.Family.Strip

variable {n : ℕ} {p q : Fin n → ℝ}

def raw (p : Fin n → ℝ) := (proto \ pairRegion (drawing p)) ∪ mirror '' pairRegion (drawing p)

theorem raw_closure (hp : InBox (step n) p) : closure (raw p) = imprint (drawing p) := by
  rw [raw,closure_union,(pair_poly (poly hp) (fits hp)).reflect.closed.closure_eq]
  rfl

theorem forward (hp : InBox (step n) p) (hq : InBox (step n) q) :
    Nearby (raw p) (raw q) (dist p q) := by
  have hw : mirror.symm '' window = disk := by
    rw [window_eq,image_image]
    simp only [AffineIsometryEquiv.symm_apply_apply,image_id']
  have hu := (escape hp hq).image mirror.symm
  rw [image_sdiff mirror.symm.injective,image_sdiff mirror.symm.injective,hw] at hu
  have hv := hu.image flipBD
  rw [image_sdiff flipBD.injective,image_sdiff flipBD.injective] at hv
  have hs : flipBD '' disk ⊆ proto :=
    ((image_mono disk_sub).trans (flip_chip _).subset).trans half_sub
  have hd := hu.punctured hv dist_nonneg (pullback (fits hq)) (image_mono (pullback (fits hq)))
    (disk_sub.trans half_sub) hs disks_disjoint
  have ht := (upper_bound hp hq).image mirror.symm
  exact hd.union ((ht.union (ht.image flipBD)).image mirror)

theorem close (hp : InBox (step n) p) (hq : InBox (step n) q) :
    hausdorffDist (imprint (drawing p)) (imprint (drawing q)) ≤ dist p q := by
  rw [← raw_closure hp,← raw_closure hq,hausdorffDist_closure]
  apply hausdorffDist_le_of_mem_dist dist_nonneg (forward hp hq)
  rw [dist_comm]; exact forward hq hp

theorem present (hp : InBox (step n) p) : (imprint (drawing p)).Nonempty :=
  ⟨_,(imprint_bounds (fits hp)).1 (Frame.stays Frame.a (by decide +kernel) (by decide +kernel))⟩

theorem lower (hp : InBox (step n) p) (hq : InBox (step n) q) (f : Plane ≃ᵢ Plane) :
    dist p q ≤ hausdorffDist (f '' imprint (drawing p)) (imprint (drawing q)) :=
  Marked.lower (step_pos _).le (step_le _) hp hq (marked hp) (marked hq)
    (imprint_poly (poly hp) (fits hp)).compact (imprint_poly (poly hq) (fits hq)).compact
    (present hp) (present hq) f

theorem metric (hp : InBox (step n) p) (hq : InBox (step n) q) :
    hausdorffDist (imprint (drawing p)) (imprint (drawing q)) = dist p q := by
  refine le_antisymm (close hp hq) ?_
  have he := lower hp hq (IsometryEquiv.refl _)
  rwa [show ⇑(IsometryEquiv.refl Plane) = id by rfl,image_id] at he

end Dodecagon.Family.Strip
end Dissections
