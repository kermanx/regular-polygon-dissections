module

public import Dissections.Variation
public import Dissections.Area

/-!
# A continuum of inequivalent polygonal prototypes

All prototypes use the same sixteen maps. The triangular realisations are
explicit and have pairwise disjoint interiors. The parameter can be
recovered from the diameter of a smallest connected component.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

theorem Tri.band_apart {T : Tri Plane} (h : T.good) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    Apart (T.band₁ t).region (T.band₂ t).region := by
  let V := Tri.mk T.a (along T.a T.b t) T.c
  have cv : Convex ℝ V.region := convex_convexHull ℝ _
  have h₁ : (T.band₂ t).region ⊆ V.region :=
    hull_sub cv V.member_c (along_mem cv V.member_a V.member_c ht.le hu.le) V.member_b
  exact (Apart.smaller (cut_once h ht hu).2.2.2 h₁ (Subset.refl _)).symm

theorem noOverlaps.cons_of_apart {T : Tri Plane} {L : Patch Plane}
    (g : noOverlaps L) (h : Apart T.region (Patch.region L)) : noOverlaps (T :: L) :=
  List.pairwise_cons.mpr ⟨fun U hu => Apart.smaller h (Subset.refl _) (fun _ hp => ⟨U,hu,hp⟩),g⟩

theorem separated_triangles {G : Chart} {L : Patch Pt}
    (hv : Patch.valid (L.map (Tri.map G.read)))
    (h : L.Pairwise (fun T U => beyond G.d T U = true ∨ beyond G.d U T = true)) :
    noOverlaps (L.map (Tri.map G.read)) := by
  induction L with
  | nil => exact .nil
  | cons t L ih =>
    obtain ⟨hu,hl⟩ := List.pairwise_cons.mp h
    have hl' : Patch.valid (L.map (Tri.map G.read)) :=
      fun T ht => hv T (List.mem_cons_of_mem _ ht)
    apply noOverlaps.cons_of_apart (ih hl' hl)
    apply apart_patch (hv _ List.mem_cons_self) hl'
    exact List.all_eq_true.mpr fun u hm => Bool.or_eq_true_iff.mpr (hu u hm)

namespace Dodecagon.Family

def cells (t : ℝ) : Patch Plane :=
  ((triangle.cap t).map mirror).swap :: triangle.band₁ t :: triangle.band₂ t :: rest

theorem cells_region (t : ℝ) : Patch.region (cells t) = shape t := by
  rw [cells,Patch.union_cons,Patch.union_cons,Patch.union_cons,Tri.swap_region,← Tri.image_region,
    union_comm, ← union_assoc]
  rfl

theorem cells_valid {t : ℝ} (ht : 0 < t) (hu : t < 1) : Patch.valid (cells t) := by
  obtain ⟨hc,h₁,h₂,_⟩ := Tri.cut triangle_good ht hu
  intro U h
  simp only [cells,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|h
  · exact mirror_good hc
  · exact h₁
  · exact h₂
  · exact rest_valid U h

theorem rest_noOverlaps : noOverlaps rest := by
  apply separated_triangles (G := grid.toChart) (L := fixed) rest_valid
  decide +kernel

theorem cells_noOverlaps {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    noOverlaps (cells t) := by
  have hu' : t < 1 := by linarith
  have hb : triangle.band t ⊆ triangle.region := by
    rw [(Tri.cut triangle_good ht hu').2.2.2.1]
    exact subset_union_left
  have h₁ : Apart (triangle.band₁ t).region (Patch.region rest) :=
    Apart.smaller separate (subset_union_left.trans hb) (Subset.refl _)
  have h₂ : Apart (triangle.band₂ t).region (Patch.region rest) :=
    Apart.smaller separate (subset_union_right.trans hb) (Subset.refl _)
  unfold cells
  apply noOverlaps.cons_of_apart
  · apply noOverlaps.cons_of_apart (noOverlaps.cons_of_apart rest_noOverlaps h₂)
    rw [Patch.union_cons]
    exact (Tri.band_apart triangle_good ht hu').join h₁ (triangle.band₂ t).compact.isClosed
  · rw [Tri.swap_region, ← Tri.image_region,Patch.union_cons,Patch.union_cons,← union_assoc]
    exact (isolated ht hu).symm.mono interior_subset interior_subset

theorem dissection {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    HasDissection (regularPolygon 12) 16 21 := by
  apply of_triangles (cells t) place rfl (by simp [cells]) (cells_valid ht hu)
  simp_rw [cells_region]
  exact tiling ht hu

theorem area {t : ℝ} (ht : 0 < t) (hu : t < 1) (i : Fin 16) :
    0 < (MeasureTheory.volume (place i '' shape t)) ∧ (MeasureTheory.volume (place i '' shape t)) < ⊤ ∧
    MeasureTheory.volume (regularPolygon 12) = 16 * (MeasureTheory.volume (place i '' shape t)) := by
  have h := (tiling ht hu).area
    (fun j => (compact t).image (place j).continuous)
    (fun j => by
      change MeasureTheory.volume (frontier ((place j).toHomeomorph '' shape t)) = 0
      rw [← Homeomorph.image_frontier]
      change MeasureTheory.volume (place j '' frontier (shape t)) = 0
      rw [place,Grid.motion_volume _ _ _ isClosed_frontier,← cells_region]
      exact Patch.null_frontier _)
    (fun j l => by
      rw [place, place,Grid.motion_volume _ _ _ (compact t).isClosed,
        Grid.motion_volume _ _ _ (compact t).isClosed]) i
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Dodecagon.Family

end Dissections
