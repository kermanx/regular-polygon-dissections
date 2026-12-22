module

public import Dissections.Counts

/-!
# Keeping all of the retained layers connected through the anchor

Each retained layer has a full side on the segment CD. A subtriangle of
the anchor provides an opposite side of exactly that length, so the
interiors connect as well. The outermost layer joins the triangle BAD.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family
open Set

def Outer (b : ℝ) (U : Set Plane) : Prop :=
  ∃ T : Tri Plane, T.good ∧ T.region ⊆ U ∧
    ((triangle.cap b).b, (triangle.cap b).c) ∈ T.edges

theorem anchor_good : anchor.good := rest_valid _ anchor_mem

theorem anchor_slice {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hu : b ≤ 1) :
    ∃ T : Tri Plane, T.good ∧ T.region ⊆ anchor.region ∧
      ((triangle.cap a).c,(triangle.cap b).c) ∈ T.edges := by
  let T := Tri.mk (triangle.cap a).c (triangle.cap b).c anchor.c
  have he : side T.a T.b T.c = (b-a) * side anchor.a anchor.b anchor.c := by
    change side (along anchor.a anchor.b a) (along anchor.a anchor.b b) anchor.c = _
    simp only [side,along,add_f,smul_f]
    ring
  refine ⟨T, lt_of_lt_of_eq (mul_pos (sub_pos.mpr hab) anchor_good) he.symm,?_,.head _⟩
  have cv : Convex ℝ anchor.region := convex_convexHull ℝ _
  exact Tri.hull_sub cv (along_mem cv anchor.member_a anchor.member_b ha (hab.le.trans hu))
    (along_mem cv anchor.member_a anchor.member_b (ha.trans hab.le) hu) anchor.member_c

theorem chip_anchor {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    Solid (chip b ∪ anchor.region) ∧ Outer b (chip b) := by
  obtain ⟨V,hv,hs,he⟩ := anchor_slice (le_refl _) hb hu
  have he' : (triangle.a,(triangle.cap b).c) ∈ V.edges := by
    simpa [Tri.cap,along] using he
  have h := cap_good hb
  exact ⟨(Solid.tri h).glue (Solid.tri anchor_good) h hv (Subset.refl _) hs
    (a := (triangle.cap b).c) (b := triangle.a) (.tail _ (.tail _ (.head _))) he',
    ⟨_,h,Subset.refl _,.tail _ (.head _)⟩⟩

theorem band_cells {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ((triangle.cap b).band₁ (a/b)).good ∧ ((triangle.cap b).band₂ (a/b)).good := by
  obtain ⟨_,hu,hv,_⟩ := Tri.cut (cap_good (ha.trans hab)) (div_pos ha (ha.trans hab))
    ((div_lt_one (ha.trans hab)).mpr hab)
  exact ⟨hu,hv⟩

theorem band_mesh {a b : ℝ} (ha : 0 < a) (hab : a < b) : Triangulated (band a b) 2 := by
  obtain ⟨hu,hv⟩ := band_cells ha hab
  exact (Triangulated.tri hu).union (Triangulated.tri hv)
    (Tri.band_apart (cap_good (ha.trans hab)) (div_pos ha (ha.trans hab))
      ((div_lt_one (ha.trans hab)).mpr hab))

theorem band_solid {a b : ℝ} (ha : 0 < a) (hab : a < b) : Solid (band a b) := by
  obtain ⟨hu,hv⟩ := band_cells ha hab
  exact (Solid.tri hu).glue (Solid.tri hv) hu hv (Subset.refl _) (Subset.refl _)
    (a := (triangle.cap b).c) (b := along triangle.a (triangle.cap b).b (a/b))
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _)))

theorem band_anchor {a b : ℝ} {U : Set Plane} (ha : 0 < a) (hab : a < b) (hu : b ≤ 1)
    (hh : Solid (U ∪ anchor.region)) :
    Solid ((band a b ∪ U) ∪ anchor.region) ∧ Outer b (band a b ∪ U) := by
  obtain ⟨V,hv,hs,he⟩ := anchor_slice ha.le hab hu
  obtain ⟨h₁,h₂⟩ := band_cells ha hab
  have hf : ((triangle.cap b).c,(triangle.cap a).c) ∈ ((triangle.cap b).band₂ (a/b)).edges := by
    have eq := congrArg Tri.c (twice a (ha.trans hab))
    change along triangle.a (triangle.cap b).c (a/b) = (triangle.cap a).c at eq
    rw [← eq]
    exact .head _
  rw [union_assoc]
  exact ⟨(band_solid ha hab).glue hh h₂ hv subset_union_right
    (hs.trans subset_union_right) hf he,
    ⟨_,h₁,subset_union_left.trans subset_union_left,.tail _ (.head _)⟩⟩

theorem attached_wing {U : Set Plane} (h : Solid (U ∪ anchor.region)) (ho : Outer 1 U) :
    Solid (U ∪ Patch.region (extra.map (Tri.map grid.read))) := by
  let T := Tri.mk (grid.read B) (grid.read A) (grid.read D)
  let Q := Tri.mk (grid.read C) (grid.read E) (grid.read F)
  have ht : T.good := rest_valid _ (by exact List.mem_cons_self)
  have hq : Q.good := rest_valid _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨R,hr,hs,he⟩ := ho
  have he' : (grid.read B,grid.read D) ∈ R.edges := by
    change (triangle.b,triangle.c) ∈ R.edges
    simpa [Tri.cap,along] using he
  have h₁ := h.glue (Solid.tri ht) hr ht (hs.trans subset_union_left)
    (Subset.refl _) he' (.tail _ (.tail _ (.head _)))
  have h₂ := h₁.glue (Solid.tri hq) anchor_good hq
    (subset_union_right.trans subset_union_left) (Subset.refl _)
    (a := grid.read E) (b := grid.read C) (.tail _ (.tail _ (.head _))) (.head _)
  have hh : Patch.region (extra.map (Tri.map grid.read)) = T.region ∪ (anchor.region ∪ Q.region) := by
    rw [extra,List.map_cons,List.map_cons,Patch.union_cons,Patch.union_cons]
    exact congrArg (fun X => T.region ∪ (anchor.region ∪ X)) (Patch.region_single Q)
  rw [hh,union_left_comm T.region,← union_assoc,← union_assoc]
  exact h₂

def backdrop (U : Set Plane) := U ∪ Patch.region rest

theorem backdrop_counts {U : Set Plane} (hu : U ⊆ triangle.region)
    (h : Solid (U ∪ anchor.region)) (ho : Outer 1 U) : Counts (backdrop U) 10 := by
  have hw : U ∪ Patch.region (extra.map (Tri.map grid.read)) ⊆ Patch.region wing := by
    rw [show Patch.region wing = triangle.region ∪ Patch.region (extra.map (Tri.map grid.read))
      from Patch.union_cons _ _]
    exact union_subset_union hu (Subset.refl _)
  obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp disjoint_wing
  have gap : Disjoint (Patch.region wing) (Patch.region others.flatten) := by
    apply disjoint_left.mpr
    rintro p hp ⟨T,hT,hq⟩
    obtain ⟨L,hL,ht⟩ := List.mem_flatten.mp hT
    exact disjoint_left.mp (h₁ _ hL) hp ⟨T,ht,hq⟩
  rw [backdrop,fixed_decomposition,Patch.union_append,← union_assoc]
  exact (attached_wing h ho).count.union (Patch.blocks_counts others valid_others h₂)
    (gap.mono hw (Subset.refl _))

theorem original_mesh : Triangulated proto 17 := by
  have h : Patch.valid (prototype.map (Tri.map grid.read)) :=
    Chart.valid_of_all grid.toChart prototype_positive
  refine ⟨_,rfl,h,separated_triangles (G := grid.toChart) (L := prototype) h ?_,rfl⟩
  decide +kernel

end Dissections.Dodecagon.Family
