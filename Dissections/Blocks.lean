module

public import Dissections.Family

/-!
# Connected blocks with triangle coordinates depending on a parameter

For a chain it suffices to exhibit the common edges in order. Disjoint
closed blocks then determine all connected components of the interior.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set

namespace Patch

structure ConnectedBlock (A : Patch Plane) : Prop where
  valid : Patch.valid A
  nonempty : A ≠ []
  connected : IsPreconnected (interior (Patch.region A))

theorem region_single (T : Tri Plane) : region [T] = T.region := by
  ext p; simp [region]

theorem ConnectedBlock.single {T : Tri Plane} (h : T.good) : ConnectedBlock [T] := by
  refine ⟨by simpa [Patch.valid],by simp,?_⟩
  rw [region_single]
  exact (convex_convexHull ℝ _).interior.isPreconnected

theorem ConnectedBlock.grow {T U : Tri Plane} {L : Patch Plane} {a b : Plane}
    (h : ConnectedBlock (U :: L)) (ht : T.good)
    (e : (a,b) ∈ T.edges) (f : (b,a) ∈ U.edges) : ConnectedBlock (T :: U :: L) := by
  have hv : Patch.valid (T :: U :: L) := by
    intro M hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ht
    · exact h.valid _ hm
  refine ⟨hv,by simp,?_⟩
  obtain ⟨p,hp,hp',hi⟩ := midpoint_link ht (h.valid U List.mem_cons_self) e f
  have sub : U.region ⊆ region (U :: L) := fun _ hx => ⟨U,List.mem_cons_self,hx⟩
  have cv : Convex ℝ T.region := convex_convexHull ℝ _
  rw [union_cons]
  apply glue_interiors _ (dense h.valid) cv.interior.isPreconnected h.connected
    hp (sub hp') (interior_mono (union_subset_union (Subset.refl _) sub) hi)
  exact extend_closed ht isClosed_closure subset_closure

theorem subset_flatten {A : Patch Plane} {L : List (Patch Plane)} (ha : A ∈ L) :
    region A ⊆ region L.flatten := by
  rintro p ⟨T,ht,hp⟩
  exact ⟨T,List.mem_flatten.mpr ⟨A,ha,ht⟩,hp⟩

theorem count_disjoint (L : List (Patch Plane))
    (hc : ∀ A ∈ L, ConnectedBlock A)
    (hd : L.Pairwise (fun A B => Disjoint (region A) (region B))) :
    (innerComponents (region L.flatten)).ncard = L.length := by
  let W := fun i => region (L.get i)
  have h (i) := hc _ (L.get_mem i)
  refine count_components _ W (fun _ => closed _)
    (fun i => hasInterior (h i).valid (h i).nonempty) (fun i => (h i).connected) ?_ ?_
  · intro p
    constructor
    · rintro ⟨T,ht,hp⟩
      obtain ⟨A,ha,hT⟩ := List.mem_flatten.mp ht
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨i,T,hT,hp⟩
    · rintro ⟨i,hp⟩
      exact subset_flatten (L.get_mem i) hp
  · intro i j hij p _
    have h' := List.pairwise_iff_get.mp hd
    rcases lt_or_gt_of_ne hij with hl|hl
    · exact fun hx => disjoint_left.mp (h' _ _ hl) hx
    · exact fun hx => disjoint_left.mp (h' _ _ hl).symm hx

end Patch

namespace Dodecagon.Family

def otherBlocks : List (Patch Pt) := blocks.take 3 ++ blocks.drop 4
def others := otherBlocks.map (List.map (Tri.map grid.read))
def wing := (seed :: extra).map (Tri.map grid.read)

theorem fixed_decomposition : rest = extra.map (Tri.map grid.read) ++ others.flatten := by
  rw [others,← List.map_flatten]
  rfl

theorem valid_others : ∀ L ∈ others, Patch.ConnectedBlock L := by
  have h : otherBlocks.all linked = true := by decide +kernel
  intro L hL
  have hv : Patch.valid L := by
    intro T ht
    apply rest_valid
    rw [fixed_decomposition]
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨L,hL,ht⟩)
  obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hL
  have hl := List.all_eq_true.mp h Q hQ
  refine ⟨hv,?_,linked_sound hv hl⟩
  intro he
  have hnil : Q = [] := by simpa using he
  simp [hnil,linked] at hl

theorem disjoint_wing : (wing :: others).Pairwise (fun A B =>
    Disjoint (Patch.region A) (Patch.region B)) := by
  have h : separated 3 [] ((seed :: extra) :: otherBlocks) = true := by decide +kernel
  have hh := separated_sound (C := grid.toChart) (S := univ)
    (other := []) (L := (seed :: extra) :: otherBlocks) (by simp) h
  change (((seed :: extra) :: otherBlocks).map (List.map (Tri.map grid.read))).Pairwise _
  apply List.pairwise_map.mpr
  exact hh.imp fun h => disjoint_left.mpr fun p => h p (by simp)

/-- A one-edge refinement for the connectivity proof only. -/
def bridge (t : ℝ) : Patch Plane :=
  let q := along (grid.read C) (grid.read D) t
  [⟨grid.read C,grid.read E,grid.read F⟩,
   ⟨grid.read C,q,grid.read E⟩, ⟨q,grid.read D,grid.read E⟩,
   triangle.band₂ t, triangle.band₁ t, ⟨grid.read B,grid.read A,grid.read D⟩]

theorem bridge_data {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    Patch.ConnectedBlock (bridge t) ∧
      Patch.region (bridge t) = triangle.band t ∪ Patch.region (extra.map (Tri.map grid.read)) := by
  let a := grid.read A
  let b := grid.read B
  let c := grid.read C
  let d := grid.read D
  let e := grid.read E
  let f := grid.read F
  let p := along c b t
  let q := along c d t
  have h₁ : (Tri.mk b a d).good := rest_valid _ (by exact List.mem_cons_self)
  have h₂ : (Tri.mk c d e).good := rest_valid _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h₃ : (Tri.mk c e f).good := rest_valid _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨_,hP,hQ,_⟩ := Tri.cut triangle_good ht hu
  obtain ⟨hq,hd,he,_⟩ := cut_once h₂ ht hu
  constructor
  · have w₀ := Patch.ConnectedBlock.single h₁
    have w₁ := w₀.grow (a := b) (b := d) hP (by exact .tail _ (.head _)) (by exact .tail _ (.tail _ (.head _)))
    have w₂ := w₁.grow (a := p) (b := d) hQ (by exact .tail _ (.tail _ (.head _))) (by exact .tail _ (.tail _ (.head _)))
    have w₃ := w₂.grow (a := q) (b := d) hd (by exact (.head _)) (by exact (.head _))
    have w₄ := w₃.grow (a := q) (b := e) hq (by exact .tail _ (.head _)) (by exact .tail _ (.tail _ (.head _)))
    exact w₄.grow (a := c) (b := e) h₃ (by exact (.head _)) (by exact .tail _ (.tail _ (.head _)))
  · simp only [bridge,extra,List.map_cons,List.map_nil,Patch.union_cons]
    unfold c d e at he
    simp only [Tri.map,Tri.band,he]
    ext x
    simp only [mem_union]
    tauto


/-- The nine untouched blocks, the shortened block, and the reflected triangle. -/
theorem components {t : ℝ} (ht : 0 < t) (hu : t ≤ 1 / 2) :
    (innerComponents (shape t)).ncard = 11 := by
  let Z := ((triangle.cap t).map mirror).swap
  have hz : Patch.region [Z] = mirror '' chip t := by
    unfold Z
    rw [Patch.region_single,Tri.swap_region,← Tri.image_region]; rfl
  have h₀ : t < 1 := by linarith
  obtain ⟨hc,hb⟩ := bridge_data ht h₀
  have sub : Patch.region (bridge t) ⊆ Patch.region wing := by
    have he : Patch.region wing = triangle.region ∪ Patch.region (extra.map (Tri.map grid.read)) :=
      Patch.union_cons _ _
    rw [he,hb,(Tri.cut triangle_good ht h₀).2.2.2.1]
    exact union_subset_union subset_union_left (Subset.refl _)
  let Y := bridge t :: others
  have hy : Patch.region Y.flatten = remainder t := by
    unfold Y
    rw [List.flatten_cons,Patch.union_append,hb,
        remainder,fixed_decomposition,Patch.union_append,union_assoc]
  have hs : Patch.region (Z :: Y.flatten) = shape t := by
    rw [Patch.union_cons,hy,shape,union_comm,← hz,Patch.region_single]
  let L := [Z] :: Y
  have hel : Patch.region L.flatten = shape t := hs
  rw [← hel, show (11 : ℕ) = L.length by rfl]
  apply Patch.count_disjoint
  · intro S hS
    change S ∈ [Z] :: bridge t :: others at hS
    simp only [List.mem_cons] at hS
    rcases hS with rfl|rfl|hm
    · exact Patch.ConnectedBlock.single (mirror_good (Tri.cut triangle_good ht h₀).1)
    · exact hc
    · exact valid_others _ hm
  · apply List.pairwise_cons.mpr
    constructor
    · intro K hK
      rw [hz]
      have hsub : Patch.region K ⊆ remainder t := hy ▸ Patch.subset_flatten (L := Y) hK
      exact (isolated ht hu).symm.mono (Subset.refl _) hsub
    · obtain ⟨h,h'⟩ := List.pairwise_cons.mp disjoint_wing
      exact List.pairwise_cons.mpr ⟨fun S hS => (h _ hS).mono sub (Subset.refl _),h'⟩

theorem part_components {t : ℝ} (ht : 0 < t) (hu : t ≤ 1 / 2) (i : Fin 16) :
    (innerComponents (place i '' shape t)).ncard = 11 :=
  (innerComponents_ncard (place i).toHomeomorph _).trans (components ht hu)

end Dodecagon.Family
end Dissections
