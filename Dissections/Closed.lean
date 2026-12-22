module

public import Dissections.Attachment
public import Dissections.Decagon

/-!
# Counting the connected components of the closed prototypes

Some decagon triangles meet at a single vertex. This is enough to join
two closed pieces but not necessarily to join their interiors.
-/

@[expose] public section
namespace Dissections
open Set

def vertexChain : Patch Pt → Bool
  | [] => false
  | t :: ts => ts.isEmpty ||
    (ts.any (fun u => t.vs.any (fun x => u.vs.any (fun y => x.eqb y))) && vertexChain ts)

theorem Tri.read_mem {p : Pt} {T : Tri Pt} (G : Chart) (hp : p ∈ T.vs) :
    G.read p ∈ (T.map G.read).region := by
  rw [← Tri.hull_vs,Tri.map_vs]
  exact subset_convexHull ℝ _ (List.mem_map_of_mem hp)

theorem vertexChain_sound (G : Chart) {L : Patch Pt} (h : vertexChain L = true) :
    IsConnected (Patch.region (L.map (Tri.map G.read))) := by
  induction L with
  | nil => simp [vertexChain] at h
  | cons T L ih =>
    rw [List.map_cons,Patch.union_cons]
    have hv : Convex ℝ (T.map G.read).region := convex_convexHull ℝ _
    refine ⟨⟨_,Or.inl (T.map G.read).member_a⟩,?_⟩
    simp only [vertexChain,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,Pt.eqb_iff] at h
    rcases h with he | ⟨⟨U,hu,x,hx,_,hy,rfl⟩,hr⟩
    · have hn : L = [] := by simpa using he
      have he' : Patch.region (L.map (Tri.map G.read)) = ∅ := by ext; simp [hn,Patch.region]
      rw [he',union_empty]
      exact hv.isPreconnected
    · exact IsPreconnected.union _ (Tri.read_mem G hx)
        ⟨_,List.mem_map_of_mem hu,Tri.read_mem G hy⟩ hv.isPreconnected (ih hr).isPreconnected

theorem closed_count (G : Chart) {clusters : List (Patch Pt)}
    (hc : clusters.all vertexChain = true) (hs : separated G.d [] clusters = true) :
    (componentsOf (Patch.region (clusters.flatten.map (Tri.map G.read)))).encard =
      clusters.length := by
  have hd := separated_sound (C := G) (S := univ) (other := []) (by simp) hs
  clear hs
  induction clusters with
  | nil =>
    have he : Patch.region ([] : Patch Plane) = ∅ := by ext; simp [Patch.region]
    simp [he,componentsOf]
  | cons A L ih =>
    obtain ⟨ha,hL⟩ := List.pairwise_cons.mp hd
    simp only [List.all_cons,Bool.and_eq_true] at hc
    have h := vertexChain_sound G hc.1
    have gap : Disjoint (Patch.region (A.map (Tri.map G.read)))
        (Patch.region (L.flatten.map (Tri.map G.read))) := by
      apply disjoint_left.mpr
      rintro p hp ⟨_,hT,hq⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hT
      obtain ⟨B,hB,hu⟩ := List.mem_flatten.mp ht
      exact ha _ hB p (by simp) hp ⟨_,List.mem_map_of_mem hu,hq⟩
    obtain ⟨hu,hv⟩ := componentsOf.union (Patch.closed _) (Patch.closed _) gap
      (Subset.refl _) (Subset.refl _)
    rw [List.flatten_cons,List.map_append,Patch.union_append,hu,encard_union_eq hv,
      componentsOf.single h.isPreconnected h.nonempty,encard_singleton,ih hc.2 hL,
      List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]

theorem region_perm {G : Chart} {A B : Patch Pt} (h : A.Perm B) :
    Patch.region (A.map (Tri.map G.read)) = Patch.region (B.map (Tri.map G.read)) := by
  ext p
  simp only [Patch.region,mem_ofPred_eq,(h.map (Tri.map G.read)).mem_iff]

namespace Decagon
def clusters : List (Patch Pt) :=
  ([[19,15,0],[27,2,1],[23,13,12,11,28,6,7,5,4,3],[10,9,8],
    [25,16,24,26,20,14],[17],[29,22,18],[21],[30]] : List (List ℕ)).map
    (List.map (fun i => prototype[i]!))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
theorem closed_components : (componentsOf proto).encard = 9 := by
  have he : prototype.Perm clusters.flatten := by decide +kernel
  rw [proto,region_perm (G := grid.toChart) he]
  exact closed_count grid.toChart (clusters := clusters) (by decide +kernel) (by decide +kernel)

theorem part_closed_components (i : Fin 8) :
    (componentsOf (place i '' proto)).ncard = 9 := by
  change (componentsOf ((place i).toHomeomorph '' proto)).ncard = 9
  rw [componentsOf.image,ncard_image_of_injective _ (Set.image_injective.mpr (place i).toHomeomorph.injective),
    ncard_def,closed_components]
  rfl

end Decagon

namespace Dodecagon
open Family

theorem closed_counts : Counts proto 10 := by
  obtain ⟨h,h'⟩ := chip_anchor (b := 1) (by norm_num) le_rfl
  rw [chip_one] at h h'
  rw [refinement]
  exact backdrop_counts (Subset.refl _) h h'

theorem part_closed_components (i : Fin 16) :
    (componentsOf (place i '' proto)).ncard = 10 :=
  (Counts.image (place i).toHomeomorph closed_counts).ncard.1

theorem Family.closed_counts {t : ℝ} (ht : 0 < t) (hu : t ≤ 1 / 2) :
    Counts (shape t) 11 := by
  have h₀ : t < 1 := by linarith
  obtain ⟨h,h'⟩ := band_anchor (b := 1) (U := ∅) ht h₀ le_rfl
    (by simpa using Solid.tri anchor_good)
  rw [union_empty] at h h'
  have hsub := band_sub ht h₀
  rw [chip_one] at hsub
  have he : band t 1 = triangle.band t := by simp [band,Tri.cap,along]
  rw [he] at h h' hsub
  exact (backdrop_counts hsub h h').union
    (Counts.image mirror.toHomeomorph (Solid.tri (cap_good ht)).count) (isolated ht hu)

theorem Family.part_closed_components {t : ℝ} (ht : 0 < t) (hu : t ≤ 1 / 2) (i : Fin 16) :
    (componentsOf (place i '' shape t)).ncard = 11 :=
  (Counts.image (place i).toHomeomorph (Family.closed_counts ht hu)).ncard.1

end Dodecagon
end Dissections
