module

public import Dissections.Closed
public import Mathlib.Analysis.Convex.PathConnected

/-! # From a vertex attachment order to a path connected assembly -/

@[expose] public section
noncomputable section
namespace Dissections
open Set

/-- A chain of convex triangles that joins at vertices is path connected.
No positive-width passage at a vertex is required. -/
theorem vertexChain_path (G : Chart) {L : Patch Pt} (h : vertexChain L = true) :
    IsPathConnected (Patch.region (L.map (Tri.map G.read))) := by
  induction L with
  | nil => simp [vertexChain] at h
  | cons T L ih =>
    rw [List.map_cons,Patch.union_cons]
    have hv : Convex ℝ (T.map G.read).region := convex_convexHull ℝ _
    have hT := hv.isPathConnected ⟨_,(T.map G.read).member_a⟩
    simp only [vertexChain,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,Pt.eqb_iff] at h
    rcases h with he | ⟨⟨U,hu,x,hx,_,hy,rfl⟩,hr⟩
    · have hn : L = [] := by simpa using he
      have he' : Patch.region (L.map (Tri.map G.read)) = ∅ := by ext; simp [hn,Patch.region]
      rw [he',union_empty]
      exact hT
    · exact hT.union (ih hr) ⟨_,Tri.read_mem G hx,_,List.mem_map_of_mem hu,Tri.read_mem G hy⟩

theorem accepts.triangulated {k : ℕ} {G : Grid} {B : Outline Pt} {ms : Fin k → Move}
    {A ghosts : Patch Pt} (cert : accepts G B ms A ghosts) (i : Fin k) :
    Triangulated (G.motion (ms i) (cert.matrix_ok i) ''
      Patch.region (A.map (Tri.map G.read))) A.length := by
  refine ⟨_,?_,cert.valid i,?_,Grid.motion_patch _ _ _ _⟩
  · rw [List.length_map,Move.patch,List.length_map]
  · exact (List.pairwise_flatMap.mp cert.all_triangles).1 i (List.mem_finRange i)

theorem one_closed_component {S : Set Plane} (h : IsPathConnected S) :
    (componentsOf S).ncard = 1 := by
  rw [componentsOf.single h.isConnected.isPreconnected h.isConnected.nonempty,ncard_singleton]

end Dissections
