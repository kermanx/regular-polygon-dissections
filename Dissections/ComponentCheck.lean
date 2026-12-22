module

public import Dissections.Separation

/-!
# From block data to the actual connected components

Point contacts are certified by vertices of *other* copies. Each such
vertex is in the closure of that other interior, so it cannot be in ours.
-/

@[expose] public section
namespace Dissections
open Set

def outsiders {k : ℕ} (D : ℕ) (ms : Fin k → Move) (A : Patch Pt) (i : Fin k) : List Pt :=
  ((List.finRange k).filter (· != i)).flatMap fun j => ((ms j).patch D A).flatMap Tri.vs

/-- Read a short subsequence of witness points in a single pass.
Each natural number is the number of entries to skip before the next point. -/
def witnesses : List ℕ → List Pt → List Pt
  | [], _ => []
  | n :: ns, ps =>
    match ps.drop n with
    | [] => []
    | x :: xs => x :: witnesses ns xs

theorem witnesses_subset (ns : List ℕ) (ps : List Pt) : witnesses ns ps ⊆ ps := by
  induction ns generalizing ps with
  | nil => exact List.nil_subset _
  | cons n ns ih =>
    rw [witnesses]
    split
    · exact List.nil_subset _
    next x xs he =>
      intro p hp
      apply List.mem_of_mem_drop (i := n)
      rw [he]
      exact List.mem_cons.mpr ((List.mem_cons.mp hp).imp_right (fun h => ih xs h))

def checkComponentsWith (pick : List Pt → List Pt) {k : ℕ} (D : ℕ) (ms : Fin k → Move) (L : List (Patch Pt)) (i : Fin k) : Bool :=
  let W := L.map ((ms i).patch D)
  W.all linked && separated D (pick (outsiders D ms L.flatten i)) W

def checkComponents {k : ℕ} (D : ℕ) (ms : Fin k → Move) (L : List (Patch Pt)) (i : Fin k) : Bool :=
  checkComponentsWith id D ms L i

theorem blocks_count (C : Chart) (L : List (Patch Pt)) (other : List Pt)
    (hv : Patch.valid (L.flatten.map (Tri.map C.read)))
    (hout : ∀ p ∈ other, C.read p ∉ interior (Patch.region (L.flatten.map (Tri.map C.read))))
    (hl : L.all linked = true) (hs : separated C.d other L = true) :
    (innerComponents (Patch.region (L.flatten.map (Tri.map C.read)))).ncard = L.length := by
  let F (i : Fin L.length) := Patch.region ((L.get i).map (Tri.map C.read))
  have hvl (i : Fin L.length) : Patch.valid ((L.get i).map (Tri.map C.read)) := by
    intro _ ht
    obtain ⟨t,ht₀,rfl⟩ := List.mem_map.mp ht
    exact hv _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨_,L.get_mem i,ht₀⟩))
  have hl' (i : Fin L.length) := List.all_eq_true.mp hl (L.get i) (L.get_mem i)
  refine count_components _ F (fun _ => Patch.closed _) ?_
    (fun i => linked_sound (hvl i) (hl' i)) ?_ ?_
  · intro i
    apply Patch.hasInterior (hvl i)
    have hne : L.get i ≠ [] := by
      intro he
      have h := hl' i
      simp only [he,linked,Bool.false_eq_true] at h
    simpa using hne
  · intro p
    constructor
    · rintro ⟨_,ht,hp⟩
      obtain ⟨t,ht₀,rfl⟩ := List.mem_map.mp ht
      obtain ⟨A,hA,htA⟩ := List.mem_flatten.mp ht₀
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hA
      exact ⟨i,_,List.mem_map_of_mem htA,hp⟩
    · rintro ⟨i,_,ht,hp⟩
      obtain ⟨t,ht₀,rfl⟩ := List.mem_map.mp ht
      exact ⟨_,List.mem_map_of_mem (List.mem_flatten.mpr ⟨_,L.get_mem i,ht₀⟩),hp⟩
  · intro i j hij p hp hi hj
    have ha := separated_sound hout hs
    rcases lt_or_gt_of_ne hij with h|h
    · exact ha.rel_get_of_lt h p hp hi hj
    · exact ha.rel_get_of_lt h p hp hj hi

namespace accepts
variable {k : ℕ} {G : Grid} {B : Outline Pt} {ms : Fin k → Move}
  {A ghosts : Patch Pt} (cert : accepts G B ms A ghosts)
include cert

theorem outside (i : Fin k) :
    ∀ p ∈ outsiders G.d ms A i,
      G.out.read p ∉ interior (Patch.region (((ms i).patch G.d A).map (Tri.map G.out.read))) := by
  intro p hp
  obtain ⟨j,hj,hp'⟩ := List.mem_flatMap.mp hp
  obtain ⟨t,ht,hp₀⟩ := List.mem_flatMap.mp hp'
  have hne : i ≠ j := Ne.symm (by simpa using (List.mem_filter.mp hj).2)
  have hr : G.out.read p ∈ Patch.region (((ms j).patch G.d A).map (Tri.map G.out.read)) := by
    refine ⟨_,List.mem_map_of_mem ht,?_⟩
    rw [← Tri.hull_vs, Tri.map_vs]
    exact subset_convexHull ℝ _ (List.mem_map_of_mem hp₀)
  have h := cert.tiling.separate hne
  simp_rw [G.motion_patch] at h
  have hh := Patch.dense (cert.valid j) hr
  let F (r : Fin k) := Patch.region (((ms r).patch G.d A).map (Tri.map G.out.read))
  have hsub : interior (F j) ⊆ (interior (F i))ᶜ := fun _ hq => disjoint_left.mp h.symm hq
  exact closure_minimal hsub isOpen_interior.isClosed_compl hh

end accepts

theorem accepts.componentsWith {k : ℕ} {G : Grid} {B : Outline Pt} {ms : Fin k → Move}
    {L : List (Patch Pt)} {ghosts : Patch Pt}
    (cert : accepts G B ms L.flatten ghosts) (i : Fin k)
    (pick : List Pt → List Pt) (hs : ∀ ps, pick ps ⊆ ps)
    (h : checkComponentsWith pick G.d ms L i = true) :
    (innerComponents (Patch.region (L.flatten.map (Tri.map G.read)))).ncard = L.length := by
  rw [← innerComponents_ncard (G.motion (ms i) (cert.matrix_ok i)).toHomeomorph]
  change (innerComponents (G.motion (ms i) (cert.matrix_ok i) '' _)).ncard = _
  rw [G.motion_patch]
  simp only [checkComponentsWith,Bool.and_eq_true] at h
  have he : (L.map ((ms i).patch G.d)).flatten = (ms i).patch G.d L.flatten := by
    unfold Move.patch
    rw [List.map_flatten]
  have hc := blocks_count G.out (L.map ((ms i).patch G.d)) (pick (outsiders G.d ms L.flatten i))
    (by rw [he]; exact cert.valid i)
    (by rw [he]; exact fun p hp => cert.outside i p (hs _ hp)) h.1 h.2
  rw [List.length_map,he] at hc
  exact hc

theorem accepts.components {k : ℕ} {G : Grid} {B : Outline Pt} {ms : Fin k → Move}
    {L : List (Patch Pt)} {ghosts : Patch Pt}
    (cert : accepts G B ms L.flatten ghosts) (i : Fin k)
    (h : checkComponents G.d ms L i = true) :
    (innerComponents (Patch.region (L.flatten.map (Tri.map G.read)))).ncard = L.length := by
  exact accepts.componentsWith (L := L) cert i id (fun _ _ h => h) h

end Dissections
