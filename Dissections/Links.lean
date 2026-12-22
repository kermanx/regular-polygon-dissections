module

public import Dissections.Components

/-!
# Joining triangles across nontrivial edges

The midpoint has a whole neighborhood in the union. The triangles need
not form a convex pair. Meeting at one point never counts as a link.
-/

@[expose] public section
namespace Dissections
open Set

def share (T U : Tri Pt) : Bool :=
  T.edges.any fun e => U.edges.any fun f => e.1.eqb f.2 && e.2.eqb f.1

def linked : Patch Pt → Bool
  | [] => false
  | t :: ts => ts.isEmpty || (ts.any (share t) && linked ts)

theorem Tri.at_edge {T : Tri Plane} {a b : Plane} (h : T.good)
    (he : (a,b) ∈ T.edges) :
    ∃ c, 0 < side a b c ∧ T.region = (Tri.mk a b c).region := by
  rcases T with ⟨x,y,z⟩
  simp only [Tri.edges,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at he
  unfold good at h
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,h,rfl⟩
  · refine ⟨x,?_,?_⟩
    · rw [← side_cycle]; exact h
    · unfold region; congr 1; ext; simp; tauto
  · refine ⟨y,?_,?_⟩
    · rw [side_cycle]; exact h
    · unfold region; congr 1; ext; simp; tauto

theorem half_patch (a b c : Plane) (h : 0 < side a b c) :
    ∃ U : Set Plane, IsOpen U ∧ (1/2:ℝ) • (a+b) ∈ U ∧
      ∀ p ∈ U, 0 ≤ side a b p → p ∈ (Tri.mk a b c).region := by
  refine ⟨{p | 0 < side b c p} ∩ {p | 0 < side c a p},
    (isOpen_lt continuous_const (side_cont _ _)).inter
    (isOpen_lt continuous_const (side_cont _ _)), ?_, ?_⟩
  · simp only [mem_inter_iff,mem_ofPred_eq,side,add_f,smul_f]
    unfold side at h
    constructor <;> linarith only [h]
  · intro p hp hab
    exact Tri.mem_of_sides (T := ⟨a,b,c⟩) h (le_of_lt hp.1) (le_of_lt hp.2) hab

theorem midpoint_link {T U : Tri Plane} {a b : Plane} (ht : T.good) (hu : U.good)
    (he : (a,b) ∈ T.edges) (hf : (b,a) ∈ U.edges) :
    ∃ p, p ∈ T.region ∧ p ∈ U.region ∧ p ∈ interior (T.region ∪ U.region) := by
  obtain ⟨c,hc,heq⟩ := Tri.at_edge ht he
  obtain ⟨d,hd,hde⟩ := Tri.at_edge hu hf
  rw [heq,hde]
  obtain ⟨V,hV,hm,hv⟩ := half_patch a b c hc
  obtain ⟨W,hW,hn,hw⟩ := half_patch b a d hd
  rw [add_comm b a] at hn
  have hz : side a b ((1/2:ℝ) • (a+b)) = 0 := by simp only [side,add_f,smul_f]; ring
  refine ⟨_,hv _ hm hz.ge,hw _ hn (by rw [side_flip,hz,neg_zero]),?_⟩
  refine interior_maximal ?_ (hV.inter hW) ⟨hm,hn⟩
  rintro p ⟨hp,hp'⟩
  rcases le_total 0 (side a b p) with h|h
  · exact .inl (hv _ hp h)
  · exact .inr (hw _ hp' (by rw [side_flip]; exact neg_nonneg.mpr h))

theorem share_link {t u : Tri Pt} {C : Chart}
    (ht : (t.map C.read).good) (hu : (u.map C.read).good)
    (h : share t u = true) :
    ∃ p, p ∈ (t.map C.read).region ∧ p ∈ (u.map C.read).region ∧
      p ∈ interior ((t.map C.read).region ∪ (u.map C.read).region) := by
  simp only [share,List.any_eq_true,Bool.and_eq_true,Pt.eqb_iff] at h
  obtain ⟨⟨a,b⟩,he,⟨c,d⟩,hf,rfl,rfl⟩ := h
  have map_mem {x y : Pt} {w : Tri Pt} (h : (x,y) ∈ w.edges) :
      (C.read x,C.read y) ∈ (w.map C.read).edges := by
    have hm : (w.map C.read).edges = w.edges.map (Prod.map C.read C.read) := rfl
    rw [hm]; exact List.mem_map_of_mem (f := Prod.map C.read C.read) h
  exact midpoint_link ht hu (map_mem he) (map_mem hf)

theorem linked_sound {C : Chart} {A : Patch Pt}
    (hv : Patch.valid (A.map (Tri.map C.read))) (hl : linked A = true) :
    IsPreconnected (interior (Patch.region (A.map (Tri.map C.read)))) := by
  induction A with
  | nil => simp [linked] at hl
  | cons t ts ih =>
    let T := t.map C.read
    let U := ts.map (Tri.map C.read)
    have ht : T.good := hv T List.mem_cons_self
    have hv' : Patch.valid U := fun u hu => hv u (List.mem_cons_of_mem _ hu)
    have eq : Patch.region ((t :: ts).map (Tri.map C.read)) = T.region ∪ Patch.region U := by
      ext p; simp [Patch.region,U,T]
    rw [eq]
    have hc : Convex ℝ T.region := convex_convexHull ℝ _
    simp only [linked,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true] at hl
    rcases hl with he | ⟨⟨u,hu,hs⟩,hr⟩
    · have hnil : ts = [] := by simpa using he
      subst ts
      have hh : Patch.region U = ∅ := by ext; simp [Patch.region,U]
      rw [hh,union_empty]
      exact hc.interior.isPreconnected
    · have hu' : u.map C.read ∈ U := List.mem_map_of_mem hu
      obtain ⟨p,hp,hp',hm⟩ := share_link ht (hv' _ hu') hs
      apply glue_interiors _ (Patch.dense hv') hc.interior.isPreconnected (ih hv' hr)
        hp ⟨_,hu',hp'⟩
      · have hh : (u.map C.read).region ⊆ Patch.region U := fun _ h => ⟨_,hu',h⟩
        exact interior_mono (union_subset_union (Subset.refl _) hh) hm
      · rw [hc.closure_interior_eq_closure_of_nonempty_interior (Tri.hasInterior ht)]
        exact subset_closure

end Dissections
