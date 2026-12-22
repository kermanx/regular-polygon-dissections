module

public import Dissections.Links

/-!
# Finite separation test with certified point contacts

We use a closed half-plane for one triangle and an open half-plane,
possibly with one boundary point added, for the other. Every allowed
exception is known to lie on another copy, hence outside the interior.
-/

@[expose] public section
namespace Dissections
open Set

def Tri.vs {α : Type} (t : Tri α) := [t.a,t.b,t.c]

theorem Tri.hull_vs (t : Tri Plane) :
    convexHull ℝ {p | p ∈ t.vs} = t.region := Tri.hull_vertices t

theorem Tri.map_vs {α β : Type} (f : α → β) (t : Tri α) :
    (t.map f).vs = t.vs.map f := rfl

def halfPlus (a b o : Plane) (S : Set Plane) : Set Plane :=
  {p | 0 < side a b p ∨ (p = o ∧ 0 ≤ side a b p ∧ p ∉ interior S)}

theorem halfPlus_convex (a b o : Plane) (S : Set Plane) :
    Convex ℝ (halfPlus a b o S) := by
  apply convex_iff_pairwise_pos.mpr
  intro p hp q hq hne s t hs ht hst
  left
  rw [side_combo _ _ _ _ hst]
  rcases hp with hp|⟨rfl,hp,_⟩ <;> rcases hq with hq|⟨hqo,hq,_⟩
  · exact add_pos (mul_pos hs hp) (mul_pos ht hq)
  · exact add_pos_of_pos_of_nonneg (mul_pos hs hp) (mul_nonneg ht.le hq)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hp) (mul_pos ht hq)
  · exact False.elim (hne hqo.symm)

def separateAlong (D : ℕ) (other : List Pt) (T U : Tri Pt) (e : Edge Pt) : Bool :=
  T.vs.all (fun p => Quad.nn D (Pt.area D e.1 e.2 p)) &&
    U.vs.any fun o => U.vs.all fun p =>
      Quad.pos D (Pt.area D e.2 e.1 p) ||
        (p.eqb o && Quad.nn D (Pt.area D e.2 e.1 p) && other.any (p.eqb ·))

/-- A support through a vertex parallel to the opposite side also
separates sectors that are exact opposites at their common tip. -/
def tipEdge (a b c : Pt) : Edge Pt := (a,a.sub (c.sub b))

def splitEdges (T : Tri Pt) : List (Edge Pt) :=
  T.edges ++ [(Pt.origin,pt 1 0 0 0),(pt 1 0 0 0,Pt.origin),
    tipEdge T.a T.b T.c,tipEdge T.b T.c T.a,tipEdge T.c T.a T.b]

def apart (D : ℕ) (other : List Pt) (T U : Tri Pt) : Bool :=
  (splitEdges T).any (separateAlong D other T U) ||
    (splitEdges U).any (separateAlong D other U T)

/- Quickly cull pairs of blocks with disjoint coordinate projections.
The candidate maximum is untrusted. Both sides of the gap are checked. -/
def limitAt (D : ℕ) (f : Pt → Quad) (A : Patch Pt) : Quad :=
  match A.flatMap Tri.vs with
  | [] => Quad.zero
  | p :: ps => ps.foldl (fun a q => if Quad.pos D ((f q).sub a) then f q else a) (f p)

def axisBefore (D : ℕ) (f : Pt → Quad) (A B : Patch Pt) : Bool :=
  let c := limitAt D f A
  (B.flatMap Tri.vs).all (fun p => Quad.pos D ((f p).sub c)) &&
    (A.flatMap Tri.vs).all (fun p => Quad.nn D (c.sub (f p)))

def axesApart (D : ℕ) (A B : Patch Pt) : Bool :=
  axisBefore D Pt.x A B || axisBefore D Pt.x B A ||
  axisBefore D Pt.y A B || axisBefore D Pt.y B A

theorem patch_hull_bound {C : Chart} {A : Patch Pt} {U : Set Plane} (hu : Convex ℝ U)
    (h : ∀ p ∈ A.flatMap Tri.vs, C.read p ∈ U) :
    Patch.region (A.map (Tri.map C.read)) ⊆ U := by
  rintro x ⟨t,ht,hx⟩
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp ht
  rw [← Tri.hull_vs,Tri.map_vs] at hx
  refine convexHull_min ?_ hu hx
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact h _ (List.mem_flatMap.mpr ⟨T,hT,hp⟩)

theorem axisBefore_sound {C : Chart} {f : Pt → Quad} {A B : Patch Pt} (i : Fin 2)
    {r : ℝ} (hr : 0 < r) (hf : ∀ p, C.read p i = r * (f p).val C.d)
    (h : axisBefore C.d f A B = true) :
    Disjoint (Patch.region (A.map (Tri.map C.read))) (Patch.region (B.map (Tri.map C.read))) := by
  let c := limitAt C.d f A
  let d := r * c.val C.d
  obtain ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp h
  have hA : Patch.region (A.map (Tri.map C.read)) ⊆ {p | p i ≤ d} := by
    apply patch_hull_bound
    · intro p hp q hq s t hs ht hst
      change (s • p + t • q) i ≤ d
      rw [add_f,smul_f,smul_f]
      calc
        _ ≤ s*d + t*d := add_le_add (mul_le_mul_of_nonneg_left hp hs) (mul_le_mul_of_nonneg_left hq ht)
        _ = d := by rw [← add_mul,hst,one_mul]
    · intro p hp
      have h₀ := Quad.nn_val C.hd (List.all_eq_true.mp ha p hp)
      rw [Quad.val_sub,sub_nonneg] at h₀
      exact (hf p).trans_le (mul_le_mul_of_nonneg_left h₀ hr.le)
  have hB : Patch.region (B.map (Tri.map C.read)) ⊆ {p | d < p i} := by
    apply patch_hull_bound
    · apply convex_iff_pairwise_pos.mpr
      intro p hp q hq _ s t hs ht hst
      change d < (s • p + t • q) i
      rw [add_f,smul_f,smul_f]
      calc
        d = s*d + t*d := by rw [← add_mul,hst,one_mul]
        _ < _ := add_lt_add (mul_lt_mul_of_pos_left hp hs) (mul_lt_mul_of_pos_left hq ht)
    · intro p hp
      have h₀ := Quad.pos_val C.hd (List.all_eq_true.mp hb p hp)
      rw [Quad.val_sub,sub_pos] at h₀
      exact (mul_lt_mul_of_pos_left h₀ hr).trans_eq (hf p).symm
  exact disjoint_left.mpr fun p ha hb => not_lt_of_ge (show p i ≤ d from hA ha) (hB hb)

theorem axesApart_sound (C : Chart) {A B : Patch Pt} (h : axesApart C.d A B = true) :
    Disjoint (Patch.region (A.map (Tri.map C.read))) (Patch.region (B.map (Tri.map C.read))) := by
  have hn : 0 < (C.den : ℝ) := by exact_mod_cast C.hden
  have hx (p : Pt) : C.read p 0 = (1 / C.den : ℝ) * p.x.val C.d := by
    simp [Chart.read]; ring
  have hy (p : Pt) : C.read p 1 = (C.s / C.den : ℝ) * p.y.val C.d := by
    simp [Chart.read]; ring
  simp only [axesApart,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h
  · exact axisBefore_sound 0 (one_div_pos.mpr hn) hx h
  · exact (axisBefore_sound (C := C) 0 (one_div_pos.mpr hn) hx h).symm
  · exact axisBefore_sound 1 (div_pos C.hs hn) hy h
  · exact (axisBefore_sound (C := C) 1 (div_pos C.hs hn) hy h).symm

def blockApart (D : ℕ) (other : List Pt) (A B : Patch Pt) : Bool :=
  axesApart D A B || A.all fun T => B.all fun U => apart D other T U

def separated (D : ℕ) (other : List Pt) : List (Patch Pt) → Bool
  | [] => true
  | a :: rest => rest.all (blockApart D other a) && separated D other rest

section
variable {C : Chart} {other : List Pt} {S : Set Plane}
  (hother : ∀ p ∈ other, C.read p ∉ interior S)

include hother

theorem separateAlong_sound {T U : Tri Pt} {e : Edge Pt}
    (he : separateAlong C.d other T U e = true) :
    ∀ p ∈ interior S, p ∈ (T.map C.read).region → p ∉ (U.map C.read).region := by
  simp only [separateAlong,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.any_eq_true,Pt.eqb_iff] at he
  obtain ⟨ht,o,_,hu⟩ := he
  intro p hp hT hU
  rw [← Tri.hull_vs,Tri.map_vs] at hT hU
  have hh : 0 ≤ side (C.read e.1) (C.read e.2) p := by
    refine side_hull _ _ ?_ p hT
    intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact C.area_nn (ht x hx)
  have h : p ∈ halfPlus (C.read e.2) (C.read e.1) (C.read o) S := by
    refine convexHull_min ?_ (halfPlus_convex _ _ _ _) hU
    intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    rcases hu x hx with hv|⟨⟨hxo,hv⟩,y,hy,hxy⟩
    · exact .inl (C.area_pos hv)
    · exact .inr ⟨congrArg C.read hxo,C.area_nn hv,hother x (hxy.symm ▸ hy)⟩
  rcases h with h|h
  · rw [side_flip] at h; linarith
  · exact h.2.2 hp

theorem apart_sound {T U : Tri Pt}
    (h : apart C.d other T U = true) :
    ∀ p ∈ interior S, p ∈ (T.map C.read).region → p ∉ (U.map C.read).region := by
  simp only [apart,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨e,_,he⟩ | ⟨e,_,he⟩
  · exact separateAlong_sound hother he
  · exact fun p hp ht hu => separateAlong_sound hother he p hp hu ht

theorem blockApart_sound {A B : Patch Pt}
    (h : blockApart C.d other A B = true) :
    ∀ p ∈ interior S, p ∈ Patch.region (A.map (Tri.map C.read)) →
      p ∉ Patch.region (B.map (Tri.map C.read)) := by
  rcases Bool.or_eq_true_iff.mp h with hg|h
  · exact fun _ _ ha => disjoint_left.mp (axesApart_sound C hg) ha
  simp only [List.all_eq_true] at h
  rintro p hp ⟨_,ht,ht'⟩ ⟨_,hu,hu'⟩
  obtain ⟨t,ht₀,rfl⟩ := List.mem_map.mp ht
  obtain ⟨u,hu₀,rfl⟩ := List.mem_map.mp hu
  exact apart_sound hother (h t ht₀ u hu₀) p hp ht' hu'

theorem separated_sound {L : List (Patch Pt)}
    (h : separated C.d other L = true) :
    L.Pairwise (fun A B => ∀ p ∈ interior S, p ∈ Patch.region (A.map (Tri.map C.read)) →
      p ∉ Patch.region (B.map (Tri.map C.read))) := by
  induction L with
  | nil => exact .nil
  | cons a l ih =>
    simp only [separated,Bool.and_eq_true,List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun b hb => blockApart_sound hother (h.1 b hb),ih h.2⟩

end

end Dissections
