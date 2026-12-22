module

public import Dissections.Motion

/-!
# Boolean certificate and proof of its geometric meaning

Only finite lists and integer arithmetic occur in the tests. Sorting is
merely used to exhibit a permutation. No property of the key is trusted.
-/

@[expose] public section
namespace Dissections

def Outline.test (d : Nat) (B : Outline Pt) : Bool :=
  B.up.all (fun e => Pt.heightLE d e.1 e.2) &&
  B.down.all (fun e => Pt.heightLE d e.1 e.2) &&
  B.edges.all (fun e => Quad.pos d (Pt.area d e.1 e.2 Pt.origin) &&
    B.verts.all (fun v => Quad.nn d (Pt.area d e.1 e.2 v))) &&
  Quad.pos d (Quad.zero.sub B.bot.y) && Quad.pos d B.top.y &&
  B.verts.all (fun p => Pt.heightLE d B.bot p && Pt.heightLE d p B.top)

theorem Outline.test_sound (C : Chart) (B : Outline Pt) (h : test C.d B = true) :
    (B.map C.read).Valid := by
  simp only [test,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  constructor
  · simp only [up,map,map_chain]
    intro _ he
    obtain ⟨e,he₀,rfl⟩ := List.mem_map.mp he
    exact C.height_le (h₁ e he₀)
  · simp only [down,map,map_chain]
    intro _ he
    obtain ⟨e,he₀,rfl⟩ := List.mem_map.mp he
    exact C.height_le (h₂ e he₀)
  · rw [map_edges,map_verts]
    intro _ he
    obtain ⟨e,he₀,rfl⟩ := List.mem_map.mp he
    refine ⟨?_, ?_⟩
    · simpa using C.area_pos (h₃ e he₀).1
    · intro _ hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      exact C.area_nn ((h₃ e he₀).2 v hv)
  · have h' := Quad.pos_val C.hd h₄
    rw [Quad.val_sub, Quad.val_zero, zero_sub, neg_pos] at h'
    have hn : 0 < (C.den : ℝ) := by exact_mod_cast C.hden
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg C.hs h') hn
  · exact C.height_pos h₅
  · rw [map_verts]
    intro _ he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact ⟨C.height_le (h₆ v hv).1,C.height_le (h₆ v hv).2⟩

def codeStep (k : Nat) (x : Int) : Nat :=
  k * 1000003 + match x with
    | .ofNat a => 2*a
    | .negSucc a => 2*a+1

def codePoint (k : Nat) (v : Pt) : Nat :=
  codeStep (codeStep (codeStep (codeStep k v.x.a) v.x.b) v.y.a) v.y.b

def codeEdge (e : Edge Pt) := codePoint (codePoint 0 e.1) e.2

def compareEdge (e f : Edge Pt) := Nat.ble (codeEdge e) (codeEdge f)

def sameEdges : List (Edge Pt) → List (Edge Pt) → Bool
  | [],[] => true
  | e::es,f::fs => e.1.eqb f.1 && e.2.eqb f.2 && sameEdges es fs
  | _,_ => false

theorem sameEdges_eq {L R : List (Edge Pt)} (h : sameEdges L R = true) : L = R := by
  induction L generalizing R with
  | nil => cases R <;> simp_all [sameEdges]
  | cons e es ih =>
    cases R with
    | nil => simp [sameEdges] at h
    | cons f fs =>
      simp only [sameEdges,Bool.and_eq_true,Pt.eqb_iff] at h
      rw [Prod.ext h.1.1 h.1.2,ih h.2]

/- A structurally recursive variant of merge sort for kernel reduction.
   Even if a fuel bound is exhausted, the result is a permutation. -/
abbrev Edges := List (Edge Pt)

def weave : Nat → Edges → Edges → Edges
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if compareEdge x y then x :: weave n xs (y :: ys)
    else y :: weave n (x :: xs) ys

theorem weave_perm (n : Nat) (xs ys : Edges) : (weave n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact .refl _
  | succ n ih =>
    cases xs with
    | nil => exact .refl _
    | cons x xs =>
      cases ys with
      | nil => simp [weave]
      | cons y ys =>
        rw [weave]
        split
        · exact (ih xs (y :: ys)).cons x
        · exact ((ih (x :: xs) ys).cons y).trans List.perm_middle.symm

def combine (n : Nat) : List Edges → List Edges
  | a :: b :: xs => weave n a b :: combine n xs
  | xs => xs

theorem combine_perm (n : Nat) (L : List Edges) :
    (combine n L).flatten.Perm L.flatten := by
  induction L using List.twoStepInduction with
  | nil => exact .refl _
  | singleton => exact .refl _
  | cons_cons a b xs ih =>
    simp only [combine,List.flatten_cons,← List.append_assoc]
    exact (weave_perm n a b).append ih

def rounds : Nat → Nat → List Edges → Edges
  | 0, _, L => L.flatten
  | r+1, n, L => rounds r (2*n) (combine n L)

theorem rounds_perm (r n : Nat) (L : List Edges) : (rounds r n L).Perm L.flatten := by
  induction r generalizing n L with
  | zero => exact .refl _
  | succ r ih => exact (ih _ _).trans (combine_perm n L)

def orderedEdges (r : Nat) (L : Edges) : Edges := rounds r 2 (L.map fun e => [e])

theorem orderedEdges_perm (r : Nat) (L : Edges) : (orderedEdges r L).Perm L := by
  have h : (L.map fun e => [e]).flatten = L := by induction L <;> simp_all
  have hp := rounds_perm r 2 (L.map fun e => [e])
  rw [h] at hp
  exact hp

def balanced (r : Nat) (es : List (Edge Pt)) : Bool :=
  sameEdges (orderedEdges r es) (orderedEdges r (es.map Prod.swap))

theorem balanced_perm {r : Nat} {es : List (Edge Pt)} (h : balanced r es = true) :
    es.Perm (es.map Prod.swap) := by
  apply (orderedEdges_perm r es).symm.trans
  rw [sameEdges_eq h]
  exact orderedEdges_perm r _

def seams (B : Outline Pt) (cells ghosts : Patch Pt) : Bool :=
  balanced 16 (cells.flatMap Tri.edges ++ B.edges.map Prod.swap ++ ghosts.flatMap Tri.edges)

theorem edgeMap (f : Pt → Plane) (A : Patch Pt) :
    (A.flatMap Tri.edges).map (Prod.map f f) = (A.map (Tri.map f)).flatMap Tri.edges := by
  rw [List.map_flatMap,List.flatMap_map]
  rfl

theorem seams_count (C : Chart) (B : Outline Pt) (cells ghosts : Patch Pt)
    (hz : ghosts.all (fun t => (Pt.area C.d t.a t.b t.c).eqb Quad.zero) = true)
    (hs : seams B cells ghosts = true) (p : Plane) :
    Outline.score p ((cells.map (Tri.map C.read)).flatMap Tri.edges) =
      (B.map C.read).count p := by
  apply seams_sound _ _ (ghosts.map (Tri.map C.read)) _ _ p
  · intro _ ht
    obtain ⟨t,ht₀,rfl⟩ := List.mem_map.mp ht
    have he := (Quad.eqb_iff _ _).mp (List.all_eq_true.mp hz t ht₀)
    simp [Tri.map,C.side_read,he]
  · have hp := (balanced_perm hs).map (Prod.map C.read C.read)
    have swap (L : List (Edge Pt)) :
        (L.map Prod.swap).map (Prod.map C.read C.read) =
          (L.map (Prod.map C.read C.read)).map Prod.swap := by
      rw [List.map_map,List.map_map]
      rfl
    rw [swap] at hp
    simp only [List.map_append, swap, edgeMap] at hp
    simp only [Outline.map_edges, List.map_append]
    exact hp

def check {k : Nat} (D m g : Nat) (h : Quad) (B : Outline Pt)
    (ms : Fin k → Move) (A ghosts : Patch Pt) : Bool :=
  let cells := allCells (fun i => (ms i).patch D A)
  decide (0 < k) && !A.isEmpty && B.test D &&
    (List.finRange k).all (fun i => (ms i).mat.check D m g h) &&
    cells.all (fun t => Quad.pos D (Pt.area D t.a t.b t.c)) &&
    ghosts.all (fun t => (Pt.area D t.a t.b t.c).eqb Quad.zero) &&
    seams B cells ghosts

def accepts {k : Nat} (G : Grid) (B : Outline Pt) (ms : Fin k → Move)
    (A ghosts : Patch Pt) : Prop := check G.d G.m G.g G.h B ms A ghosts = true

namespace accepts
variable {k : Nat} {G : Grid} {B : Outline Pt} {ms : Fin k → Move}
  {A ghosts : Patch Pt} (cert : accepts G B ms A ghosts)
include cert

theorem matrix_ok (i : Fin k) : G.ok (ms i) = true := by
  simp only [accepts,check,Bool.and_eq_true] at cert
  exact List.all_eq_true.mp cert.1.1.1.2 i (List.mem_finRange _)

theorem valid : ∀ i, Patch.valid (((ms i).patch G.d A).map (Tri.map G.out.read)) := by
  simp only [accepts,check,Bool.and_eq_true] at cert
  intro i t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  have he : u ∈ allCells (fun j => (ms j).patch G.d A) :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hu⟩
  exact G.out.area_pos (List.all_eq_true.mp cert.1.1.2 u he)

theorem tiling :
    Tiling (fun i => G.motion (ms i) (cert.matrix_ok i) ''
      Patch.region (A.map (Tri.map G.read))) (B.map G.out.read).hull := by
  have hv := cert.valid
  have h := cert
  simp only [accepts,check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hk,ha⟩,hb⟩,_⟩,_⟩,hz⟩,hs⟩ := h
  simp_rw [G.motion_patch]
  refine assembly _ (Outline.test_sound G.out B hb) (of_decide_eq_true hk) hv ?_ ?_
  · intro i
    simp [Move.patch]
    simpa using ha
  · intro p
    have hw := seams_count G.out B _ ghosts hz hs p
    rw [allCells,List.map_flatMap] at hw
    exact hw

end accepts
end Dissections
