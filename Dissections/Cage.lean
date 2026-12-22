module

public import Dissections.Frame
public import Dissections.Twin
public import Dissections.Room

/-! # The common four-point frame of the connected dodecagon solutions -/

@[expose] public section
namespace Dissections.DodecagonPath.Cage
open Set Metric Dodecagon.Family
open Dodecagon (grid)
open Dodecagon.Family.Frame (corners inside fine_sq)

def a := pt (-6) (-10) 6 (-2)
def b := pt 24 (-4) 0 4
def c := pt 0 8 12 4
def d := pt 0 0 24 0

def old := prototype.flatMap corners
def codes := old.map scale4 ++ corners halfCode

def rim := [a,pt (-6) (-6) 6 (-6),pt 54 (-30) 30 (-18),pt 6 6 (-6) 6,
  b,pt 6 6 42 (-18),c,pt 12 0 0 12,d,pt (-6) 0 12 6,pt 54 (-42) (-18) 18].map scale4

def fan : List (Tri Pt) :=
  (rim.tail.zip rim.tail.tail).map fun e => ⟨scale4 a,e.1,e.2⟩

theorem fan_valid : ∀ T ∈ fan, T.a ∈ rim ∧ T.b ∈ rim ∧ T.c ∈ rim ∧
    Quad.pos 3 (Pt.area 3 T.a T.b T.c) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
theorem cover : codes.all (fun p => fan.any (inside p)) = true := by
  decide +kernel


def pairTest (p q : Pt) : Bool :=
  (p.eqb (scale4 a) && (q.eqb (scale4 b) || q.eqb (scale4 c))) ||
  (q.eqb (scale4 a) && (p.eqb (scale4 b) || p.eqb (scale4 c))) ||
  Quad.pos 3 ((sq (scale4 a) (scale4 b)).sub (sq p q))

def diff (p : Pt) := (sq p (scale4 b)).sub (sq p (scale4 c))

set_option maxHeartbeats 5000000 in
theorem pairs : rim.all (fun p => rim.all (pairTest p)) = true := by
  decide +kernel

theorem floorTest : rim.all (fun p => Quad.pos 3 ((diff p).add (Quad.ofInt 4608))) = true := by
  decide +kernel

theorem topTest : Quad.pos 3 ((diff (scale4 d)).sub (Quad.ofInt 4608)) = true := by
  decide +kernel

noncomputable section

def points : Set Plane := fine.read '' {p | p ∈ rim}

theorem contains (p : Pt) (hp : p ∈ codes) : fine.read p ∈ convexHull ℝ points := by
  have h (q : Pt) (hq : q ∈ rim) : fine.read q ∈ convexHull ℝ points :=
    subset_convexHull ℝ points ⟨q,hq,rfl⟩
  obtain ⟨T,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover p hp)
  obtain ⟨ha,hb,hc,hg⟩ := fan_valid T ht
  have valid : (T.map fine.read).good := fine.area_pos hg
  simp only [inside,Bool.and_eq_true] at he
  exact Tri.hull_sub (convex_convexHull ℝ points) (h _ ha) (h _ hb) (h _ hc)
    (Tri.mem_of_sides valid (fine.area_nn he.1.2) (fine.area_nn he.2) (fine.area_nn he.1.1))


theorem contrast_eq (p : Pt) :
    contrast (grid.read b) (grid.read c) (fine.read p) = (diff p).val 3 / 9216 := by
  rw [contrast,← read_fine b,← read_fine c,fine_sq,fine_sq,diff,Quad.val_sub,sub_div]

theorem fixed : Twin points (grid.read a) (grid.read b) (grid.read c) (grid.read d) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    have he := List.all_eq_true.mp (List.all_eq_true.mp pairs p hp) q hq
    simp only [pairTest,Bool.or_eq_true,Bool.and_eq_true,Pt.eqb_iff] at he
    rcases he with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩)|h
    · exact Or.inl (Or.inl ⟨read_fine a,Or.inl (read_fine b)⟩)
    · exact Or.inl (Or.inl ⟨read_fine a,Or.inr (read_fine c)⟩)
    · exact Or.inl (Or.inr ⟨read_fine a,Or.inl (read_fine b)⟩)
    · exact Or.inl (Or.inr ⟨read_fine a,Or.inr (read_fine c)⟩)
    have hh := Quad.pos_val (by decide : 0 < 3) h
    rw [Quad.val_sub,sub_pos] at hh
    right
    rw [← read_fine a,← read_fine b,fine_sq,fine_sq]
    exact div_lt_div_of_pos_right hh (by norm_num)
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [distance_sq,distance_sq,show sq a b = sq a c by decide +kernel]
  · rintro _ ⟨p,hp,rfl⟩
    have h := Quad.pos_val (by decide : 0 < 3) (List.all_eq_true.mp floorTest p hp)
    rw [Quad.val_add,Quad.val_ofInt] at h
    rw [contrast_eq]
    norm_num at h
    linarith
  · have h := Quad.pos_val (by decide : 0 < 3) topTest
    rw [Quad.val_sub,Quad.val_ofInt] at h
    rw [← read_fine d,contrast_eq]
    norm_num at h
    linarith
  · exact (grid.toChart.area_pos (a := a) (b := b) (p := c) (by decide +kernel)).ne'

theorem compact : IsCompact (convexHull ℝ points) :=
  ((List.finite_toSet rim).image fine.read).isCompact_convexHull ℝ

theorem envelope : proto ∪ mirror '' chip (1/2) ⊆ convexHull ℝ points := by
  have h := contains
  have ho (T : Tri Pt) (ht : T ∈ prototype) (p : Pt) (hp : p ∈ corners T) :
      grid.read p ∈ convexHull ℝ points := by
    rw [← read_fine]
    exact h _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_flatMap.mpr ⟨T,ht,hp⟩)))
  rw [mirror_half]
  apply union_subset
  · rintro p ⟨T,hT,hp⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hT
    exact Tri.hull_sub (convex_convexHull ℝ points)
      (ho t ht t.a (by simp [corners])) (ho t ht t.b (by simp [corners]))
      (ho t ht t.c (by simp [corners])) hp
  · exact Tri.hull_sub (convex_convexHull ℝ points)
      (h halfCode.a (List.mem_append_right _ (by simp [corners])))
      (h halfCode.b (List.mem_append_right _ (by simp [corners])))
      (h halfCode.c (List.mem_append_right _ (by simp [corners])))

theorem stays (p : Pt) (hp : p ∈ old) (hf : Quad.pos 3 ((sq C p).sub (sq C B)) = true) :
    grid.read p ∈ proto \ chip (1/2) := by
  constructor
  · obtain ⟨t,ht,hp⟩ := List.mem_flatMap.mp hp
    refine ⟨t.map grid.read,List.mem_map_of_mem ht,?_⟩
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact (t.map grid.read).member_a
    · exact (t.map grid.read).member_b
    · exact (t.map grid.read).member_c
  · intro h
    have hd := dist_le_diam_of_mem (triangle.cap (1/2)).compact.isBounded
      (triangle.cap (1/2)).member_a h
    rw [Tri.cap_diam (by norm_num : (0:ℝ) ≤ 1/2) rfl equilateral.2.1 equilateral.2.2] at hd
    have h' : dist (grid.read C) (grid.read p) ≤ dist (grid.read C) (grid.read B) :=
      hd.trans (show (1/2)*length ≤ length by linarith [equilateral.1])
    have he := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr h'
    have hh := Quad.pos_val (by decide : 0 < 3) hf
    rw [Quad.val_sub,sub_pos] at hh
    rw [distance_sq,distance_sq] at he
    linarith


theorem anchors :
    grid.read a ∈ proto \ chip (1/2) ∧ grid.read b ∈ proto \ chip (1/2) ∧
    grid.read c ∈ proto \ chip (1/2) ∧ grid.read d ∈ proto \ chip (1/2) :=
  ⟨stays _ (by decide +kernel) (by decide +kernel),
   stays _ (by decide +kernel) (by decide +kernel),
   stays _ (by decide +kernel) (by decide +kernel),
   stays _ (by decide +kernel) (by decide +kernel)⟩

end
end Dissections.DodecagonPath.Cage
