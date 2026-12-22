module

public import Dissections.Pattern
public import Dissections.Locator

/-!
# Three anchors that survive every allowed cut

A fan of seven triangles covers all 54 listed corners of the original
prototype and reflected half-cap. Only the nine outer vertices are
needed for the extremal tests. The common grid has denominator 96. The extremal argument applies to all
real points of the convex hull, including newly created cut vertices.
-/

@[expose] public section
namespace Dissections.Dodecagon.Family.Frame
open Set Metric

def a := pt (-6) (-10) 6 (-2)
def b := pt 24 (-4) 0 4
def c := pt 12 0 0 12

def corners (T : Tri Pt) := [T.a,T.b,T.c]
def old := prototype.flatMap corners
def codes := old.map scale4 ++ corners halfCode

def rim := [b,c,pt (-6) 2 6 10,pt (-12) 0 0 12,pt 0 (-12) 12 0,a,
            pt 6 (-14) (-6) 2,pt 0 0 0 0,pt 6 6 (-6) 6].map scale4

def fan : List (Tri Pt) :=
  (rim.tail.zip rim.tail.tail).map fun e => ⟨scale4 b,e.1,e.2⟩

def inside (p : Pt) (T : Tri Pt) : Bool :=
  Quad.nn 3 (Pt.area 3 T.a T.b p) && Quad.nn 3 (Pt.area 3 T.b T.c p) &&
    Quad.nn 3 (Pt.area 3 T.c T.a p)

theorem fan_valid : ∀ T ∈ fan, T.a ∈ rim ∧ T.b ∈ rim ∧ T.c ∈ rim ∧
    Quad.pos 3 (Pt.area 3 T.a T.b T.c) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem cover : codes.all (fun p => fan.any (inside p)) = true := by
  decide +kernel

def qSum (p : Pt) := (sq p (scale4 a)).add (sq p (scale4 b))

def pairTest (p q : Pt) : Bool :=
  (p.eqb (scale4 a) && q.eqb (scale4 b)) ||
  (p.eqb (scale4 b) && q.eqb (scale4 a)) ||
  Quad.pos 3 ((sq (scale4 a) (scale4 b)).sub (sq p q))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
theorem pairs : rim.all (fun p => rim.all (pairTest p)) = true := by
  decide +kernel

theorem peak : rim.all (fun p => p.eqb (scale4 c) ||
    Quad.pos 3 ((qSum (scale4 c)).sub (qSum p))) = true := by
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

theorem fine_sq (p q : Pt) :
    dist (fine.read p) (fine.read q) ^ 2 = (sq p q).val 3 / 9216 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [sq,Pt.sub,fine,grid,Chart.read]
  ring

theorem sum_eq (p : Pt) :
    powerSum (grid.read a) (grid.read b) (fine.read p) = (qSum p).val 3 / 9216 := by
  rw [powerSum,← read_fine a,← read_fine b,fine_sq,fine_sq,qSum,Quad.val_add,add_div]

theorem fixed : Locator points (grid.read a) (grid.read b) (grid.read c) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    have he := List.all_eq_true.mp (List.all_eq_true.mp pairs p hp) q hq
    simp only [pairTest,Bool.or_eq_true,Bool.and_eq_true,Pt.eqb_iff] at he
    rcases he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|h
    · exact Or.inl ⟨read_fine a,read_fine b⟩
    · exact Or.inr (Or.inl ⟨read_fine b,read_fine a⟩)
    · have hh := Quad.pos_val (by decide : 0 < 3) h
      rw [Quad.val_sub,sub_pos] at hh
      right; right
      rw [← read_fine a,← read_fine b,fine_sq,fine_sq]
      exact div_lt_div_of_pos_right hh (by norm_num)
  · rintro _ ⟨p,hp,rfl⟩
    have he := List.all_eq_true.mp peak p hp
    simp only [Bool.or_eq_true,Pt.eqb_iff] at he
    rcases he with rfl|h
    · exact Or.inl (read_fine c)
    · have hh := Quad.pos_val (by decide : 0 < 3) h
      rw [Quad.val_sub,sub_pos] at hh
      right
      rw [← read_fine c,sum_eq,sum_eq]
      exact div_lt_div_of_pos_right hh (by norm_num)
  · have h : 0 < ((sq c a).sub (sq c b)).val 3 :=
      Quad.pos_val (by decide) (by decide +kernel)
    rw [Quad.val_sub,sub_pos] at h
    intro he
    have e := congrArg (· ^ 2) he
    simp only [distance_sq] at e
    linarith
  · exact (grid.toChart.area_pos (a := a) (b := b) (p := c) (by decide +kernel)).ne'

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

theorem rigidity (f : Plane ≃ᵢ Plane)
    (h : f '' (proto \ chip (1/2)) ⊆ proto ∪ mirror '' chip (1/2)) : ∀ p, f p = p := by
  apply fixed.rigid
  · exact envelope (h (mem_image_of_mem f (stays a (by decide +kernel) (by decide +kernel))))
  · exact envelope (h (mem_image_of_mem f (stays b (by decide +kernel) (by decide +kernel))))
  · exact envelope (h (mem_image_of_mem f (stays c (by decide +kernel) (by decide +kernel))))

end
end Dissections.Dodecagon.Family.Frame
