module

public import Dissections.DodecagonPath
public import Dissections.SliverPacking

/-!
# The exchangeable region in the connected tile

Triangle 39 (starting at zero) contains the two-fifths equilateral cap.
The reflection of its interior misses the entire prototype, by tiling.
Two surviving points keep the diameter of the main component above one.
-/

@[expose] public section
noncomputable section
namespace Dissections.DodecagonPath.Room
open Set Metric Dodecagon.Family
open Dodecagon (grid place)

def face : Tri Pt := ⟨pt (-90) 42 (-102) 66,C,pt (-18) 0 24 (-6)⟩
def other : Tri Pt := ⟨pt (-6) 12 (-24) 18,pt 36 (-12) 48 (-24),pt 24 (-4) 0 4⟩
def auxChart : Chart := { grid.toChart with den := 120, hden := by decide }
def enlarged := face.map (Pt.times 5)

theorem listed : face ∈ prototype ∧ other ∈ prototype := by decide +kernel

theorem read_enlarged : enlarged.map auxChart.read = face.map grid.read := by
  have he (p : Pt) : auxChart.read (p.times 5) = grid.read p := by
    apply xy_ext <;> norm_num [Chart.read,auxChart,grid,Pt.times,Quad.val] <;> ring
  simp [enlarged,Tri.map,he]

def b5 := pt (-42) (-26) (-54) 70
def d5 := pt (-6) (-46) (-66) 74

theorem contains : chip (2/5) ⊆ proto := by
  have ht : (enlarged.map auxChart.read).good := auxChart.area_pos (by decide +kernel)
  have hb : (triangle.cap (2/5)).b = auxChart.read b5 := by
    apply xy_ext <;> norm_num [Tri.cap,triangle,seed,Tri.map,C,B,grid,b5,
      auxChart,along,Chart.read,pt,Quad.val] <;> ring
  have hd : (triangle.cap (2/5)).c = auxChart.read d5 := by
    apply xy_ext <;> norm_num [Tri.cap,triangle,seed,Tri.map,C,D,grid,d5,
      auxChart,along,Chart.read,pt,Quad.val] <;> ring
  have ha : (triangle.cap (2/5)).a ∈ (enlarged.map auxChart.read).region := by
    rw [read_enlarged]
    exact (face.map grid.read).member_b
  have hb' : (triangle.cap (2/5)).b ∈ (enlarged.map auxChart.read).region := by
    rw [hb]
    exact Tri.mem_of_sides ht (auxChart.area_nn (by decide +kernel))
      (auxChart.area_nn (by decide +kernel)) (auxChart.area_nn (by decide +kernel))
  have hd' : (triangle.cap (2/5)).c ∈ (enlarged.map auxChart.read).region := by
    rw [hd]
    exact Tri.mem_of_sides ht (auxChart.area_nn (by decide +kernel))
      (auxChart.area_nn (by decide +kernel)) (auxChart.area_nn (by decide +kernel))
  have sub : chip (2/5) ⊆ (enlarged.map auxChart.read).region :=
    Tri.hull_sub (convex_convexHull ℝ _) ha hb' hd'
  rw [read_enlarged] at sub
  exact fun _ hx => ⟨_,List.mem_map_of_mem listed.1,sub hx⟩

theorem avoid : Disjoint proto (mirror '' interior proto) := by
  have h₀ : ⇑(place 0) = id := funext fun p => (Dodecagon.placement 0 p).trans rfl
  have hs := tiling.separate (i := 0) (j := 12) (by decide)
  change Disjoint (interior (place 0 '' proto)) (interior (place 12 '' proto)) at hs
  rw [h₀,image_id] at hs
  have hm : mirror '' interior proto = interior (place 12 '' proto) :=
    mirror.toHomeomorph.image_interior _
  rw [hm]
  exact disjoint_left.mpr fun _ hx =>
    (show proto ⊆ (interior (place 12 '' proto))ᶜ from mesh.poly.dense.trans
      (closure_minimal (fun _ h => disjoint_left.mp hs h) isOpen_interior.isClosed_compl)) hx

theorem distant : 1 ≤ dist triangle.a (grid.read other.c) := by
  have h : (grid.read other.c) 0 - triangle.a 0 = 5/4 + Real.sqrt 3 /12 := by
    norm_num [grid,other,triangle,Tri.map,seed,C,Chart.read,pt,Quad.val]
    ring
  have he := (coordinate_bounds (grid.read other.c) triangle.a).1
  rw [h,dist_comm] at he
  exact le_trans (by linarith [Real.sqrt_nonneg 3]) ((le_abs_self _).trans he)

theorem persists {U : Set Plane} (hu : U ⊆ interior (chip (2/5))) :
    triangle.a ∈ proto \ U ∧ grid.read other.c ∈ proto \ U := by
  have ha : triangle.a ∈ proto := contains (triangle.cap (2/5)).member_a
  have hb : grid.read other.c ∈ proto :=
    ⟨_,List.mem_map_of_mem listed.2,(other.map grid.read).member_c⟩
  refine ⟨⟨ha,fun hm => ?_⟩,⟨hb,fun hm => ?_⟩⟩
  · have h := (Tri.strict (cap_good (by norm_num : (0:ℝ) < 2/5)) (hu hm)).2.2
    simp [Tri.cap] at h
  · have hd := dist_le_diam_of_mem (triangle.cap (2/5)).compact.isBounded
      (triangle.cap (2/5)).member_a (interior_subset (hu hm))
    rw [Tri.cap_diam (by norm_num : (0:ℝ) ≤ 2/5) rfl equilateral.2.1 equilateral.2.2] at hd
    have h := distant.trans hd
    change 1 ≤ 2/5 * length at h
    linarith [length_small]

end Dissections.DodecagonPath.Room
