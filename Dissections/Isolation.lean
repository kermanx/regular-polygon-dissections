module

public import Dissections.Exchange
public import Dissections.Diameter

/-!
# An isolated component of prescribed size

In the dodecagon the cut is equilateral. Every untouched triangle has an edge
of length at least half the edge of the equilateral triangle. Even at exactly
half scale the reflected triangle is strictly separated from the old prototype.
Smaller positive scales work by inclusion.
-/

@[expose] public section
namespace Dissections.Dodecagon.Family
open Set Metric

def sq (p q : Pt) : Quad :=
  let v := p.sub q
  (v.x.mul 3 v.x).add (v.y.mul 3 v.y)

def edgeBound (T : Tri Pt) : Bool :=
  Quad.nn 3 ((Quad.mul 3 (Quad.ofInt 4) (sq T.a T.b)).sub (sq C B))

/-- Four times the original denominator, to encode the reflected half-size triangle. -/
def fine : Chart := { grid.toChart with den := 96, hden := by decide }

def halfCode : Tri Pt :=
  ⟨pt 72 (-24) 120 (-24),pt 84 (-28) 84 (-4),pt 48 (-8) 96 (-8)⟩

def scale4 : Pt → Pt := Pt.times 4

theorem gap : blockApart 3 [] [halfCode] (prototype.map (Tri.map scale4)) = true := by
  decide +kernel

noncomputable section

def length := dist triangle.a triangle.b

theorem distance_sq (p q : Pt) :
    dist (grid.read p) (grid.read q) ^ 2 = (sq p q).val 3 / 576 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [sq,Pt.sub,grid,Chart.read]
  ring

theorem equilateral : 0 < length ∧ dist triangle.a triangle.c = length ∧
    dist triangle.b triangle.c = length := by
  have h : 0 < (sq C B).val 3 := Quad.pos_val (by decide) (by decide +kernel)
  change 0 < dist (grid.read C) (grid.read B) ∧
    dist (grid.read C) (grid.read D) = dist (grid.read C) (grid.read B) ∧
    dist (grid.read B) (grid.read D) = dist (grid.read C) (grid.read B)
  refine ⟨?_,?_,?_⟩
  · have he := distance_sq C B
    nlinarith [dist_nonneg (x := grid.read C) (y := grid.read B)]
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [distance_sq,distance_sq,show sq C D = sq C B by decide +kernel]
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [distance_sq,distance_sq,show sq B D = sq C B by decide +kernel]

theorem long_edges : ∀ T ∈ rest, length/2 ≤ dist T.a T.b := by
  have hall : fixed.all edgeBound = true := by decide +kernel
  intro T hT
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hT
  have hh := Quad.nn_val (d := 3) (by decide) (x :=
    (Quad.mul 3 (Quad.ofInt 4) (sq t.a t.b)).sub (sq C B)) (List.all_eq_true.mp hall t ht)
  norm_num at hh
  change dist (grid.read C) (grid.read B) / 2 ≤ dist (grid.read t.a) (grid.read t.b)
  apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
  rw [div_pow,distance_sq,distance_sq]
  linarith

theorem read_fine (p : Pt) : fine.read (scale4 p) = grid.read p := by
  apply xy_ext <;> norm_num [fine,scale4,Pt.times,grid,Chart.read,Quad.val] <;> ring

theorem mirror_half : mirror '' chip (1/2) = (halfCode.map fine.read).region := by
  unfold chip
  rw [Tri.image_region, ← Tri.swap_region]
  congr 1
  simp only [Tri.cap,Tri.swap,Tri.map,along_map,mirror_vertices.1,
    mirror_vertices.2.1,mirror_vertices.2.2]
  congr 1 <;> apply xy_ext <;>
    norm_num [halfCode,along,C',D',B',grid,fine,Chart.read,pt,Quad.val] <;> ring

theorem outside_half : Disjoint proto (mirror '' chip (1/2)) := by
  have hp : Patch.region ((prototype.map (Tri.map scale4)).map (Tri.map fine.read)) =
      proto := by
    unfold proto
    rw [List.map_map]
    congr 2
    funext T
    simp [Tri.map,read_fine]
  rw [mirror_half,← hp]
  apply disjoint_left.mpr
  intro p hx ht
  exact blockApart_sound (C := fine) (S := univ) (other := [])
    (A := [halfCode]) (B := prototype.map (Tri.map scale4))
    (by simp) gap p (by simp) ⟨_,List.mem_cons_self,ht⟩ hx

theorem isolated {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    Disjoint (remainder t) (mirror '' chip t) := by
  have sub : remainder t ⊆ proto := by
    rw [(split_proto ht (by linarith)).1]; exact subset_union_left
  exact outside_half.mono sub (image_mono (triangle.cap_mono ht hu))

theorem chip_diam {t : ℝ} (ht : 0 < t) : diam (mirror '' chip t) = t * length := by
  rw [mirror.isometry.diam_image]
  exact Tri.cap_diam ht.le rfl equilateral.2.1 equilateral.2.2

theorem spans_iff {t d : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    Spans (shape t) d ↔ d ≤ t * length := by
  have he := chip_diam ht
  constructor
  · intro h
    apply le_trans _ he.le
    exact Spans.le_isolated h (remainder_closed t)
      ((triangle.cap t).compact.image mirror.continuous)
      ((show (chip t).Nonempty from ⟨_,(triangle.cap t).member_a⟩).image _)
      (isolated ht hu)
  · intro h
    have h₁ : d ≤ length / 2 := h.trans (by nlinarith [equilateral.1])
    have h₂ : Spans (triangle.band t) d := by
      apply Spans.of_preconnected (triangle.band_preconnected t)
      apply le_trans _ (triangle.band_large t)
      rw [equilateral.2.2]
      linarith [equilateral.1]
    have h₃ : Spans (Patch.region rest) d :=
      Patch.spans (fun T ht => h₁.trans (long_edges T ht))
    refine (h₂.union h₃).union (Spans.of_preconnected ?_ (h.trans he.ge))
    exact (convex_convexHull ℝ _).isPreconnected.image mirror mirror.continuous.continuousOn

theorem parameter_unique {s t : ℝ} (hs : s ∈ Ioc 0 (1/2 : ℝ)) (ht : t ∈ Ioc 0 (1/2 : ℝ))
    (f : Plane ≃ᵢ Plane) (hf : f '' shape s = shape t) : s = t := by
  have h₁ := ((spans_iff hs.1 hs.2).mpr le_rfl).image f
  have h₂ := ((spans_iff ht.1 ht.2).mpr le_rfl).image f.symm
  have hback : f.symm '' shape t = shape s := by
    rw [← hf, image_image]
    simp
  rw [hf,spans_iff ht.1 ht.2] at h₁
  rw [hback,spans_iff hs.1 hs.2] at h₂
  exact mul_right_cancel₀ equilateral.1.ne' (le_antisymm h₁ h₂)

end
end Dissections.Dodecagon.Family
