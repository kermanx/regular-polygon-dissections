module

public import Dissections.StripGap

/-!
# Diameter witnesses on the complete prototype

Neither the second drawing nor the material left in the old tile
can enter the protected neighbourhood of a mark.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

theorem Mark.enlarge {S X : Set Plane} {z : Plane} {r s : ℝ} (h : Mark S z r s) (hs : S ⊆ X)
    (hg : ∀ x ∈ X, dist x z < 12*r → x ∈ S) : Mark X z r s := by
  obtain ⟨a,ha,b,hb,he⟩ := h.ends
  exact ⟨h.small,hs h.mem,fun x hx he => h.isolated x (hg x hx he) he,a,hs ha,b,hs hb,he⟩

namespace Dodecagon.Family.Strip
open Diamond
variable {n : ℕ} {p : Fin n → ℝ}

theorem marks (hp : InBox (step n) p) (i : Fin n) :
    Mark (drawing p) (spot i) (R n) (label (step n) p i) := by
  obtain ⟨h₁,h₂⟩ := label_bounds hp i
  refine ⟨h₂,mem_iUnion.mpr ⟨i,self _ h₁.le⟩,?_,?_⟩
  · intro x hx he
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    by_cases h : i = j
    · subst j
      exact bound hj
    · linarith [spacing h,near hp hj,dist_triangle (spot i) x (spot j),
        dist_comm x (spot i),R_pos n]
  · obtain ⟨ha,hb,he⟩ := tips (spot i) h₁.le
    exact ⟨_,mem_iUnion.mpr ⟨i,ha⟩,_,mem_iUnion.mpr ⟨i,hb⟩,bound ha,bound hb,he⟩

theorem far {S : Set Plane} (h : S ⊆ window) {x y : Plane} (hx : x ∈ retained S)
    (hy : y ∈ S ∪ mate '' S) (n : ℕ) : 12*R n ≤ dist x y := by
  rw [← pair_eq] at hy
  exact (small n).trans (outside_distance x (retained_sub S hx) y (image_mono (pair_sub h) hy))

theorem main (hp : InBox (step n) p) (i : Fin n) :
    Mark (imprint (drawing p)) (spot i) (R n) (label (step n) p i) := by
  have m := marks hp i
  rw [imprint,pair_eq]
  refine m.enlarge (subset_union_left.trans subset_union_right) ?_
  rintro x (hx|hx|hx) he
  · exact False.elim (he.not_ge (far (fits hp) hx (Or.inl m.mem) n))
  · exact hx
  · have hh := opposite n _ (fits hp m.mem) x (image_mono (fits hp) hx)
    linarith [dist_comm x (spot i),R_pos n]

theorem second (hp : InBox (step n) p) (i : Fin n) :
    Mark (imprint (drawing p)) (mate (spot i)) (R n) (label (step n) p i) := by
  have m := (marks hp i).move mate.toIsometryEquiv
  change Mark (mate '' drawing p) (mate (spot i)) _ _ at m
  rw [imprint,pair_eq]
  refine m.enlarge (subset_union_right.trans subset_union_right) ?_
  rintro x (hx|hx|hx) he
  · exact False.elim (he.not_ge (far (fits hp) hx (Or.inr m.mem) n))
  · have hh := opposite n x (fits hp hx) _ (image_mono (fits hp) m.mem)
    linarith [R_pos n]
  · exact hx

theorem marked (hp : InBox (step n) p) :
    Marked (imprint (drawing p)) (R n) (label (step n) p) := by
  refine ⟨fun i => ⟨_,main hp i⟩,?_⟩
  intro y hy
  rw [imprint,pair_eq] at hy
  rcases hy with h|h|⟨x,hx,rfl⟩
  · exact Or.inl (background hp y h)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Or.inr ⟨i,_,main hp i,near hp hi⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨i,_,second hp i,(mate.isometry.dist_eq _ _).le.trans (near hp hi)⟩

end Dodecagon.Family.Strip
end Dissections
