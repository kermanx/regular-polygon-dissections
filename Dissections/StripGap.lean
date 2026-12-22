module

public import Dissections.Strip

/-!
# A distance test for the material left around the cuts

Inside the original tile we can reach each sufficiently small radial
distance along a triangle. In particular, the distances 4R and 8R
cannot both be lost to holes. The same point therefore distinguishes
the retained material from all the marks, in every orientation.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family.Strip
open Set Metric Diamond

variable {n : ℕ} {p : Fin n → ℝ}

theorem opposite (n : ℕ) (x) (hx : x ∈ window) (y) (hy : y ∈ mate '' window) :
    20 * R n ≤ dist x y := by
  obtain ⟨z,hz,rfl⟩ := hy
  have he : dist (mirror center) (mate (mirror center)) = length / 5 := by
    change dist (mirror center) (mirror (flipBD (mirror.symm (mirror center)))) = _
    rw [mirror.symm_apply_apply,mirror.isometry.dist_eq,center_gap]
  have h₁ : dist (mirror center) x ≤ radius := by rw [dist_comm]; exact hx
  have h₂ : dist (mate z) (mate (mirror center)) ≤ radius := by rw [mate.isometry.dist_eq]; exact hz
  have h₃ := R_bound n
  unfold radius at h₁ h₂ h₃
  linarith [dist_triangle (mirror center) x (mate (mirror center)),
    dist_triangle x (mate z) (mate (mirror center)),R_pos n]

theorem holes (hp : InBox (step n) p) (x) (hx : x ∈ pairRegion (drawing p))
    (y) (hy : y ∈ pairRegion (drawing p)) :
    dist x y ≤ 2*R n ∨ 18*R n ≤ dist x y := by
  have hx' := mem_image_of_mem mirror hx
  have hy' := mem_image_of_mem mirror hy
  rw [pair_eq] at hx' hy'
  rw [← mirror.isometry.dist_eq]
  have cross {a b : Plane} (ha : a ∈ drawing p) (hb : b ∈ mate '' drawing p) :
      18*R n ≤ dist a b := by
    have he := opposite n a (fits hp ha) b (image_mono (fits hp) hb)
    linarith [R_pos n]
  rcases hx' with h₁|h₁ <;> rcases hy' with h₂|h₂
  · exact sparse hp _ h₁ _ h₂
  · exact Or.inr (cross h₁ h₂)
  · rw [dist_comm]; exact Or.inr (cross h₂ h₁)
  · obtain ⟨u,hu,eu⟩ := h₁
    obtain ⟨v,hv,ev⟩ := h₂
    rw [← eu,← ev,mate.isometry.dist_eq]
    exact sparse hp _ hu _ hv

theorem reach (y : Plane) (hy : y ∈ proto) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ length/4) :
    ∃ x ∈ proto, dist y x = t := by
  have h : ∃ T : Tri Plane, y ∈ T.region ∧ T.region ⊆ proto ∧ length/2 ≤ dist T.a T.b := by
    rw [refinement] at hy ⊢
    rcases hy with h|⟨T,hT,h⟩
    · exact ⟨triangle,h,subset_union_left,
        (show length/2 ≤ length by linarith [equilateral.1])⟩
    · exact ⟨T,h,(show T.region ⊆ Patch.region rest from fun _ hp =>
        ⟨T,hT,hp⟩).trans subset_union_right,long_edges T hT⟩
  obtain ⟨T,h₁,h₂,h₃⟩ := h
  have h₄ : ∃ z ∈ T.region, t ≤ dist y z := by
    rcases le_or_gt t (dist y T.a) with ha|ha
    · exact ⟨_,T.member_a,ha⟩
    · exact ⟨_,T.member_b,by linarith [dist_triangle T.a y T.b,dist_comm T.a y]⟩
  obtain ⟨z,hz,le⟩ := h₄
  have hc : IsPreconnected T.region := (convex_convexHull ℝ _).isPreconnected
  have he := hc.intermediate_value h₁ hz (f := dist y)
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨x,hx,ex⟩ := he (show t ∈ Icc (dist y y) (dist y z) from ⟨by rwa [dist_self],le⟩)
  exact ⟨x,h₂ hx,ex⟩

theorem background (hp : InBox (step n) p) (y : Plane) (hy : y ∈ retained (drawing p)) :
    ∃ t ∈ imprint (drawing p), 4*R n ≤ dist y t ∧ dist y t ≤ 9*R n := by
  have h := retained_sub _ hy
  have h' := R_bound n
  unfold radius at h'
  obtain ⟨a,ha,ea⟩ := reach y h (4*R n) (by linarith [R_pos n]) (by linarith [R_pos n])
  obtain ⟨b,hb,eb⟩ := reach y h (8*R n) (by linarith [R_pos n]) (by linarith [R_pos n])
  by_cases h₁ : a ∈ pairRegion (drawing p)
  · have h₂ : b ∉ pairRegion (drawing p) := by
      intro h₂
      rcases holes hp a h₁ b h₂ with he|he <;>
        linarith [dist_triangle y a b,dist_triangle a y b,dist_comm a y,R_pos n]
    exact ⟨b,Or.inl (subset_closure ⟨hb,h₂⟩),by linarith [R_pos n],by linarith [R_pos n]⟩
  · exact ⟨a,Or.inl (subset_closure ⟨ha,h₁⟩),ea.ge,by linarith [R_pos n]⟩

end Dissections.Dodecagon.Family.Strip
