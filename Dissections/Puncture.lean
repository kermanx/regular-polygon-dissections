module

public import Dissections.Clipping

/-!
# Removing a triangular hole

Removing a closed triangle contained in the interior of a planar set
leaves the connected components in bijection. A small open thickening
minus the triangle is a union of three overlapping convex regions.
-/

@[expose] public section
noncomputable section
namespace Dissections.Puncture
open Set Metric

def outside (H : Set Plane) (a b : Plane) := {p ∈ H | side a b p < 0}

theorem outside_convex {H : Set Plane} (hc : Convex ℝ H) (a b : Plane) :
    Convex ℝ (outside H a b) := by
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ s t hs ht hst
  refine ⟨hc hp hq hs ht hst,?_⟩
  rw [side_combo a b _ _ hst]
  rcases hs.eq_or_lt with rfl|hs
  · simp only [zero_add] at hst
    simpa [hst] using hq'
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hs hp')
    (mul_nonpos_of_nonneg_of_nonpos ht hq'.le)

/-- Continue a short distance beyond b, away from an interior point. -/
theorem corner {H : Set Plane} (ho : IsOpen H) {a b c q : Plane} (hb : b ∈ H)
    (h₁ : 0 < side a b q) (h₂ : 0 < side b c q) :
    ∃ x, x ∈ outside H a b ∧ x ∈ outside H b c := by
  have hp : IsOpen ((fun t : ℝ => along q b t) ⁻¹' H) :=
    ho.preimage ((continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const))
  have hm : 1 ∈ (fun t : ℝ => along q b t) ⁻¹' H := by
    change along q b 1 ∈ H
    simpa [along] using hb
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hp 1 hm
  let t := 1 + r/2
  have hl : 1 < t := by unfold t; linarith
  have hh : along q b t ∈ H := hsub (show t ∈ ball (1:ℝ) r by
    rw [mem_ball,Real.dist_eq,abs_of_pos (by linarith : 0 < t-1)]
    unfold t; linarith)
  refine ⟨_,⟨hh,?_⟩,⟨hh,?_⟩⟩
  · rw [along,side_combo _ _ _ _ (sub_add_cancel _ _),side_right,mul_zero,add_zero]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) h₁
  · rw [along,side_combo _ _ _ _ (sub_add_cancel _ _),side_left,mul_zero,add_zero]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) h₂

theorem collar {H : Set Plane} (ho : IsOpen H) (hc : Convex ℝ H)
    {T : Tri Plane} (ht : T.good) (hs : T.region ⊆ H) : IsConnected (H \ T.region) := by
  have he : H \ T.region = (outside H T.a T.b ∪ outside H T.b T.c) ∪ outside H T.c T.a := by
    obtain ⟨h₁,h₂,h₃⟩ := Tri.sides ht
    ext p
    constructor
    · rintro ⟨hp,hn⟩
      by_cases ha : 0 ≤ side T.b T.c p
      · by_cases hb : 0 ≤ side T.c T.a p
        · have hh : ¬0 ≤ side T.a T.b p := fun g => hn (Tri.mem_of_sides ht ha hb g)
          exact Or.inl (Or.inl ⟨hp,lt_of_not_ge hh⟩)
        exact Or.inr ⟨hp,lt_of_not_ge hb⟩
      exact Or.inl (Or.inr ⟨hp,lt_of_not_ge ha⟩)
    · rintro ((⟨hp,h⟩|⟨hp,h⟩)|⟨hp,h⟩)
      · exact ⟨hp,fun hm => h.not_ge (h₃ p hm)⟩
      · exact ⟨hp,fun hm => h.not_ge (h₁ p hm)⟩
      · exact ⟨hp,fun hm => h.not_ge (h₂ p hm)⟩
  obtain ⟨q,hq⟩ := Tri.hasInterior ht
  obtain ⟨h₁,h₂,h₃⟩ := Tri.strict ht hq
  obtain ⟨x,hx,hx'⟩ := corner ho (hs T.member_b) h₃ h₁
  obtain ⟨y,hy,hy'⟩ := corner ho (hs T.member_c) h₁ h₂
  rw [he]
  exact ⟨⟨_,Or.inr hy'⟩, IsPreconnected.union y (Or.inr hy) hy'
    (IsPreconnected.union x hx hx' (outside_convex hc _ _).isPreconnected
      (outside_convex hc _ _).isPreconnected) (outside_convex hc _ _).isPreconnected⟩

theorem neighborhood {A : Set Plane} {T : Tri Plane} (ht : T.good) (hs : T.region ⊆ interior A) :
    ∃ H, IsOpen H ∧ Convex ℝ H ∧ T.region ⊆ H ∧ H ⊆ A ∧ IsConnected (H \ T.region) := by
  obtain ⟨r,hr,hr'⟩ := T.compact.exists_cthickening_subset_open isOpen_interior hs
  have hc : Convex ℝ (thickening r T.region) := (convex_convexHull ℝ _).thickening r
  have hu := self_subset_thickening hr T.region
  exact ⟨_,isOpen_thickening,hc,hu,
    (thickening_subset_cthickening _ _).trans (hr'.trans interior_subset),
    collar isOpen_thickening hc ht hu⟩

theorem extend {A B H : Set Plane} (ha : IsPreconnected A) (hb : IsClosed B)
    (ho : IsOpen H) (bs : A ∩ B ⊆ H) (hs : H ⊆ A) (hd : IsConnected (H \ B))
    {U V : Set Plane} (hu : IsOpen U) (hv : IsOpen V) (hc : A \ B ⊆ U ∪ V)
    (hsplit : A \ B ∩ (U ∩ V) = ∅) (h : H \ B ⊆ U) : A \ B ⊆ U := by
  have cov : A ⊆ (U ∪ H) ∪ (V \ B) := by
    intro x hx
    by_cases he : x ∈ B
    · exact Or.inl (Or.inr (bs ⟨hx,he⟩))
    rcases hc ⟨hx,he⟩ with h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨h,he⟩
  have dis : A ∩ ((U ∪ H) ∩ (V \ B)) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨ha',h',hv',hb'⟩
    have hu' : x ∈ U := h'.elim id (fun hh => h ⟨hh,hb'⟩)
    exact (show x ∈ (∅ : Set Plane) from hsplit ▸
      (show x ∈ A \ B ∩ (U ∩ V) from ⟨⟨ha',hb'⟩,hu',hv'⟩)).elim
  rcases isPreconnected_iff_subset_of_disjoint.mp ha _ _ (hu.union ho) (hv.sdiff hb) cov dis with g|g
  · exact fun _ hx => (g hx.1).elim id (fun hh => h ⟨hh,hx.2⟩)
  obtain ⟨x,hx⟩ := hd.nonempty
  have hg := g (hs hx.1)
  have hr : x ∈ A ∩ ((U ∪ H) ∩ (V \ B)) := ⟨hs hx.1,Or.inr hx.1,hg⟩
  exact False.elim (by rw [dis] at hr; exact hr)

/-- The collar need only cover the removed points lying in A. -/
theorem connected_core {A B H : Set Plane} (ha : IsPreconnected A) (hb : IsClosed B)
    (ho : IsOpen H) (bs : A ∩ B ⊆ H) (hs : H ⊆ A) (hd : IsConnected (H \ B)) :
    IsPreconnected (A \ B) := by
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro U V hu hv hc h'
  have hsub : H \ B ⊆ A \ B := fun _ h => ⟨hs h.1,h.2⟩
  have h'' : H \ B ∩ (U ∩ V) = ∅ :=
    eq_empty_of_subset_empty ((inter_subset_inter_left _ (Subset.refl _)) |>.trans
      (by rw [← h']; exact inter_subset_inter hsub (Subset.refl _)))
  rcases isPreconnected_iff_subset_of_disjoint.mp hd.isPreconnected U V hu hv (hsub.trans hc) h'' with g|g
  · exact Or.inl (extend ha hb ho bs hs hd hu hv hc h' g)
  · rw [union_comm] at hc
    rw [inter_comm U] at h'
    exact Or.inr (extend ha hb ho bs hs hd hv hu hc h' g)

theorem connected {A : Set Plane} {T : Tri Plane}
    (ha : IsPreconnected A) (ht : T.good) (hs : T.region ⊆ interior A) :
    IsPreconnected (A \ T.region) := by
  obtain ⟨H,ho,_,bs,hs,hd⟩ := neighborhood ht hs
  exact connected_core ha T.compact.isClosed ho (inter_subset_right.trans bs) hs hd

end Dissections.Puncture
