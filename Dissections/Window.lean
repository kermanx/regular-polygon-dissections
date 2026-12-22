module

public import Dissections.Frame
public import Dissections.PatternArea

/-!
# A universal window in congruent dodecagon dissections

An entire space of arbitrary polygonal drawings embeds in the solution
space. Equality after an arbitrary Euclidean motion recovers both the
drawing and the motion. In a common frame the symmetric-difference
area scales by exactly four.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric Dodecagon.Family MeasureTheory
open scoped symmDiff

theorem imprint_rigidity {S T : Set Plane} (hs : Polygonal S) (ht : Polygonal T)
    (h : S ⊆ window) (g : T ⊆ window) (f : Plane ≃ᵢ Plane) (he : f '' imprint S = imprint T) :
    S = T ∧ ∀ p, f p = p := by
  have hf := Frame.rigidity f ((image_mono (f := f) (imprint_bounds h).1).trans
    (he.subset.trans (imprint_bounds g).2))
  have eq : imprint S = imprint T := by simpa only [show ⇑f = id from funext hf,image_id] using he
  refine ⟨?_,hf⟩
  rw [← (imprint_extract hs h).1,eq,(imprint_extract ht g).1]

theorem placed_pattern {S : Set Plane} (hs : Polygonal S) (h : S ⊆ window)
    (f : Plane ≃ᵢ Plane) :
    (f '' imprint S) ∩ closedBall (f (mirror center)) radius = f '' S ∧
    componentsOf (f '' S) ⊆ componentsOf (f '' imprint S) ∧
    innerComponents (f '' S) ⊆ innerComponents (f '' imprint S) := by
  obtain ⟨he,h₁,h₂⟩ := imprint_extract hs h
  refine ⟨?_,?_,?_⟩
  · rw [← f.image_closedBall,← image_inter f.injective]
    exact congrArg (f '' ·) he
  · change componentsOf (f.toHomeomorph '' S) ⊆ componentsOf (f.toHomeomorph '' imprint S)
    rw [componentsOf.image f.toHomeomorph,componentsOf.image f.toHomeomorph]
    exact image_mono h₁
  · change innerComponents (f.toHomeomorph '' S) ⊆ innerComponents (f.toHomeomorph '' imprint S)
    rw [innerComponents_image f.toHomeomorph,innerComponents_image f.toHomeomorph]
    exact image_mono h₂

/-- One disk, one fixed list of Euclidean motions, and one construction
work simultaneously for *all* polygonal designs inside that disk. -/
theorem dodecagon_window :
    ∃ (p : Plane) (r : ℝ) (g : Fin 16 → Plane ≃ᵢ Plane) (X : Set Plane → Set Plane),
      0 < r ∧ r = (2 - Real.sqrt 3) / (12 * Real.sqrt 6) ∧
      (∀ S : Set Plane, Polygonal S → S ⊆ closedBall p r →
        Polygonal (X S) ∧ Tiling (fun i => g i '' X S) (regularPolygon 12) ∧
        X S ∩ closedBall p r = S ∧
        ∀ i, let Y := g i '' X S
             Y ∩ closedBall (g i p) r = g i '' S ∧
             componentsOf (g i '' S) ⊆ componentsOf Y ∧
             innerComponents (g i '' S) ⊆ innerComponents Y ∧
             0 < volume Y ∧ volume Y < ⊤ ∧ volume (regularPolygon 12) = 16 * volume Y) ∧
      (∀ S T : Set Plane, Polygonal S → Polygonal T →
        S ⊆ closedBall p r → T ⊆ closedBall p r →
        volume (X S ∆ X T) = 4 * volume (S ∆ T) ∧
        ∀ f : Plane ≃ᵢ Plane, f '' X S = X T → S = T ∧ ∀ x, f x = x) := by
  refine ⟨mirror center,radius,fun i => (Dodecagon.place i).toIsometryEquiv,imprint,
    radius_pos,by rw [radius,length_exact]; ring,?_,?_⟩
  · intro S hs h
    have hv := imprint_poly hs h
    have ht := imprint_tiling hs h
    refine ⟨hv,ht,(imprint_extract hs h).1,?_⟩
    intro i
    obtain ⟨he,hw,hi⟩ := placed_pattern hs h (Dodecagon.place i).toIsometryEquiv
    exact ⟨he,hw,hi,Dodecagon.area_of_polygonal hv ht i⟩
  · exact fun _ _ hs ht h g => ⟨quadrupled hs ht h g,imprint_rigidity hs ht h g⟩

/-- Input drawings can have overlapping triangles. -/
theorem Polygonal.overlay {A B : Set Plane} (ha : Polygonal A) (hb : Polygonal B) :
    Polygonal (A ∪ B) := by
  obtain ⟨Y,hy,hs,hd,hc⟩ := Clip.filterable hb ha
  have he : A ∪ B = Y ∪ B := by
    apply Subset.antisymm _ (union_subset_union hs (Subset.refl _))
    rintro p (hp|hp)
    · by_cases hh : p ∈ B
      · exact Or.inr hh
      · exact Or.inl (hc ⟨hp,hh⟩)
    · exact Or.inr hp
  rw [he]
  exact hy.union hb hd

theorem Polygonal.patch {L : Patch Plane} (h : Patch.valid L) : Polygonal (Patch.region L) := by
  induction L with
  | nil => rw [show Patch.region ([] : Patch Plane) = ∅ by ext; simp [Patch.region]]; exact .empty
  | cons T L ih =>
    rw [Patch.union_cons]
    exact (Polygonal.tri (h T List.mem_cons_self)).overlay
      (ih fun U hu => h U (List.mem_cons_of_mem _ hu))

theorem fit {S : Set Plane} (h : Polygonal S) (p : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ Polygonal ((fun x => c • x + p) '' S) ∧
      (fun x => c • x + p) '' S ⊆ closedBall p r := by
  obtain ⟨R,hR,hs⟩ := h.compact.isBounded.subset_ball_lt 0 0
  let c := r/R
  have hc : 0 < c := div_pos hr hR
  let f : Plane →ᵃ[ℝ] Plane := AffineMap.mk' (fun x => c • x + p)
    (c • LinearMap.id) 0 (by intro x; simp)
  have hf (x : Plane) : f x = c • x + p := rfl
  refine ⟨c,hc,?_,?_⟩
  · change Polygonal (f '' S)
    apply h.fold (P := fun A => Polygonal (f '' A))
    · rw [image_empty]; exact .empty
    · intro T ht
      have hg : (T.map f).good := by
        change 0 < side (f T.a) (f T.b) (f T.c)
        have ha : side (f T.a) (f T.b) (f T.c) = c ^ 2 * side T.a T.b T.c := by
          simp only [hf,side,add_f,smul_f]; ring
        rw [ha]
        exact mul_pos (pow_pos hc _) ht
      unfold Tri.region
      rw [AffineMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton]
      exact Polygonal.tri hg
    · intro A B _ _ _ h₁ h₂
      rw [image_union]
      exact h₁.overlay h₂
  · rintro _ ⟨x,hx,rfl⟩
    have he := hs hx
    rw [mem_ball,dist_zero_right] at he
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left he.le hc.le).trans (div_mul_cancel₀ r hR.ne').le

/-- Without a size restriction, a translated positive scaling of any
finite triangle drawing occurs as an isolated part of every tile. -/
theorem dodecagon_arbitrary_pattern (L : Patch Plane) (h : Patch.valid L) :
    ∃ (X : Set Plane) (p : Plane) (c r : ℝ), 0 < c ∧ 0 < r ∧
      Polygonal X ∧ Tiling (fun i => Dodecagon.place i '' X) (regularPolygon 12) ∧
      ∀ i, let Y := Dodecagon.place i '' X
           let S := (fun x => Dodecagon.place i (c • x + p)) '' Patch.region L
           Y ∩ closedBall (Dodecagon.place i p) r = S ∧
           componentsOf S ⊆ componentsOf Y ∧ innerComponents S ⊆ innerComponents Y := by
  obtain ⟨c,hc,hp,hw⟩ := fit (Polygonal.patch h) (mirror center) radius_pos
  refine ⟨_,mirror center,c,radius,hc,radius_pos,imprint_poly hp hw,imprint_tiling hp hw,?_⟩
  intro i
  have hi := placed_pattern hp hw (Dodecagon.place i).toIsometryEquiv
  simp only [image_image] at hi
  exact hi

end Dissections
