module

public import Dissections.Twin

/-!
# Near matches are near the identity

A compactness argument for six points. It needs no compactness
assumption on the group of Euclidean isometries.
-/

@[expose] public section
noncomputable section
namespace Dissections.Twin
open Set Metric

abbrev Sample := Plane × Plane × Plane × Plane × Plane × Plane

def samples (K : Set Plane) := K ×ˢ (K ×ˢ (K ×ˢ (K ×ˢ (K ×ˢ K))))

def loss (a b c d : Plane) (s : Sample) : ℝ :=
  let u := s.1
  let v := s.2.1
  let w := s.2.2.1
  let z := s.2.2.2.1
  let x := s.2.2.2.2.1
  let y := s.2.2.2.2.2
  max (max (max (dist (dist u v) (dist a b)) (dist (dist u w) (dist a c)))
      (max (dist (dist v w) (dist b c)) (dist (dist z v) (dist d b))))
    (max (max (dist (dist z w) (dist d c)) (dist (dist y u) (dist x a)))
      (max (dist (dist y v) (dist x b)) (dist (dist y w) (dist x c))))

def jump (s : Sample) := dist s.2.2.2.2.1 s.2.2.2.2.2

theorem continuous_loss (a b c d : Plane) : Continuous (loss a b c d) := by
  unfold loss
  fun_prop

theorem continuous_jump : Continuous jump := by unfold jump; fun_prop

variable {F : Set Plane} {a b c d : Plane} (h : Twin F a b c d)
include h

theorem zero {s : Sample} (hs : s ∈ samples (convexHull ℝ F))
    (h₀ : loss a b c d s ≤ 0) : jump s = 0 := by
  rcases s with ⟨u,v,w,z,x,y⟩
  rcases hs with ⟨hu,hv,hw,hz,_,_⟩
  simp only [loss,max_le_iff,Real.dist_eq,abs_nonpos_iff,sub_eq_zero] at h₀
  obtain ⟨⟨⟨hab,hac⟩,hbc,hdb⟩,⟨hdc,hxa⟩,hxb,hxc⟩ := h₀
  obtain ⟨rfl,rfl,rfl⟩ := h.identify hu hv hw hz hab hac hbc hdb hdc
  exact dist_eq_zero.mpr (three_distances h.general hxa.symm hxb.symm hxc.symm)

theorem gap (hc : IsCompact (convexHull ℝ F)) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ samples (convexHull ℝ F),
      loss a b c d s < δ → jump s < ρ := by
  let T := samples (convexHull ℝ F) ∩ {s | ρ ≤ jump s}
  have ht : IsCompact T := (hc.prod (hc.prod (hc.prod (hc.prod (hc.prod hc))))).inter_right
    (isClosed_le continuous_const continuous_jump)
  by_cases hn : T.Nonempty
  · obtain ⟨s,hs,hmin⟩ := ht.exists_isMinOn hn (continuous_loss a b c d).continuousOn
    refine ⟨loss a b c d s,lt_of_not_ge ?_,?_⟩
    · intro g
      exact hp.not_ge (h.zero hs.1 g ▸ (show ρ ≤ jump s from hs.2))
    · intro t hm he
      exact lt_of_not_ge fun hn' => he.not_ge (hmin (show t ∈ T from ⟨hm,hn'⟩))
  exact ⟨1,one_pos,fun s hs _ => lt_of_not_ge fun g => hn ⟨s,hs,g⟩⟩

set_option maxHeartbeats 500000 in
theorem stable (hc : IsCompact (convexHull ℝ F)) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X Y : Set Plane), X ⊆ convexHull ℝ F → Y ⊆ convexHull ℝ F →
      a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      ∀ (f : Plane ≃ᵢ Plane) (r : ℝ), r < δ → Nearby (f '' X) Y r →
        ∀ x ∈ X, dist (f x) x < ρ := by
  obtain ⟨e,he,hg⟩ := h.gap hc (half_pos hp)
  refine ⟨min (e/2) (ρ/2),lt_min (half_pos he) (half_pos hp),?_⟩
  intro X Y hx hy ha hb hc hd f r hr hn x hm
  obtain ⟨u,hu,hu'⟩ := hn _ (mem_image_of_mem f ha)
  obtain ⟨v,hv,hv'⟩ := hn _ (mem_image_of_mem f hb)
  obtain ⟨w,hw,hw'⟩ := hn _ (mem_image_of_mem f hc)
  obtain ⟨z,hz,hz'⟩ := hn _ (mem_image_of_mem f hd)
  obtain ⟨y,hy₀,hy'⟩ := hn _ (mem_image_of_mem f hm)
  have near {p q u v : Plane} (h₁ : dist (f p) u ≤ r) (h₂ : dist (f q) v ≤ r) :
      dist (dist u v) (dist p q) < e := by
    have hl := dist_dist_dist_le (f p) (f q) u v
    rw [f.isometry.dist_eq,dist_comm (dist p q)] at hl
    linarith only [hl,h₁,h₂,(lt_min_iff.mp hr).1]
  have h' : loss a b c d (u,v,w,z,x,y) < e := by
    simp only [loss,max_lt_iff]
    exact ⟨⟨⟨near hu' hv',near hu' hw'⟩,near hv' hw',near hz' hv'⟩,
      ⟨near hz' hw',near hy' hu'⟩,near hy' hv',near hy' hw'⟩
  have he' : dist x y < ρ/2 :=
    hg (u,v,w,z,x,y) ⟨hy hu,hy hv,hy hw,hy hz,hx hm,hy hy₀⟩ h'
  linarith only [he',hy',(lt_min_iff.mp hr).2,dist_triangle (f x) y x,dist_comm y x]

end Dissections.Twin
