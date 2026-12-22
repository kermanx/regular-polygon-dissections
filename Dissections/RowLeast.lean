module

public import Dissections.RowWindows

/-!
# The optimal Hausdorff match

Two endpoints of the same width must still be matched to the same
rhombus after any sufficiently close alignment. The diameter estimate
on that rhombus forces the full coordinate difference.
-/

@[expose] public section
noncomputable section
namespace Dissections.DodecagonPath.Rows
open Set Metric Dodecagon.Family Dodecagon.Family.Slivers Dodecagon.Family.Chain

variable {m n : ℕ} {d : Fin m → ℝ} {p q : Fin n → ℝ} {r ε : ℝ}

theorem ends (d : Fin m → ℝ) (hp : InBox (capWidth n) p) (i : Fin n) :
    ∃ x ∈ tile d p, ∃ y ∈ tile d p,
      dist x (refTip i (-pitch n)) = p i ∧ dist y (refTip i (pitch n)) = p i ∧
      dist x y = 2 * (pitch n * length + p i) := by
  obtain ⟨ha,hb,he⟩ := tips (site i.succ) (pitch_pos n) (spread_pos hp i.succ)
  have h {x} (hx : x ∈ piece p i.succ) : mirror x ∈ tile d p :=
    Or.inl (Or.inr (mem_image_of_mem _ (mem_iUnion.mpr ⟨i.succ,hx⟩)))
  refine ⟨_,h ha,_,h hb,?_,?_,?_⟩
  · rw [refTip,mirror.isometry.dist_eq,width,neg_sub_neg,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (spread_ge hp i)),sub_mul,spread_length]
    ring
  · rw [refTip,mirror.isometry.dist_eq,width,abs_of_nonneg (sub_nonneg.mpr (spread_ge hp i)),
      sub_mul,spread_length]
    ring
  · rw [mirror.isometry.dist_eq,he,mul_assoc,spread_length]

theorem width_bound (hd : ∀ i, d i ∈ Ioo 0 (length/3))
    (hp : InBox ε p) (hp' : InBox (capWidth n) p) (hq : InBox (capWidth n) q)
    {ρ : ℝ} (hw : ∀ (i : Fin n) (u : ℝ), |u| = pitch n →
      ∀ y, dist y (refTip i u) < ρ → y ∈ port i)
    (he : ε ≤ ρ/3) (hr : r < ε) (f : Plane ≃ᵢ Plane)
    (hn : Nearby (f '' tile d p) (tile d q) r)
    (hm : ∀ x ∈ tile d p, dist (f x) x < ρ/3) (i : Fin n) : p i - q i ≤ r := by
  have h {u : ℝ} (hu : |u| = pitch n) {x : Plane} (hx : x ∈ tile d p)
      (hs : dist x (refTip i u) = p i) :
      ∃ y ∈ tile d q, y ∈ port i ∧ dist (f x) y ≤ r := by
    obtain ⟨y,hy,hxy⟩ := hn _ (mem_image_of_mem _ hx)
    refine ⟨y,hy,hw i u hu y ?_,hxy⟩
    linarith only [hxy,hm x hx,hs,hr,he,(hp i).2,dist_comm y (f x),
      dist_triangle y (f x) x,dist_triangle y x (refTip i u)]
  obtain ⟨a,ha,b,hb,ha',hb',he'⟩ := ends d hp' i
  obtain ⟨x,hx,hx',hu⟩ := h (by rw [abs_neg,abs_of_pos (pitch_pos n)]) ha ha'
  obtain ⟨y,hy,hy',hv⟩ := h (abs_of_pos (pitch_pos n)) hb hb'
  have e := in_port hd hq hx hy hx' hy'
  linarith only [e,he',hu,hv,dist_triangle (f a) x y,dist_triangle (f a) y (f b),
    dist_comm y (f b),f.isometry.dist_eq a b]

theorem reciprocal {X Y : Set Plane} (f : Plane ≃ᵢ Plane) (h : Nearby Y (f '' X) r) :
    Nearby (f.symm '' Y) X r := by
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := h _ hy
  exact ⟨x,hx,by rwa [← f.isometry.dist_eq,IsometryEquiv.apply_symm_apply]⟩

theorem lower (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ capWidth n ∧
    ∀ {m : ℕ} {d : Fin m → ℝ} {p q : Fin n → ℝ},
      (∀ i, d i ∈ Ioo 0 (length/3)) → InBox ε p → InBox ε q →
      ∀ f : Plane ≃ᵢ Plane, dist p q ≤ hausdorffDist (f '' tile d p) (tile d q) := by
  obtain ⟨ρ,hρ,hw⟩ := windows n
  obtain ⟨δ,hδ,hs⟩ := stable n (show 0 < ρ/3 by positivity)
  let ε := min (min δ (ρ/3)) (capWidth n)
  have hε : 0 < ε := lt_min (lt_min hδ (by positivity)) (capWidth_pos n)
  have he : ε ≤ capWidth n := min_le_right _ _
  have he' : ε ≤ ρ/3 := (min_le_left _ _).trans (min_le_right _ _)
  have he'' : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨ε,hε,he,?_⟩
  intro m d p q hd hp hq f
  have hp' := hp.weaken he
  have hq' := hq.weaken he
  by_contra! e
  obtain ⟨r,hr,hr'⟩ := exists_between e
  have g := hr'.trans_le (hp.dist_le hq hε.le)
  have pres {u : Fin n → ℝ} (hu : InBox (capWidth n) u) : (tile d u).Nonempty :=
    ⟨_,Or.inl (Or.inl (saved hd hu latch))⟩
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded ((pres hp').image f) (pres hq')
    ((tiled hd hp').1.compact.image f.continuous).isBounded (tiled hd hq').1.compact.isBounded
  have hn : Nearby (f '' tile d p) (tile d q) r := by
    intro x hx
    obtain ⟨y,hy,h'⟩ := exists_dist_lt_of_hausdorffDist_lt hx hr fin
    exact ⟨y,hy,h'.le⟩
  have hn' : Nearby (f.symm '' tile d q) (tile d p) r := by
    apply reciprocal f
    intro y hy
    obtain ⟨x,hx,h'⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hr fin
    exact ⟨x,hx,by rw [dist_comm]; exact h'.le⟩
  have hu := width_bound hd hp hp' hq' hw he' g f hn
    (hs hd hp' hq' f r (g.trans_le he'') hn)
  have hv := width_bound hd hq hq' hp' hw he' g f.symm hn'
    (hs hd hq' hp' f.symm r (g.trans_le he'') hn')
  apply hr'.not_ge
  apply (dist_pi_le_iff (hausdorffDist_nonneg.trans hr.le)).mpr
  intro i
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith only [hv i],hu i⟩

end Dissections.DodecagonPath.Rows
