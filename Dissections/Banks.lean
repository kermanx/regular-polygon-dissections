module

public import Dissections.ChainRegion
public import Dissections.Peeling

/-! # Both sides of the chain remain accessible -/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family.Chain
open Set Metric Slivers

def bank := {x | level x < 1/6 ∧ |offset x| < level x / 2}
def rail (t : ℝ) := 11/24*t

variable {n : ℕ} {p : Fin n → ℝ} {x : Plane} {t u : ℝ} {A : Set Plane}

theorem bank_iff : point t u ∈ bank ↔ t < 1/6 ∧ |u| < t/2 := by
  simp only [bank,mem_ofPred_eq,level_point,offset_point]

theorem open_bank : IsOpen bank :=
  (isOpen_lt continuous_level continuous_const).inter
    (isOpen_lt continuous_offset.abs (continuous_level.div_const _))

theorem bank_in : bank ⊆ interior (chip (2/5)) := by
  intro x hx
  rw [← recover x]
  exact inside (by linarith only [hx.1]) (by linarith only [hx.2,le_abs_self (offset x)])
    (by linarith only [hx.2,neg_le_abs (offset x)])

theorem row_in (hp : InBox (capWidth n) p) (hx : x ∈ row p) (he : x ≠ triangle.a) :
    x ∈ bank := by
  obtain ⟨ht,hu⟩ := (row_coords hp).mp hx
  have h := ht.1.lt_of_ne (Ne.symm fun g => he (at_tip hp hx g))
  exact ⟨by linarith only [ht.2],by linarith only [hu,profile_slope hp ht,h]⟩

theorem rail_in (hp : InBox (capWidth n) p) (ht : t ∈ Ioo (0:ℝ) (1/6))
    (hu : |u| = rail t) : point t u ∈ bank \ row p := by
  rw [rail] at hu
  refine ⟨bank_iff.mpr ⟨ht.2,by linarith only [hu,ht.1]⟩,fun h => ?_⟩
  obtain ⟨hi,hj⟩ := (row_iff hp).mp h
  linarith only [profile_slope hp hi,hu,hj,ht.1]

theorem tip_limit (hp : InBox (capWidth n) p) : triangle.a ∈ closure (bank \ row p) := by
  have m : MapsTo (fun t => point t (rail t)) (Ioo 0 (1/6)) (bank \ row p) :=
    fun _ h => rail_in hp h (abs_of_pos (by unfold rail; exact mul_pos (by norm_num) h.1))
  have c : Continuous (fun t => point t (rail t)) := continuous_point continuous_id
    (continuous_const.mul continuous_id)
  have h : (0:ℝ) ∈ closure (Ioo 0 (1/6)) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1/6)]
    exact ⟨le_rfl,by norm_num⟩
  simpa only [rail,mul_zero,at_zero] using m.closure c h

theorem edge_limit (hp : InBox (capWidth n) p) : edge p ⊆ closure (bank \ row p) := by
  intro x hx
  by_cases e : x = triangle.a
  · rw [e]; exact tip_limit hp
  have hb := row_in hp (edge_sub hp hx) e
  let t := level x
  let u := offset x
  have a : t < 1/6 := hb.1
  have b : |u| < t/2 := hb.2
  have c : |u| = profile p t := hx.2
  have at_right (f : ℝ → ℝ) (hf : Continuous f) (eg : f |u| = u)
      (ev : ∀ v, 0 ≤ v → |f v| = v) : x ∈ closure (bank \ row p) := by
    have m : MapsTo (fun v => point t (f v)) (Ioo |u| (t/2)) (bank \ row p) := by
      intro v hv
      have h := ev v ((abs_nonneg u).trans hv.1.le)
      refine ⟨bank_iff.mpr ⟨a,h.trans_lt hv.2⟩,fun z => ?_⟩
      exact hv.1.not_ge (c ▸ h ▸ ((row_iff hp).mp z).2)
    have h : |u| ∈ closure (Ioo |u| (t/2)) := by
      rw [closure_Ioo b.ne]
      exact ⟨le_rfl,b.le⟩
    have hr := m.closure (continuous_point continuous_const hf) h
    change point t (f |u|) ∈ _ at hr
    rw [eg] at hr
    exact (recover x) ▸ hr
  rcases le_total 0 u with h|h
  · exact at_right id continuous_id (abs_of_nonneg h) (fun _ => abs_of_nonneg)
  exact at_right Neg.neg continuous_id.neg (by rw [abs_of_nonpos h,neg_neg])
    (fun v hv => by rw [abs_neg,abs_of_nonneg hv])

theorem off_axis (p : Fin n → ℝ) (h : t ∉ spanAxis) : profile p t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [tent_off (le_of_not_gt fun e => h (within e.le)),mul_zero]

theorem inside_row (hp : InBox (capWidth n) p) (h : |offset x| < profile p (level x)) :
    x ∈ interior (row p) := by
  let S := {x | |offset x| < profile p (level x)}
  have ho : IsOpen S := isOpen_lt continuous_offset.abs
    ((continuous_profile p).comp continuous_level)
  have hs : S ⊆ row p := by
    intro z hz
    apply (row_coords hp).mpr
    change |offset z| < profile p (level z) at hz
    refine ⟨?_,hz.le⟩
    by_contra en
    rw [off_axis p en] at hz
    exact (abs_nonneg _).not_gt hz
  exact interior_maximal hs ho h

theorem outside_row (hp : InBox (capWidth n) p) (hx : x ∈ closure (A \ row p)) :
    profile p (level x) ≤ |offset x| := by
  apply le_of_not_gt
  intro h
  have hs : A \ row p ⊆ (interior (row p))ᶜ :=
    fun _ e h' => e.2 (interior_subset h')
  exact closure_minimal hs isOpen_interior.isClosed_compl hx (inside_row hp h)

theorem boundary (hp : InBox (capWidth n) p) :
    closure (A \ row p) ∩ row p ⊆ edge p := by
  rintro x ⟨hx,hm⟩
  obtain ⟨a,b⟩ := (row_coords hp).mp hm
  exact ⟨a,b.antisymm (outside_row hp hx)⟩

theorem remainder (hp : InBox (capWidth n) p) (ha : Polygonal A)
    (hc : IsPreconnected A) (hr : row p ⊆ A) (hb : bank ⊆ A) :
    IsPreconnected (closure (A \ row p)) := by
  obtain ⟨_,he,_⟩ := ha.remove (poly hp) hr
  exact connected_remainder hc isClosed_closure (poly hp).closed (edge_connected hp)
    he (boundary hp) ((edge_limit hp).trans (closure_mono (sdiff_subset_sdiff_left hb)))
    ⟨_,first p⟩

theorem connected (hp : InBox (capWidth n) p) : IsPreconnected (row p) := by
  apply isPreconnected_of_forall triangle.a
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have tx := (tips (site i) (pitch_pos n) (spread_pos hp i)).2.1
  change point (site i) (spread p i) ∈ piece p i at tx
  have ht : |site i-site i| ≤ pitch n := by rw [sub_self,abs_zero]; exact (pitch_pos n).le
  have te : point (site i) (spread p i) ∈ edge p := by
    rw [on_edge,profile_on p ht,tent_on ht,abs_of_pos (spread_pos hp i)]
    exact ⟨within ht,by simp⟩
  exact ⟨edge p ∪ piece p i,union_subset (edge_sub hp) (subset_iUnion _ i),
    Or.inl (first p),Or.inr hi,IsPreconnected.union _ te tx (edge_connected hp)
      (convex_kite _ (pitch_pos n) (spread_pos hp i)).isPreconnected⟩

end Dissections.Dodecagon.Family.Chain
