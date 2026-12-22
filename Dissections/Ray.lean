module

public import Dissections.Plane

/-!
# Counting intersections with a horizontal ray

At each endpoint the lower height is included and the upper one excluded.
Strict inequalities for the side test send a point on an edge infinitesimally
to the right. Only the values on open interiors will be used for uniqueness.
-/

@[expose] public section
noncomputable section
namespace Dissections

def hit (p a b : Plane) : ℤ :=
  if a 1 ≤ p 1 then
    if p 1 < b 1 ∧ 0 < side a b p then 1 else 0
  else
    if b 1 ≤ p 1 ∧ side a b p < 0 then -1 else 0

theorem hit_flip (p a b : Plane) : hit p b a = -hit p a b := by
  unfold hit
  rw [side_flip]
  by_cases ha : a 1 ≤ p 1 <;> by_cases hb : b 1 ≤ p 1 <;>
    simp [ha, hb, ← not_le] <;> split <;> decide

def turns (p a b c : Plane) := hit p a b + hit p b c + hit p c a

theorem turns_cycle (p a b c : Plane) : turns p a b c = turns p b c a := by
  unfold turns
  omega

/-- If two edges cross the scan line, the one going down cannot give a
negative total. The two real relations are the barycentric identities. -/
private theorem scan {u v w x y z : ℝ}
    (huv : 0 < u + v + w) (he : x * u + y * v + z * w = 0)
    (s : (x ≤ 0 ∧ 0 < y ∧ 0 < z) ∨ (x < 0 ∧ 0 ≤ y ∧ 0 ≤ z))
    (hyz : x < y ∧ x < z) :
    (v < 0 → 0 < w) ∧ (0 < w → 0 ≤ v → 0 ≤ u) := by
  have hx : x ≤ 0 := s.elim (fun h => h.1) (fun h => h.1.le)
  constructor
  · intro hv
    by_contra! hw
    have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr hyz.1) hv
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hyz.2).le hw
    have h₃ := mul_nonpos_of_nonpos_of_nonneg hx huv.le
    linarith only [he,h₁,h₂,h₃]
  · intro hw hv
    by_contra! hu
    rcases s with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
    · linarith only [he, mul_nonneg_of_nonpos_of_nonpos h₁ hu.le,
        mul_nonneg h₂.le hv, mul_pos h₃ hw]
    · linarith only [he, mul_pos_of_neg_of_neg h₁ hu,
        mul_nonneg h₂ hv, mul_nonneg h₃ hw.le]

private theorem scan_score {v w : ℝ} (hv : v < 0 → 0 < w) :
    let s : ℤ := (if 0 < w then 1 else 0) + (if v < 0 then -1 else 0)
    0 ≤ s ∧ (0 < s → 0 < w ∧ 0 ≤ v) ∧ (0 < w → 0 < v → s = 1) := by
  by_cases hw : 0 < w <;> by_cases h : v < 0
  · simp [hw,h,not_lt.mpr h.le]
  · simp [hw,h,le_of_not_gt h]
  · exact False.elim (hw (hv h))
  · simp [hw,h]

/-- The three side tests are the unnormalised barycentric coordinates. -/
def scanOK (p a b c : Plane) : Prop :=
  0 ≤ turns p a b c ∧
  (0 < turns p a b c → 0 ≤ side b c p ∧ 0 ≤ side c a p ∧ 0 ≤ side a b p) ∧
  (0 < side b c p → 0 < side c a p → 0 < side a b p → turns p a b c = 1)

theorem scanOK.cycle {p a b c : Plane} (h : scanOK p b c a) : scanOK p a b c := by
  unfold scanOK at *
  rw [turns_cycle]
  exact ⟨h.1, fun hp => ⟨(h.2.1 hp).2.2,(h.2.1 hp).1,(h.2.1 hp).2.1⟩,
    fun h₁ h₂ h₃ => h.2.2 h₂ h₃ h₁⟩

private theorem scan_relation (p a b c : Plane) :
    (a 1 - p 1) * side b c p + (b 1 - p 1) * side c a p +
      (c 1 - p 1) * side a b p = 0 := by
  unfold side
  ring

private theorem one_low {p a b c : Plane} (h : 0 < side a b c)
    (ha : a 1 ≤ p 1) (hb : p 1 < b 1) (hc : p 1 < c 1) : scanOK p a b c := by
  have hh : 0 < side b c p + side c a p + side a b p := by rwa [area_sum]
  obtain ⟨h₁,h₂⟩ := scan hh (scan_relation p a b c)
    (.inl ⟨sub_nonpos.mpr ha,sub_pos.mpr hb,sub_pos.mpr hc⟩) (by constructor <;> linarith)
  have h₃ := scan_score h₁
  have hs : turns p a b c = (if 0 < side a b p then 1 else 0) +
      (if side c a p < 0 then -1 else 0) := by
    simp [turns,hit,ha,hb,not_le.mpr hb,not_le.mpr hc]
  unfold scanOK
  rw [hs]
  refine ⟨h₃.1,fun hp => ?_, fun _ hca hab => h₃.2.2 hab hca⟩
  obtain ⟨hw,hv⟩ := h₃.2.1 hp
  exact ⟨h₂ hw hv,hv,hw.le⟩

private theorem one_high {p a b c : Plane} (h : 0 < side a b c)
    (ha : p 1 < a 1) (hb : b 1 ≤ p 1) (hc : c 1 ≤ p 1) : scanOK p a b c := by
  have hh : 0 < side b c p + side a b p + side c a p := by
    rw [add_right_comm, area_sum]; exact h
  have hr : (p 1 - a 1) * side b c p + (p 1 - c 1) * side a b p +
      (p 1 - b 1) * side c a p = 0 := by linarith only [scan_relation p a b c]
  obtain ⟨h₁,h₂⟩ := scan hh hr
    (.inr ⟨sub_neg.mpr ha,sub_nonneg.mpr hc,sub_nonneg.mpr hb⟩) (by constructor <;> linarith)
  have h₃ := scan_score h₁
  have hs : turns p a b c = (if 0 < side c a p then 1 else 0) +
      (if side a b p < 0 then -1 else 0) := by
    simp [turns,hit,ha,hb,hc,not_le.mpr ha,not_lt.mpr hc,add_comm]
  unfold scanOK
  rw [hs]
  refine ⟨h₃.1,fun hp => ?_,fun _ hca hab => h₃.2.2 hca hab⟩
  obtain ⟨hw,hv⟩ := h₃.2.1 hp
  exact ⟨h₂ hw hv,hw.le,hv⟩

theorem scan_triangle (p a b c : Plane) (h : 0 < side a b c) : scanOK p a b c := by
  have h' : 0 < side b c a := by rwa [← side_cycle]
  have h'' : 0 < side c a b := by rwa [side_cycle]
  rcases le_or_gt (a 1) (p 1) with ha|ha <;>
    rcases le_or_gt (b 1) (p 1) with hb|hb <;>
    rcases le_or_gt (c 1) (p 1) with hc|hc
  · have ht : turns p a b c = 0 := by
      simp [turns,hit,ha,hb,hc,not_lt.mpr ha,not_lt.mpr hb,not_lt.mpr hc]
    refine ⟨ht.ge, by omega, ?_⟩
    intro h₁ h₂ h₃
    have h₄ := sub_nonpos.mpr ha
    -- All three vertices could have the same height only at area zero.
    by_cases E : a 1 = p 1 ∧ b 1 = p 1 ∧ c 1 = p 1
    · simp [side,E.1,E.2.1,E.2.2] at h
    have e := scan_relation p a b c
    have b₁ := mul_nonpos_of_nonpos_of_nonneg h₄ h₁.le
    have b₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) h₂.le
    have b₃ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) h₃.le
    apply False.elim
    apply E
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (by linarith only [e,b₁,b₂,b₃] :
      (a 1 - p 1) * side b c p = 0)).resolve_right h₁.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp (by linarith only [e,b₁,b₂,b₃] :
      (b 1 - p 1) * side c a p = 0)).resolve_right h₂.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp (by linarith only [e,b₁,b₂,b₃] :
      (c 1 - p 1) * side a b p = 0)).resolve_right h₃.ne')⟩
  · exact (one_high h'' hc ha hb).cycle.cycle
  · exact (one_high h' hb hc ha).cycle
  · exact one_low h ha hb hc
  · exact one_high h ha hb hc
  · exact (one_low h' hb hc ha).cycle
  · exact (one_low h'' hc ha hb).cycle.cycle
  · have ht : turns p a b c = 0 := by
      simp [turns,hit,not_le.mpr ha,not_le.mpr hb,not_le.mpr hc]
    refine ⟨ht.ge, by omega, ?_⟩
    intro h₁ h₂ h₃
    linarith only [scan_relation p a b c,mul_pos (sub_pos.mpr ha) h₁,
      mul_pos (sub_pos.mpr hb) h₂,mul_pos (sub_pos.mpr hc) h₃]

end Dissections
