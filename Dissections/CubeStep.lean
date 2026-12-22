module

public import Dissections.CubeLayers

/-!
# Induction on the dimension

The new band begins at x = min(b, 1/2) − 4k. The preceding stack
fits inside the cap at x − 2k, so the metric gap is at least kL.
All layers have the same freedom of movement, regardless of depth.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family
open Set Metric

theorem Stack.extend {n : ℕ} (hn : 0 < n) {b k : ℝ} (hb : 0 < b) (hu : b ≤ 1)
    (hk : 0 < k) (room : 8*k ≤ min b (1/2))
    (S : Stack n (min b (1/2)-4*k) k) : Nonempty (Stack (n+1) b k) := by
  let m := min b (1/2)
  have m₁ : m ≤ b := min_le_left _ _
  have m₂ : m ≤ 1/2 := min_le_right _ _
  change 8*k ≤ m at room
  let x := m-4*k
  have hx : 0 < x := by unfold x; linarith
  have hx' : 0 < x - 2*k := by unfold x; linarith
  have hx₀ : min x (1/2) = x := min_eq_left (by unfold x; linarith)
  let w := k * length
  let a := fun p : Fin (n+1) → ℝ => level (m-3*k) (p 0)
  let t := fun p : Fin (n+1) → ℝ => fun i : Fin n => p i.succ
  let D := fun p => a p * length
  have h (p : Fin (n+1) → ℝ) (hp : InBox w p) : x < a p ∧ a p ≤ m-2*k :=
    level_bounds hk (hp 0).1 (hp 0).2 m
  have ha (p) (hp : InBox w p) : 0 < a p := hx.trans (h p hp).1
  have ht (p) (hp : InBox w p) : InBox w (t p) := fun i => hp i.succ
  have hd (p) (hp : InBox w p) (d) (hd : d ∈ S.sizes (t p)) : d < D p := by
    apply lt_trans (S.bound _ (ht p hp) _ hd).2
    exact mul_lt_mul_of_pos_right ((min_le_left x _).trans_lt (h p hp).1) equilateral.1
  have hn' (p) (hp : InBox w p) : D p ∉ S.sizes (t p) := fun hm => (hd p hp _ hm).false
  have sub (p) (hp : InBox w p) : S.take (t p) ⊆ chip (x-2*k) := by
    have h₁ : S.take (t p) ⊆ chip (min x (1/2)-2*k) := S.within _ (ht p hp)
    rwa [hx₀] at h₁
  refine ⟨⟨S.pos,fun p => insert (D p) (S.sizes (t p)),
    fun p => band (a p) b ∪ S.keep (t p), fun p => band x (a p) ∪ S.take (t p),
    ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p hp
    have hn₀ := Finset.card_pos.mp (show 0 < (S.sizes (t p)).card by
      rw [S.number _ (ht p hp)]; exact hn)
    have h₁ := (h p hp).2
    exact add_band hx (h p hp).1 (by linarith) hu (by linarith)
      hn₀ (hn' p hp) (S.ok _ (ht p hp))
  · intro p hp
    rw [Finset.card_insert_of_notMem (hn' p hp),S.number _ (ht p hp)]
  · intro p hp d hm
    have hu₀ : D p < m * length :=
      mul_lt_mul_of_pos_right (by linarith [(h p hp).2] : a p < m) equilateral.1
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact ⟨mul_pos (ha p hp) equilateral.1,hu₀⟩
    · exact ⟨(S.bound _ (ht p hp) d hm).1,(hd p hp _ hm).trans hu₀⟩
  · intro p hp
    exact union_subset ((band_sub hx (h p hp).1).trans (triangle.cap_mono (ha p hp) (h p hp).2))
      ((sub p hp).trans (triangle.cap_mono hx' (by unfold x m; linarith)))
  · intro p q hp hq he
    obtain ⟨h₁,h₂⟩ := largest_unique (hd p hp) (hd q hq) he
    have he' := S.distinguish _ _ (ht p hp) (ht q hq) h₂
    simp only [D,a,level_length,add_right_inj] at h₁
    exact funext (Fin.forall_fin_succ.mpr ⟨h₁,fun i => congrFun he' i⟩)
  · intro p q hp hq r hr he
    have h₁ : |a p - a q| * length ≤ r := by rw [level_diff]; exact he 0
    obtain ⟨h₂,h₃⟩ := S.upper _ _ (ht p hp) (ht q hq) r hr (fun i => he i.succ)
    exact ⟨(band_move hb hb h₁ (by simpa using hr)).union h₂,
      (band_move (ha p hp) (ha q hq) (by simpa using hr) h₁).union h₃⟩
  · intro p q hp hq r hr hr' he
    have sep (u v) (hu : InBox w u) (hv : InBox w v) :
        ∀ y ∈ band x (a u), ∀ z ∈ S.take (t v), r < dist y z :=
      fun y hy z hz => hr'.trans_le
        (layer_distance hx' hx (h u hu).1 hk (by linarith) y hy z (sub v hv hz))
    obtain ⟨h₁,h₂⟩ := he.split (sep p q hp hq) (sep q p hq hp)
    refine Fin.forall_fin_succ.mpr ⟨?_,
      fun i => S.lower _ _ (ht p hp) (ht q hq) r hr hr' h₂ i⟩
    have change₀ := signed_change (ha p hp) (ha q hq)
      (Or.inl ((triangle.cap (a p)).band₁ (x/a p)).member_b)
      (band_sub hx (h q hq).1) h₁
    simp only [a,level_length] at change₀
    linarith

theorem exists_stack (n : ℕ) {b k : ℝ} (hb : 0 < b) (hu : b ≤ 1) (hk : 0 < k)
    (hr : 4 * n * k ≤ min b (1/2)) : Nonempty (Stack n b k) := by
  induction n generalizing b with
  | zero => exact Stack.empty hb hu hk
  | succ n ih =>
    rcases n.eq_zero_or_pos with h|h
    · subst n
      apply Stack.one hb hu hk
      simpa using hr
    · rw [Nat.cast_succ] at hr
      have hh : (1:ℝ) ≤ n := by exact_mod_cast h
      have room : 8*k ≤ min b (1/2) := by nlinarith
      have hm := min_le_right b ((1:ℝ)/2)
      obtain ⟨S⟩ := ih (b := min b (1/2)-4*k) (by linarith) (by linarith)
        (le_min (by linarith) (by linarith))
      exact S.extend h hb hu hk room

end Dissections.Dodecagon.Family
