module

public import Dissections.Layers

/-!
# A stack of n independently adjustable layers

The first coordinate changes the longest selected diameter. Subsequent
ones lie in a strictly smaller radial interval. Restricting the common
side length of the parameter cube keeps the layers uniformly separated.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

def InBox {n : ℕ} (r : ℝ) (p : Fin n → ℝ) : Prop := ∀ i, p i ∈ Icc (0 : ℝ) r

theorem InBox.weaken {r s : ℝ} {n : ℕ} {p : Fin n → ℝ}
    (h : InBox r p) (hr : r ≤ s) : InBox s p :=
  fun i => ⟨(h i).1,(h i).2.trans hr⟩

theorem InBox.dist_le {r : ℝ} {n : ℕ} {p q : Fin n → ℝ}
    (hp : InBox r p) (hq : InBox r q) (hr : 0 ≤ r) : dist p q ≤ r := by
  apply (dist_pi_le_iff hr).mpr
  intro i
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [(hp i).1,(hp i).2,(hq i).1,(hq i).2]

namespace Dodecagon.Family

/-- The parameter width is hL in absolute distance. All layers lie
under b and the common half-cap. Their top two h-units are left clear. -/
structure Stack (n : ℕ) (b h : ℝ) where
  pos : 0 < h * length
  sizes : (Fin n → ℝ) → Finset ℝ
  keep : (Fin n → ℝ) → Set Plane
  take : (Fin n → ℝ) → Set Plane
  ok : ∀ p, InBox (h*length) p → Selection b (sizes p) (keep p) (take p)
  number : ∀ p, InBox (h*length) p → (sizes p).card = n
  bound : ∀ p, InBox (h*length) p → ∀ d ∈ sizes p,
    d ∈ Ioo (0 : ℝ) (min b (1/2)*length)
  within : ∀ p, InBox (h*length) p → take p ⊆ chip (min b (1/2) - 2*h)
  distinguish : ∀ p q, InBox (h*length) p → InBox (h*length) q → sizes p = sizes q → p = q
  upper : ∀ p q, InBox (h*length) p → InBox (h*length) q → ∀ r : ℝ, 0 ≤ r →
    (∀ i, |p i-q i| ≤ r) → Nearby (keep p) (keep q) r ∧ Nearby (take p) (take q) r
  lower : ∀ p q, InBox (h*length) p → InBox (h*length) q → ∀ r : ℝ, 0 ≤ r → r < h*length →
    Nearby (take p) (take q) r → ∀ i, p i - q i ≤ r

theorem Stack.empty {b k : ℝ} (hb : 0 < b) (hu : b ≤ 1) (hk : 0 < k) : Nonempty (Stack 0 b k) := by
  refine ⟨⟨mul_pos hk equilateral.1,fun _ => ∅,fun _ => chip b,fun _ => ∅,
    fun _ _ => empty_selection hb hu,fun _ _ => rfl,by simp,
    fun _ _ => empty_subset _,fun _ _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ _ hr _ => ⟨Nearby.refl _ hr,Nearby.refl _ hr⟩,
    fun _ _ _ _ _ _ _ _ i => Fin.elim0 i⟩⟩

theorem Stack.one {b k : ℝ} (hb : 0 < b) (hu : b ≤ 1) (hk : 0 < k)
    (room : 4*k ≤ min b (1/2)) : Nonempty (Stack 1 b k) := by
  let w := k * length
  let m := min b (1/2)
  have m₁ : m ≤ b := min_le_left _ _
  have m₂ : m ≤ 1/2 := min_le_right _ _
  let a := fun p : Fin 1 → ℝ => level (m - 3*k) (p 0)
  have h (p : Fin 1 → ℝ) (hp : InBox w p) : 0 < a p ∧ a p ≤ m - 2*k := by
    obtain ⟨hl,hh⟩ := level_bounds hk (hp 0).1 (hp 0).2 m
    exact ⟨lt_of_le_of_lt (sub_nonneg.mpr room) hl,hh⟩
  refine ⟨⟨mul_pos hk equilateral.1,fun p => {a p * length},fun p => band (a p) b,fun p => chip (a p),
    ?_,fun _ _ => Finset.card_singleton _,?_,?_,?_,?_,?_⟩⟩
  · intro p hp
    obtain ⟨hl,hh⟩ := h p hp
    exact first_selection hl (by linarith) hu (by linarith)
  · intro p hp d hd
    obtain rfl := Finset.mem_singleton.mp hd
    exact ⟨mul_pos (h p hp).1 equilateral.1,
      mul_lt_mul_of_pos_right (show a p < m by linarith [(h p hp).2]) equilateral.1⟩
  · intro p hp
    exact triangle.cap_mono (h p hp).1 (h p hp).2
  · intro p q _ _ he
    have he' : a p * length = a q * length := Finset.singleton_inj.mp he
    simp only [a,level_length,add_right_inj] at he'
    funext i
    simpa only [Subsingleton.elim i 0] using he'
  · intro p q _ _ r hr h
    have he : |a p - a q| * length ≤ r := by rw [level_diff]; exact h 0
    exact ⟨band_move hb hb he (by simpa using hr), chip_move hr he⟩
  · intro p q hp hq r _ _ hn i
    have he := signed_change (h p hp).1 (h q hq).1 (triangle.cap (a p)).member_b
      (Subset.refl _) hn
    rw [show i = 0 from Subsingleton.elim _ _]
    simp only [a,level_length] at he
    linarith

theorem largest_unique {x y : ℝ} {U V : Finset ℝ}
    (hx : ∀ u ∈ U, u < x) (hy : ∀ v ∈ V, v < y) (h : insert x U = insert y V) :
    x = y ∧ U = V := by
  have h₁ : x ≤ y := by
    have hh : x ∈ insert y V := h ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hh).elim le_of_eq (fun h => (hy _ h).le)
  have h₂ : y ≤ x := by
    have hh : y ∈ insert x U := h.symm ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hh).elim le_of_eq (fun h => (hx _ h).le)
  obtain rfl := le_antisymm h₁ h₂
  have hx' : x ∉ U := fun h => (hx _ h).false
  have hy' : x ∉ V := fun h => (hy _ h).false
  refine ⟨rfl,?_⟩
  simpa only [Finset.erase_insert hx',Finset.erase_insert hy'] using
    congrArg (fun W : Finset ℝ => W.erase x) h

end Dodecagon.Family
end Dissections
