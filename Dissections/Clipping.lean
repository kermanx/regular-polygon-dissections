module

public import Dissections.Polygonal

/-!
# Exact clipping, including coincidences and holes

A cut belongs to neither open side of its line. We therefore assemble
closed triangles, keeping track of disjoint *interiors*. On subtraction
this gives the closure of the set difference, even if the supplied
polygons have common edges or touch at a point.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set

theorem Polygonal.fold {P : Set Plane → Prop} {S : Set Plane} (h : Polygonal S)
    (e : P ∅) (b : ∀ T : Tri Plane, T.good → P T.region)
    (j : ∀ {A B}, Polygonal A → Polygonal B → Apart A B → P A → P B → P (A ∪ B)) : P S := by
  obtain ⟨L,hv,hn,rfl⟩ := h
  induction L with
  | nil =>
    rwa [show Patch.region ([] : Patch Plane) = ∅ by ext; simp [Patch.region]]
  | cons T L ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp hn
    have ht := hv T List.mem_cons_self
    have hL : Patch.valid L := fun U hu => hv U (List.mem_cons_of_mem _ hu)
    have hd : Apart T.region (Patch.region L) := by
      clear ih hn hv hL hl
      induction L with
      | nil => simp [Apart,show Patch.region ([] : Patch Plane) = ∅ by ext; simp [Patch.region]]
      | cons U L ih =>
        rw [Patch.union_cons]
        exact Apart.join (hp U List.mem_cons_self) (ih fun V hv =>
          hp V (List.mem_cons_of_mem _ hv)) U.compact.isClosed
    rw [Patch.union_cons]
    exact j (.tri ht) ⟨L,hL,hl,rfl⟩ hd (b T ht) (ih hL hl)

namespace Clip

def Split (u v : Plane) (S : Set Plane) : Prop :=
  ∃ A B, Polygonal A ∧ Polygonal B ∧ S = A ∪ B ∧
    (∀ p ∈ A, 0 ≤ side u v p) ∧ (∀ p ∈ B, side u v p ≤ 0)

theorem Split.join {u v : Plane} {S T : Set Plane}
    (h : Split u v S) (g : Split u v T) (hd : Apart S T) : Split u v (S ∪ T) := by
  obtain ⟨A,B,ha,hb,rfl,ap,bn⟩ := h
  obtain ⟨C,D,hc,hd',rfl,cp,dn⟩ := g
  refine ⟨A ∪ C,B ∪ D,ha.union hc (hd.smaller subset_union_left subset_union_left),
    hb.union hd' (hd.smaller subset_union_right subset_union_right),by ac_rfl,?_,?_⟩
  · exact fun p hp => hp.elim (ap p) (cp p)
  · exact fun p hp => hp.elim (bn p) (dn p)

theorem Split.pos {u v a b c : Plane} (h : 0 < side a b c)
    (ha : 0 ≤ side u v a) (hb : 0 ≤ side u v b) (hc : 0 ≤ side u v c) :
    Split u v (Tri.mk a b c).region := by
  have hg : (Tri.mk a b c).good := h
  refine ⟨_,∅,.tri hg,.empty,(union_empty _).symm,side_hull _ _ ?_,by simp⟩
  simp [ha,hb,hc]

theorem Split.neg {u v a b c : Plane} (h : 0 < side a b c)
    (ha : side u v a ≤ 0) (hb : side u v b ≤ 0) (hc : side u v c ≤ 0) :
    Split u v (Tri.mk a b c).region := by
  have hg : (Tri.mk a b c).good := h
  have hh : ∀ p ∈ (Tri.mk a b c).region, 0 ≤ side v u p := by
    refine side_hull _ _ ?_
    simp [side_flip u v,ha,hb,hc]
  refine ⟨∅,_,.empty,.tri hg,(empty_union _).symm,by simp,?_⟩
  intro p hp
  simpa only [side_flip u v,neg_nonneg] using hh p hp

def cross (a b : ℝ) := (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)

theorem crossing {a b : ℝ} (h : cross a b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t)*a + t*b = 0 := by
  have hn : a-b ≠ 0 := by rcases h with h|h <;> linarith
  refine ⟨a/(a-b),?_,?_,by field_simp; ring⟩
  · rcases h with h|h
    · exact div_pos_of_neg_of_neg h.1 (by linarith)
    · exact div_pos h.1 (by linarith)
  · rcases h with h|h
    · exact (div_lt_one_of_neg (by linarith : a-b < 0)).mpr (by linarith)
    · exact (div_lt_one (by linarith : 0 < a-b)).mpr (by linarith)

def score (u v p : Plane) : ℕ := if side u v p = 0 then 0 else 1

/-- Cut an edge of opposite signs. Each descendant has one fewer
vertex off the cutting line. No division takes place on a collinear edge. -/
theorem triangle (u v : Plane) (n : ℕ) :
    ∀ a b c, score u v a + score u v b + score u v c ≤ n →
      0 < side a b c → Split u v (Tri.mk a b c).region := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have edge (a b c : Plane) (hh : score u v a + score u v b + score u v c ≤ n)
        (h : 0 < side a b c) (hx : cross (side u v a) (side u v b)) :
        Split u v (Tri.mk a b c).region := by
      have ha : score u v a = 1 := ite_eq_right (by rcases hx with hx|hx <;> linarith)
      have hb : score u v b = 1 := ite_eq_right (by rcases hx with hx|hx <;> linarith)
      obtain ⟨t,ht,hu,hz⟩ := crossing hx
      have hp : score u v (along a b t) = 0 := by
        unfold score along
        rw [side_combo _ _ _ _ (sub_add_cancel 1 t),hz,ite_eq_left rfl]
      obtain ⟨hl,hr,he,hd⟩ := cut_once h ht hu
      rw [he]
      exact Split.join (ih (n-1) (by omega) _ _ _ (by omega) hl)
        (ih (n-1) (by omega) _ _ _ (by omega) hr) hd
    intro a b c hn hg
    by_cases ab : cross (side u v a) (side u v b)
    · exact edge a b c hn hg ab
    by_cases bc : cross (side u v b) (side u v c)
    · rw [← Tri.cycle b c a]
      exact edge b c a (by omega) (by rwa [← side_cycle]) bc
    by_cases ca : cross (side u v c) (side u v a)
    · rw [Tri.cycle]
      exact edge c a b (by omega) (by rwa [side_cycle]) ca
    have e : ∀ x y z : ℝ, ¬cross x y → ¬cross y z → ¬cross z x →
        (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0) := by
      intro x y z h₁ h₂ h₃
      unfold cross at *
      grind
    rcases e _ _ _ ab bc ca with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
    · exact Split.pos hg ha hb hc
    · exact Split.neg hg ha hb hc

theorem split {S : Set Plane} (hs : Polygonal S) (u v : Plane) : Split u v S := by
  apply hs.fold
  · exact ⟨∅,∅,.empty,.empty,by simp⟩
  · intro T ht
    exact triangle u v _ T.a T.b T.c le_rfl ht
  · exact fun _ _ hd h g => h.join g hd

/-- Keep the pieces rejected by at least one half-plane. The first
rejecting half-plane owns the piece, so the interiors are disjoint. -/
theorem outside (T : Set Plane) (ht : (interior T).Nonempty) (L : List (Plane × Plane))
    (he : ∀ e ∈ L, ∀ p ∈ interior T, 0 < side e.1 e.2 p)
    {S : Set Plane} (hs : Polygonal S) :
    ∃ Y, Polygonal Y ∧ Y ⊆ S ∧ Apart Y T ∧
      ∀ p ∈ S, p ∈ Y ∨ ∀ e ∈ L, 0 ≤ side e.1 e.2 p := by
  induction L generalizing S with
  | nil => exact ⟨∅,.empty,empty_subset _,by simp [Apart],by simp⟩
  | cons e L ih =>
    obtain ⟨A,B,ha,hb,rfl,ap,bn⟩ := split hs e.1 e.2
    have h := he e List.mem_cons_self
    have hd : Apart A B := by
      obtain ⟨q,hq⟩ := ht
      exact disjoint_left.mpr fun _ hx hy =>
        (strict_on_interior (h q hq) ap hx).not_ge (bn _ (interior_subset hy))
    have hbt : Apart B T := disjoint_left.mpr fun _ hx hy =>
      (h _ hy).not_ge (bn _ (interior_subset hx))
    obtain ⟨Y,hy,sub,hyt,hf⟩ := ih (fun f h => he f (List.mem_cons_of_mem _ h)) ha
    refine ⟨Y ∪ B,hy.union hb (hd.smaller sub (Subset.refl _)),
      union_subset_union sub (Subset.refl _),(Apart.join hyt.symm hbt.symm hy.closed).symm,?_⟩
    rintro p (hp|hp)
    · rcases hf p hp with hY|hL
      · exact Or.inl (Or.inl hY)
      · right
        intro f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · exact ap _ hp
        · exact hL f hf
    · exact Or.inl (Or.inr hp)

def Filterable (B : Set Plane) : Prop :=
  ∀ {A}, Polygonal A → ∃ Y, Polygonal Y ∧ Y ⊆ A ∧ Apart Y B ∧ A \ B ⊆ Y

theorem single (T : Tri Plane) (ht : T.good) : Filterable T.region := by
  intro A ha
  have he : ∀ e ∈ T.edges, ∀ p ∈ interior T.region, 0 < side e.1 e.2 p := by
    intro e he p hp
    obtain ⟨h₁,h₂,h₃⟩ := Tri.strict ht hp
    simp only [Tri.edges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact h₃
    · exact h₁
    · exact h₂
  obtain ⟨Y,hy,hs,hd,h⟩ := outside T.region (Tri.hasInterior ht) T.edges he ha
  refine ⟨Y,hy,hs,hd,?_⟩
  rintro p ⟨hp,hn⟩
  refine (h p hp).resolve_right (fun hm => hn ?_)
  exact Tri.mem_of_sides ht (hm (T.b,T.c) (by simp [Tri.edges]))
    (hm (T.c,T.a) (by simp [Tri.edges])) (hm (T.a,T.b) (by simp [Tri.edges]))

theorem filterable {S : Set Plane} (hs : Polygonal S) : Filterable S := by
  apply hs.fold (P := Filterable) _ single
  · intro B C hb _ _ h g A ha
    obtain ⟨Y,hy,ys,hd,hs⟩ := h ha
    obtain ⟨Z,hz,zs,hz',hs'⟩ := g hy
    refine ⟨Z,hz,zs.trans ys,(hd.smaller zs (Subset.refl _)).join hz' hb.closed,?_⟩
    exact fun _ hp => hs' ⟨hs ⟨hp.1,fun h => hp.2 (Or.inl h)⟩,fun h => hp.2 (Or.inr h)⟩
  · intro A ha
    exact ⟨A,ha,Subset.refl _,by simp [Apart],sdiff_subset⟩

end Clip

theorem Polygonal.remove {A B : Set Plane}
    (ha : Polygonal A) (hb : Polygonal B) (hs : B ⊆ A) :
    Polygonal (closure (A \ B)) ∧ A = closure (A \ B) ∪ B ∧ Apart (closure (A \ B)) B := by
  obtain ⟨Y,hy,hY,hd,hs'⟩ := Clip.filterable hb ha
  have he : A = Y ∪ B := by
    apply Subset.antisymm _ (union_subset hY hs)
    intro p hp
    by_cases h : p ∈ B
    · exact Or.inr h
    · exact Or.inl (hs' ⟨hp,h⟩)
  have hc : closure (A \ B) = Y := by rw [he,Polygonal.closure_cut hy hb hd]
  rw [hc]
  exact ⟨hy,he,hd⟩

end Dissections
