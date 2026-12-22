module

public import Dissections.Ray

/-!
# Certification of the outer boundary

An outline consists of two chains going from the lowest to the highest
vertex. The right chain is traversed upwards, the left chain downwards.
Horizontal edges are permitted. This argument uses no polygon measure.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set

abbrev Edge (α : Type) := α × α

def chain {α : Type} (b t : α) : List α → List (Edge α)
  | [] => [(b,t)]
  | a :: xs => (b,a) :: chain a t xs

structure Outline (α : Type) where
  bot : α
  top : α
  right : List α
  left : List α

namespace Outline
variable {α β : Type}

def verts (B : Outline α) := B.bot :: B.top :: (B.right ++ B.left)
def up (B : Outline α) := chain B.bot B.top B.right
def down (B : Outline α) := chain B.bot B.top B.left
def edges (B : Outline α) := B.up ++ B.down.map Prod.swap

def map (f : α → β) (B : Outline α) : Outline β :=
  ⟨f B.bot,f B.top,B.right.map f,B.left.map f⟩

@[simp] theorem map_verts (B : Outline α) (f : α → β) :
    (B.map f).verts = B.verts.map f := by simp [map,verts]

theorem map_chain (f : α → β) (a b : α) (xs : List α) :
    chain (f a) (f b) (xs.map f) = (chain a b xs).map (Prod.map f f) := by
  induction xs generalizing a <;> simp_all [chain]

@[simp] theorem map_edges (B : Outline α) (f : α → β) :
    (B.map f).edges = B.edges.map (Prod.map f f) := by
  simp [edges,up,down,map,map_chain,List.map_map]

def hull (B : Outline Plane) := convexHull ℝ {p | p ∈ B.verts}

def rises (L : List (Edge Plane)) := ∀ e ∈ L, e.1 1 ≤ e.2 1

structure Valid (B : Outline Plane) : Prop where
  ascR : rises B.up
  ascL : rises B.down
  supports : ∀ e ∈ B.edges, 0 < side e.1 e.2 0 ∧ ∀ p ∈ B.verts, 0 ≤ side e.1 e.2 p
  low : B.bot 1 < 0
  high : 0 < B.top 1
  bounds : ∀ p ∈ B.verts, B.bot 1 ≤ p 1 ∧ p 1 ≤ B.top 1

def score (p : Plane) (L : List (Edge Plane)) : ℤ :=
  (L.map (fun e => hit p e.1 e.2)).sum

def count (B : Outline Plane) (p : Plane) : ℤ := score p B.edges

theorem count_eq (B : Outline Plane) (p : Plane) :
    B.count p = score p B.up - score p B.down := by
  unfold count edges score
  rw [List.map_append,List.sum_append,List.map_map,sub_eq_add_neg]
  congr 1
  generalize B.down = l
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
    simp [Function.comp,hit_flip p e.1 e.2,add_comm]

theorem endpoints (a b : Plane) (xs : List Plane) {e : Edge Plane}
    (he : e ∈ chain a b xs) :
    e.1 ∈ a :: b :: xs ∧ e.2 ∈ a :: b :: xs := by
  induction xs generalizing a with
  | nil => simp [chain] at he; simp [he]
  | cons x xs ih =>
    rw [chain,List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · have hh := ih x he
      simp only [List.mem_cons] at *
      tauto

theorem endpoint_mem (B : Outline Plane) {e : Edge Plane} (h : e ∈ B.edges) :
    e.1 ∈ B.verts ∧ e.2 ∈ B.verts := by
  rcases List.mem_append.mp h with h|h
  · have hh := endpoints _ _ _ h
    simp only [verts,List.mem_cons,List.mem_append] at *
    tauto
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    have hh := endpoints _ _ _ hu
    simp only [verts,List.mem_cons,List.mem_append,Prod.fst_swap,Prod.snd_swap] at *
    tauto

theorem ordered (a b : Plane) (xs : List Plane) (h : rises (chain a b xs)) :
    a 1 ≤ b 1 := by
  induction xs generalizing a with
  | nil => exact h (a,b) (by simp [chain])
  | cons x xs ih =>
    exact (h (a,x) List.mem_cons_self).trans (ih x (fun e he => h e (List.mem_cons_of_mem _ he)))

theorem out_of_band (p a b : Plane) (xs : List Plane) (h : rises (chain a b xs))
    (ho : p 1 < a 1 ∨ b 1 ≤ p 1) : score p (chain a b xs) = 0 := by
  induction xs generalizing a with
  | nil =>
    have hab := ordered a b [] h
    rcases ho with h|h
    · simp [score,chain,hit,not_le.mpr h,not_le.mpr (h.trans_le hab)]
    · simp [score,chain,hit,hab.trans h,not_lt.mpr h]
  | cons x xs ih =>
    have hax : a 1 ≤ x 1 := h (a,x) List.mem_cons_self
    have hr : rises (chain x b xs) := fun e he => h e (List.mem_cons_of_mem _ he)
    have hxb := ordered _ _ _ hr
    change hit p a x + score p (chain x b xs) = 0
    rcases ho with h|h
    · rw [ih x hr (.inl (h.trans_le hax))]
      simp [hit,not_le.mpr h,not_le.mpr (h.trans_le hax)]
    · rw [ih x hr (.inr h)]
      simp [hit,(hax.trans hxb).trans h,not_lt.mpr (hxb.trans h)]

theorem in_band (p a b : Plane) (xs : List Plane) (h : rises (chain a b xs))
    (ha : a 1 ≤ p 1) (hb : p 1 < b 1) :
    ∃ e ∈ chain a b xs, e.1 1 ≤ p 1 ∧ p 1 < e.2 1 ∧
      score p (chain a b xs) = if 0 < side e.1 e.2 p then 1 else 0 := by
  induction xs generalizing a with
  | nil => exact ⟨(a,b),by simp [chain],ha,hb,by simp [score,chain,hit,ha,hb]⟩
  | cons x xs ih =>
    have hr : rises (chain x b xs) := fun e he => h e (List.mem_cons_of_mem _ he)
    rcases lt_or_ge (p 1) (x 1) with hx|hx
    · refine ⟨(a,x),List.mem_cons_self,ha,hx,?_⟩
      change hit p a x + score p (chain x b xs) = _
      rw [out_of_band p x b xs hr (.inl hx)]
      simp [hit,ha,hx]
    · obtain ⟨e,he,h₁,h₂,h₃⟩ := ih x hr hx
      refine ⟨e,List.mem_cons_of_mem _ he,h₁,h₂,?_⟩
      change hit p a x + score p (chain x b xs) = _
      rw [h₃]
      simp [hit,ha,not_lt.mpr hx]

/-- Intersect an upward segment with the horizontal line through p. -/
theorem intercept {S : Set Plane} (hS : Convex ℝ S) {a b p : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (h₁ : a 1 ≤ p 1) (h₂ : p 1 < b 1) :
    ∃ q ∈ S, q 1 = p 1 ∧ side a b p = (b 1 - a 1) * (q 0 - p 0) := by
  have h : 0 < b 1 - a 1 := sub_pos.mpr (h₁.trans_lt h₂)
  let t := (p 1 - a 1) / (b 1 - a 1)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h₁) h.le,(div_le_one h).2 (by linarith)⟩
  refine ⟨a + t • (b-a),hS.add_smul_mem ha (by simpa using hb) ht,?_,?_⟩ <;>
    simp only [side,t,add_f,smul_f,sub_f] <;> field_simp <;> ring

theorem between {S : Set Plane} (hS : Convex ℝ S) {l r p : Plane}
    (hl : l ∈ S) (hr : r ∈ S) (h₁ : l 1 = p 1) (h₂ : r 1 = p 1)
    (h₃ : l 0 ≤ p 0) (h₄ : p 0 < r 0) : p ∈ S := by
  have h : 0 < r 0 - l 0 := sub_pos.mpr (h₃.trans_lt h₄)
  let t := (p 0 - l 0)/(r 0 - l 0)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h₃) h.le,(div_le_one h).2 (by linarith)⟩
  have hh : l + t • (r-l) = p := by
    apply xy_ext
    · simp only [t,add_f,smul_f,sub_f]; field_simp; ring
    · simp [h₁,h₂]
  rw [← hh]
  exact hS.add_smul_mem hl (by simpa using hr) ht

theorem count_spec {B : Outline Plane} (h : B.Valid) (p : Plane) :
    B.count p ≤ 1 ∧ (0 < B.count p → p ∈ B.hull) ∧
      (p ∈ interior B.hull → B.count p = 1) := by
  have hband (hp : p ∈ interior B.hull) : B.bot 1 < p 1 ∧ p 1 < B.top 1 := by
    have ha : 0 < side B.bot (xy (B.bot 0+1) (B.bot 1)) 0 := by
      simpa [side] using h.low
    have hb : 0 < side B.top (xy (B.top 0-1) (B.top 1)) 0 := by
      simpa [side] using h.high
    have le₁ := strict_on_interior ha (side_hull _ _ (s := {z | z ∈ B.verts})
      (fun z hz => by simpa [side] using (h.bounds z hz).1)) hp
    have le₂ := strict_on_interior hb (side_hull _ _ (s := {z | z ∈ B.verts})
      (fun z hz => by simpa [side] using (h.bounds z hz).2)) hp
    simp [side] at le₁ le₂
    exact ⟨le₁,le₂⟩
  rw [count_eq, up, down]
  by_cases h' : B.bot 1 ≤ p 1 ∧ p 1 < B.top 1
  · obtain ⟨r,hr,hra,hrb,hrv⟩ := in_band p _ _ _ h.ascR h'.1 h'.2
    obtain ⟨l,hl,hla,hlb,hlv⟩ := in_band p _ _ _ h.ascL h'.1 h'.2
    rw [hrv,hlv]
    have hh : r ∈ B.edges := List.mem_append_left _ hr
    have gg : l.swap ∈ B.edges := List.mem_append_right _ (List.mem_map_of_mem hl)
    refine ⟨by split_ifs <;> omega, ?_, ?_⟩
    · intro hpos
      have hs : 0 < side r.1 r.2 p ∧ side l.1 l.2 p ≤ 0 := by
        split_ifs at hpos <;> first | omega | constructor <;> linarith
      have hm (z : Plane) (hz : z ∈ B.verts) : z ∈ B.hull :=
        subset_convexHull ℝ {x | x ∈ B.verts} hz
      have hcv : Convex ℝ B.hull := convex_convexHull ℝ _
      obtain ⟨x,hx,xe,xx⟩ := intercept hcv (hm _ (B.endpoint_mem gg).2)
        (hm _ (B.endpoint_mem gg).1) hla hlb
      obtain ⟨y,hy,ye,yy⟩ := intercept hcv (hm _ (B.endpoint_mem hh).1)
        (hm _ (B.endpoint_mem hh).2) hra hrb
      apply between hcv hx hy xe ye
      · by_contra! bad
        have hw := mul_pos (sub_pos.mpr (hla.trans_lt hlb)) (sub_pos.mpr bad)
        exact (not_lt_of_ge hs.2) (xx.symm ▸ hw)
      · by_contra! bad
        have hw := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hra.trans_lt hrb)).le
          (sub_nonpos.mpr bad)
        exact (not_lt_of_ge hw) (yy ▸ hs.1)
    · intro hp
      have hs (e : Edge Plane) (he : e ∈ B.edges) : 0 < side e.1 e.2 p :=
        strict_on_interior (h.supports e he).1 (side_hull e.1 e.2
          (s := {x | x ∈ B.verts}) (h.supports e he).2) hp
      have hl' : 0 < side l.2 l.1 p := hs _ gg
      rw [side_flip] at hl'
      rw [ite_eq_left (hs _ hh),ite_eq_right (by linarith : ¬0 < side l.1 l.2 p)]
      decide
  · have hout : p 1 < B.bot 1 ∨ B.top 1 ≤ p 1 := by
      by_contra! hn
      exact h' hn
    rw [out_of_band p _ _ _ h.ascR hout, out_of_band p _ _ _ h.ascL hout]
    exact ⟨by decide, by omega, fun hp => False.elim (h' ⟨(hband hp).1.le,(hband hp).2⟩)⟩

end Outline
end Dissections
