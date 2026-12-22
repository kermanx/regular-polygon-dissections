module

public import Dissections.Assembly

/-!
# Exact cancellation of seams

A zero-area triangle is a relation between a segment and its two subsegments.
We may add such relations to the edge list without changing its ray count.
The order test used for sorting is irrelevant for soundness.
-/

@[expose] public section
noncomputable section
namespace Dissections

private theorem straight_scan {a b c p : Plane} (h : side a b c = 0)
    (ha : a 1 ≤ p 1) (hb : p 1 < b 1) (hc : p 1 < c 1) :
    turns p a b c = 0 := by
  have hlin : (b 1 - a 1) * side a c p = (c 1 - a 1) * side a b p := by
    unfold side at *
    linear_combination -(p 1 - a 1) * h
  have he : 0 < side a c p ↔ 0 < side a b p := by
    rw [← mul_pos_iff_of_pos_left (sub_pos.mpr (ha.trans_lt hb)), hlin,
      mul_pos_iff_of_pos_left (sub_pos.mpr (ha.trans_lt hc))]
  unfold turns hit
  simp only [side_flip a c p, neg_lt_zero, he]
  simp [ha,hb,not_le.mpr hb,not_le.mpr hc]
  split <;> decide

private theorem straight_one {a b c p : Plane} (h : side a b c = 0)
    (ha : p 1 < a 1) (hb : b 1 ≤ p 1) (hc : c 1 ≤ p 1) :
    turns p a b c = 0 := by
  have hlin : (a 1 - b 1) * side c a p = (a 1 - c 1) * side b a p := by
    unfold side at *
    linear_combination -(p 1 - a 1) * h
  have he : 0 < side c a p ↔ 0 < side b a p := by
    rw [← mul_pos_iff_of_pos_left (sub_pos.mpr (hb.trans_lt ha)),hlin,
      mul_pos_iff_of_pos_left (sub_pos.mpr (hc.trans_lt ha))]
  unfold turns hit
  simp only [side_flip b a p,neg_lt_zero,he]
  simp [ha,hb,hc,not_le.mpr ha,not_lt.mpr hc]
  split <;> decide

theorem straight {a b c : Plane} (p : Plane) (h : side a b c = 0) :
    turns p a b c = 0 := by
  have h' : side b c a = 0 := by rwa [← side_cycle]
  have h'' : side c a b = 0 := by rwa [side_cycle]
  rcases le_or_gt (a 1) (p 1) with ha|ha <;>
    rcases le_or_gt (b 1) (p 1) with hb|hb <;>
    rcases le_or_gt (c 1) (p 1) with hc|hc
  · simp [turns,hit,ha,hb,hc,not_lt.mpr ha,not_lt.mpr hb,not_lt.mpr hc]
  · rw [turns_cycle,turns_cycle]; exact straight_one h'' hc ha hb
  · rw [turns_cycle]; exact straight_one h' hb hc ha
  · exact straight_scan h ha hb hc
  · exact straight_one h ha hb hc
  · rw [turns_cycle]; exact straight_scan h' hb hc ha
  · rw [turns_cycle,turns_cycle]; exact straight_scan h'' hc ha hb
  · simp [turns,hit,not_le.mpr ha,not_le.mpr hb,not_le.mpr hc]

theorem score_reverse (p : Plane) (es : List (Edge Plane)) :
    Outline.score p (es.map Prod.swap) = -Outline.score p es := by
  induction es with
  | nil => simp [Outline.score]
  | cons e es ih =>
    change hit p e.2 e.1 + Outline.score p (es.map Prod.swap) =
      -(hit p e.1 e.2 + Outline.score p es)
    rw [ih,hit_flip p e.1 e.2]
    omega

theorem score_add (p : Plane) (es fs : List (Edge Plane)) :
    Outline.score p (es ++ fs) = Outline.score p es + Outline.score p fs := by
  simp [Outline.score]

theorem seams_sound (B : Outline Plane) (cells ghosts : Patch Plane)
    (hg : ∀ t ∈ ghosts, side t.a t.b t.c = 0)
    (hp : let es := cells.flatMap Tri.edges ++ B.edges.map Prod.swap ++ ghosts.flatMap Tri.edges
          es.Perm (es.map Prod.swap)) (p : Plane) :
    Outline.score p (cells.flatMap Tri.edges) = B.count p := by
  let es := cells.flatMap Tri.edges ++ B.edges.map Prod.swap ++ ghosts.flatMap Tri.edges
  have he : Outline.score p es = Outline.score p (es.map Prod.swap) :=
    (List.Perm.map (fun e : Edge Plane => hit p e.1 e.2) hp).sum_eq
  rw [score_reverse] at he
  have hz : Outline.score p es = 0 := by omega
  have hzero : Outline.score p (ghosts.flatMap Tri.edges) = 0 := by
    rw [← Patch.weight_eq]
    unfold Patch.weight
    clear hz he es hp
    induction ghosts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons,List.sum_cons,straight p (hg t List.mem_cons_self),zero_add]
      exact ih (fun u hu => hg u (List.mem_cons_of_mem _ hu))
  unfold es at hz
  rw [score_add,score_add,score_reverse,hzero] at hz
  unfold Outline.count
  omega

end Dissections
