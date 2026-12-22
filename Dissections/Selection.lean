module

public import Dissections.Attachment

/-!
# Prescribing any finite set of small diameters

The largest requested diameter fixes the outer size of the next band.
Pick its inner size strictly between that and all remaining sizes.
The innermost selected region is a triangle. Every retained layer shares
a segment with the same fixed triangular anchor. Every
selected band is separated by a positive gap from all deeper selections.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family
open Set Metric

/-- U stays where it is. V will be reflected into a disjoint region. -/
structure Selection (b : ℝ) (W : Finset ℝ) (U V : Set Plane) : Prop where
  retained : Polygonal U
  selected : Polygonal V
  split : chip b = U ∪ V
  apart : Apart U V
  attached : Solid (U ∪ anchor.region)
  outer : Outer b U
  exchangeable : Exchangeable V
  small : ∃ a : ℝ, 0 < a ∧ a < b ∧ a ≤ 1/2 ∧ V ⊆ chip a
  sizes : componentDiameters V = ↑W
  count : Counts V W.card
  blank : W = ∅ → V = ∅
  mesh : W.Nonempty → Triangulated U (2*W.card) ∧ Triangulated V (2*W.card-1)

theorem empty_selection {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    Selection b ∅ (chip b) ∅ := by
  obtain ⟨h₁,h₂⟩ := chip_anchor hb hu
  refine ⟨chip_poly hb,Polygonal.empty,(union_empty _).symm,by simp [Apart],h₁,h₂,
    fun i => by simp,⟨b/2,by linarith,by linarith,by linarith,empty_subset _⟩,?_,
    Counts.empty,fun _ => rfl,by simp⟩
  ext; simp [componentDiameters]

theorem first_selection {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hs : a ≤ 1/2) :
    Selection b {a*length} (band a b) (chip a) := by
  obtain ⟨h₁,he,hd⟩ := band_cut ha hab
  obtain ⟨hh,ho⟩ := band_anchor (U := ∅) ha hab hb (by simpa using Solid.tri anchor_good)
  rw [union_empty] at hh ho
  have h : Solid (chip a) := Solid.tri (cap_good ha)
  refine ⟨h₁,chip_poly ha,he,hd,hh,ho,fun i => exchange i a,
    ⟨a,ha,hab,hs,Subset.refl _⟩,?_,by simpa using h.count,by simp,?_⟩
  · rw [componentDiameters.single h.connected (h.thick.mono interior_subset),
      show diam (chip a) = a * length from
        Tri.cap_diam ha.le rfl equilateral.2.1 equilateral.2.2, Finset.coe_singleton]
  · intro _
    rw [Finset.card_singleton]
    exact ⟨band_mesh ha hab,Triangulated.tri (cap_good ha)⟩

theorem add_band {a b x : ℝ} {W : Finset ℝ} {U V : Set Plane}
    (hx : 0 < x) (hxa : x < a) (hab : a < b) (hb : b ≤ 1) (hs : a ≤ 1/2)
    (hn : W.Nonempty) (hnew : a*length ∉ W) (tail : Selection x W U V) :
    Selection b (insert (a*length) W) (band a b ∪ U) (band x a ∪ V) := by
  have ha := hx.trans hxa
  obtain ⟨h₁,e₁,d₁⟩ := band_cut ha hab
  obtain ⟨h₂,e₂,d₂⟩ := band_cut hx hxa
  have hU : U ⊆ chip x := tail.split.symm ▸ subset_union_left
  have hV : V ⊆ chip x := tail.split.symm ▸ subset_union_right
  have e₃ : chip x ⊆ chip a := triangle.cap_mono hx hxa.le
  have hsub : band x a ∪ V ⊆ chip a := union_subset (band_sub hx hxa) (hV.trans e₃)
  obtain ⟨u,hup,hux,_,hsu⟩ := tail.small
  have gap : Disjoint (band x a) V := (gap_between hup hux hxa).mono (Subset.refl _) hsu
  have d₃ : Apart (band a b) U := d₁.smaller (Subset.refl _) (hU.trans e₃)
  have d₄ : Apart (band x a) V := gap.mono interior_subset interior_subset
  obtain ⟨hh,ho⟩ := band_anchor ha hab hb tail.attached
  refine ⟨h₁.union tail.retained d₃,h₂.union tail.selected d₄,?_,?_,hh,ho,
    (band_exchange hx hxa).union tail.exchangeable, ⟨a,ha,hab,hs,hsub⟩,?_,?_,by simp,?_⟩
  · rw [e₁,e₂,tail.split]
    ext p; simp only [mem_union]; tauto
  · have ht : Apart U (band x a ∪ V) :=
      Apart.join (d₂.smaller (Subset.refl _) hU).symm tail.apart h₂.closed
    have hz : Apart (band a b) (band x a ∪ V) := d₁.smaller (Subset.refl _) hsub
    exact (Apart.join hz.symm ht.symm h₁.closed).symm
  · have hn := (band_contact (a := x) ha (hab.le.trans hb)).mono inter_subset_left
    rw [componentDiameters.union h₂.closed tail.selected.closed gap,
      componentDiameters.single (band_connected _ _) hn,band_diam hx hxa,tail.sizes,
      Finset.coe_insert,singleton_union]
  · rw [Finset.card_insert_of_notMem hnew,Nat.add_comm]
    exact (band_solid hx hxa).count.union tail.count gap
  · intro _
    obtain ⟨hU,hV⟩ := tail.mesh hn
    have hpos := Finset.card_pos.mpr hn
    rw [Finset.card_insert_of_notMem hnew]
    constructor
    · rw [show 2*(W.card+1) = 2+2*W.card by omega]
      exact (band_mesh ha hab).union hU d₃
    · rw [show 2*(W.card+1)-1 = 2+(2*W.card-1) by omega]
      exact (band_mesh hx hxa).union hV d₄

theorem choose_gap {d : ℝ} {W : Finset ℝ} (hd : 0 < d)
    (h : ∀ e ∈ W, e < d) : ∃ x : ℝ, 0 < x ∧ x < d / length ∧ ∀ e ∈ W, e < x * length := by
  have hl := equilateral.1
  by_cases hn : W.Nonempty
  · have hmax := h _ (W.max'_mem hn)
    obtain ⟨z,hz,hzd⟩ := exists_between (max_lt hd hmax)
    refine ⟨z / length,div_pos (lt_of_le_of_lt (le_max_left _ _) hz) hl,
      (div_lt_div_iff_of_pos_right hl).mpr hzd,?_⟩
    intro e he
    rw [div_mul_cancel₀ _ hl.ne']
    exact lt_of_le_of_lt ((W.le_max' e he).trans (le_max_right _ _)) hz
  · obtain ⟨x,hx,hx'⟩ := exists_between (div_pos hd hl)
    exact ⟨x,hx,hx',fun _ he => False.elim (hn ⟨_,he⟩)⟩

theorem selection (W : Finset ℝ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1)
    (hw : ∀ d ∈ W, 0 < d ∧ d < b * length ∧ d < length/2) :
    ∃ U V, Selection b W U V := by
  induction W using Finset.strongInductionOn generalizing b with
  | _ W ih =>
    by_cases hn : W.Nonempty
    · let d := W.max' hn
      have hm : d ∈ W := W.max'_mem hn
      obtain ⟨hd,hb',hu'⟩ := hw d hm
      have hl := equilateral.1
      have ha : d / length < b := (div_lt_iff₀ hl).mpr hb'
      have hs : d / length ≤ 1/2 := (div_le_iff₀ hl).mpr (by linarith)
      by_cases hn' : (W.erase d).Nonempty
      · have hlt : ∀ e ∈ W.erase d, e < d := by
          intro e he
          obtain ⟨hne,hei⟩ := Finset.mem_erase.mp he
          exact lt_of_le_of_ne (W.le_max' e hei) hne
        obtain ⟨x,hx,hxa,hq⟩ := choose_gap hd hlt
        have hh : ∀ e ∈ W.erase d, 0 < e ∧ e < x * length ∧ e < length/2 := by
          intro e he
          have hh := hw _ (Finset.mem_of_mem_erase he)
          exact ⟨hh.1,hq _ he,hh.2.2⟩
        obtain ⟨U,V,tail⟩ := ih _ (Finset.erase_ssubset hm) hx ((hxa.trans ha).le.trans hu) hh
        have hh' := add_band hx hxa ha hu hs hn' (by rw [div_mul_cancel₀ _ hl.ne']; exact Finset.notMem_erase _ _) tail
        rw [div_mul_cancel₀ _ hl.ne', Finset.insert_erase hm] at hh'
        exact ⟨_,_,hh'⟩
      · have h₀ := first_selection (div_pos hd hl) ha hu hs
        have hw : W = {d} := by
          have he := Finset.insert_erase hm
          rw [Finset.not_nonempty_iff_eq_empty.mp hn',Finset.insert_empty] at he
          exact he.symm
        rw [div_mul_cancel₀ _ hl.ne'] at h₀
        rw [hw]
        exact ⟨_,_,h₀⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨_,_,empty_selection hb hu⟩

end Dissections.Dodecagon.Family
