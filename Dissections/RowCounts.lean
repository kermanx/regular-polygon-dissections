module

public import Dissections.BankPassage
public import Dissections.ChainExchange

/-!
# Independent control of the two component counts

Every rhombus adds one open component, including the narrow first
rhombus. The base stays connected and keeps the original 91 open
components. Every isolated triangle increments both counts.
-/

@[expose] public section
noncomputable section
namespace Dissections.DodecagonPath.Rows
open Set Metric Dodecagon.Family Dodecagon.Family.Slivers Dodecagon.Family.Chain

variable {m n : ℕ} {d : Fin m → ℝ} {p : Fin n → ℝ}

theorem no_contact {S U : Set Plane} {x : Plane} (hs : x ∈ closure U)
    (hd : Disjoint S U) : x ∉ interior S :=
  closure_minimal (show U ⊆ (interior S)ᶜ from fun _ hu h => disjoint_left.mp hd (interior_subset h) hu)
    isOpen_interior.isClosed_compl hs

theorem inner_row (hp : InBox (capWidth n) p) : (innerComponents (row p)).ncard = n+1 := by
  have h (i) : Polygonal (piece p i) := poly_kite _ (pitch_pos n) (spread_pos hp i)
  have ne (i) : (piece p i).Nonempty :=
    ⟨_,(tips (site i) (pitch_pos n) (spread_pos hp i)).1⟩
  refine count_components _ (piece p) (fun i => (h i).closed) (fun i => (h i).thick (ne i))
    (fun i => (convex_kite _ (pitch_pos n) (spread_pos hp i)).interior.isPreconnected)
    (fun _ => mem_iUnion) ?_
  intro i j hij x hx hi hj
  have e := piece_range hp hi
  have f := piece_range hp hj
  have eq : |Chain.level x-site i| = pitch n :=
    e.antisymm (le_of_not_gt fun g => hij (site_unique f g).symm)
  have hz : profile p (Chain.level x) = 0 := by rw [profile_on p e,tent_off eq.ge,mul_zero]
  have he : x ∈ edge p :=
    ⟨within e,(((row_coords hp).mp (interior_subset hx)).2).antisymm (hz ▸ abs_nonneg _)⟩
  exact no_contact (edge_limit hp he) (disjoint_left.mpr fun _ ha hb => hb.2 ha) hx

theorem cast_of_count {S : Set Plane} {k : ℕ} (hk : k ≠ 0) (he : (innerComponents S).ncard = k) :
    (innerComponents S).encard = k := by
  rw [← (finite_of_ncard_ne_zero (he ▸ hk : (innerComponents S).ncard ≠ 0)).cast_ncard_eq,he]

theorem inner_base (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    (innerComponents (base d p)).encard = 91 := by
  obtain ⟨_,_,_,ha,_,hi,_⟩ := island_cut hd
  have h : Puncture.Collar (interior (mainland d)) (row p) bank := by
    refine ⟨(Chain.poly hp).closed,open_bank,bank_convex.isPreconnected,?_,low hd,corridor hp⟩
    rintro x ⟨hx,hm⟩
    exact row_in hp hm (fun e => tip_not_in (e ▸ interior_mono (sub d) hx))
  have orig := cast_of_count (by decide : (91:ℕ) ≠ 0) component_count
  change (componentsOf (interior (closure (mainland d \ row p)))).encard = _
  rw [Puncture.interior_cut ha (Chain.poly hp) (keep hd hp),h.count]
  exact hi.trans (by simpa using orig)

theorem junction (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    ∀ x ∈ interior (main d p), x ∈ base d p → x ∉ mirror '' row p := by
  rintro _ hx hb ⟨x,hx',rfl⟩
  have e : x = triangle.a := by
    by_contra hn
    exact disjoint_left.mp Room.avoid (base_old hd p hb)
      (mem_image_of_mem _ (interior_mono Room.contains (in_room hp hx' hn)))
  subst x
  have hd' : Disjoint (main d p) (mirror '' (bank \ row p)) := by
    apply disjoint_union_left.mpr
    refine ⟨Room.avoid.mono (base_old hd p)
      (image_mono (sdiff_subset.trans (bank_in.trans (interior_mono Room.contains)))),?_⟩
    exact disjoint_image_of_injective mirror.injective
      (disjoint_left.mpr fun _ ha hb => hb.2 ha)
  have f : MapsTo mirror (bank \ row p) (mirror '' (bank \ row p)) :=
    fun _ h => mem_image_of_mem _ h
  exact no_contact (f.closure mirror.continuous (tip_limit hp)) hd' hx

theorem inner_main (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    (innerComponents (main d p)).encard = 91 + ↑(n+1) := by
  have e : (innerComponents (mirror '' row p)).ncard = n+1 :=
    (innerComponents_ncard mirror.toHomeomorph (row p)).trans (inner_row hp)
  rw [main,Puncture.touch (joined hd hp).1.closed (Chain.poly hp).reflect.closed
    (junction hd hp),inner_base hd hp,cast_of_count (Nat.succ_ne_zero _) e]

theorem census (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    WithIslands (tile d p) d ∧ (componentsOf (tile d p)).ncard = 1+m ∧
    (innerComponents (tile d p)).ncard = 91+(n+1)+m := by
  obtain ⟨_,_,hy,hn,hr⟩ := joined hd hp
  obtain ⟨hv,hc,hf,_⟩ := island_cut hd
  have h₁ := componentsOf.single hn.isConnected.isPreconnected hn.isConnected.nonempty
  have h₂ : Counts (mirror '' islands d) m := Counts.image mirror.toHomeomorph hc
  obtain ⟨e,hd'⟩ := componentsOf.union hy.closed h₂.closed (remote hd hp) (Subset.refl _) (Subset.refl _)
  refine ⟨name_components hd hr (e.trans (congrArg (· ∪ componentsOf (mirror '' islands d)) h₁))
    hf,?_,?_⟩
  · rw [tile,ncard_def,e,encard_union_eq hd',h₁,encard_singleton,h₂.whole]
    simp
  rw [tile,ncard_def,Puncture.inner_union hy.closed hv.reflect.closed (remote hd hp),
    inner_main hd hp,h₂.inner]
  simp

end Dissections.DodecagonPath.Rows
