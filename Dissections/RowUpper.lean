module

public import Dissections.ChainExchange

/-!
# An upper bound that survives clipping

A point changing sides of a cut moves at most the difference between
the two transverse widths at its own height. The same argument applies
on the exchanged and the retained sides.
-/

@[expose] public section
noncomputable section
namespace Dissections.DodecagonPath.Rows
open Set Metric Dodecagon.Family Dodecagon.Family.Slivers Dodecagon.Family.Chain

variable {m n : ℕ} {d : Fin m → ℝ} {p q : Fin n → ℝ}

theorem spread_length (p : Fin n → ℝ) (i : Fin n) :
    spread p i.succ * length = pitch n * length + p i := by
  rw [spread_succ,add_mul,div_mul_cancel₀ _ equilateral.1.ne']

theorem vary (p q : Fin n → ℝ) (i : Fin (n+1)) :
    |spread p i-spread q i| * length ≤ dist p q := by
  rw [← abs_of_pos equilateral.1,← abs_mul,sub_mul]
  cases i using Fin.cases with
  | zero => rw [spread_zero,spread_zero,sub_self,abs_zero]; exact dist_nonneg
  | succ i =>
    rw [spread_length,spread_length,add_sub_add_left_eq_sub,← Real.dist_eq]
    exact dist_le_pi_dist p q i

theorem vary_at (p q : Fin n → ℝ) {t : ℝ} (ht : t ∈ spanAxis) :
    |profile p t-profile q t| * length ≤ dist p q := by
  obtain ⟨i,hi⟩ := site_cover (n := n) ht
  rw [profile_on p hi,profile_on q hi,← sub_mul,abs_mul,abs_of_nonneg (tent_unit i t).1]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
    (tent_unit i t).2) equilateral.1.le) (vary p q i)

theorem to_edge (hq : InBox (capWidth n) q) (x : Plane)
    (ht : Chain.level x ∈ spanAxis) :
    ∃ y ∈ edge q,
      dist x y = |(|offset x| - profile q (Chain.level x))| * length := by
  let t := Chain.level x
  let u := offset x
  have ep (v : ℝ) : dist x (point t v) = |u-v| * length :=
    (congrArg (dist · (point t v)) (recover x).symm).trans (width t u v)
  rcases le_total 0 u with h|h
  · exact ⟨_,on_edge.mpr ⟨ht,abs_of_nonneg (profile_nn hq t)⟩,
      by rw [abs_of_nonneg (show 0 ≤ offset x from h)]; exact ep _⟩
  refine ⟨point t (-profile q t),on_edge.mpr ⟨ht,by rw [abs_neg,abs_of_nonneg (profile_nn hq t)]⟩,?_⟩
  rw [ep,abs_of_nonpos (show offset x ≤ 0 from h)]
  change |u - -profile q t| * length = |-u-profile q t| * length
  rw [← abs_neg (u - -profile q t),neg_sub]
  ring_nf

theorem near_row (hp : InBox (capWidth n) p) (hq : InBox (capWidth n) q) :
    Nearby (row p) (row q) (dist p q) := by
  intro x hx
  by_cases h : x ∈ row q
  · exact ⟨x,h,by rw [dist_self]; exact dist_nonneg⟩
  obtain ⟨ht,hu⟩ := (row_coords hp).mp hx
  obtain ⟨y,hy,he⟩ := to_edge hq x ht
  have g : profile q (Chain.level x) ≤ |offset x| :=
    le_of_not_gt (fun e => h ((row_coords hq).mpr ⟨ht,e.le⟩))
  refine ⟨y,edge_sub hq hy,?_⟩
  rw [he,abs_of_nonneg (sub_nonneg.mpr g)]
  exact (mul_le_mul_of_nonneg_right ((sub_le_sub hu le_rfl).trans
      (le_abs_self _)) equilateral.1.le).trans (vary_at p q ht)

theorem near_base (hd : ∀ i, d i ∈ Ioo 0 (length/3))
    (hp : InBox (capWidth n) p) (hq : InBox (capWidth n) q) :
    Nearby (base d p) (base d q) (dist p q) := by
  intro x hx
  by_cases h : x ∈ row q
  · obtain ⟨ht,hu⟩ := (row_coords hq).mp h
    obtain ⟨y,hy,he⟩ := to_edge hq x ht
    have g := outside_row hp hx
    have hm : y ∈ base d q :=
      closure_mono (sdiff_subset_sdiff_left ((low hd).trans interior_subset)) (edge_limit hq hy)
    refine ⟨y,hm,?_⟩
    rw [he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)]
    rw [dist_comm]
    exact (mul_le_mul_of_nonneg_right ((sub_le_sub le_rfl g).trans
      (le_abs_self _)) equilateral.1.le).trans (vary_at q p ht)
  exact ⟨x,subset_closure ⟨base_sub hd _ hx,h⟩,by rw [dist_self]; exact dist_nonneg⟩

theorem nearby (hd : ∀ i, d i ∈ Ioo 0 (length/3))
    (hp : InBox (capWidth n) p) (hq : InBox (capWidth n) q) :
    Nearby (tile d p) (tile d q) (dist p q) :=
  ((near_base hd hp hq).union ((near_row hp hq).image mirror)).union (Nearby.refl _ dist_nonneg)

theorem upper (hd : ∀ i, d i ∈ Ioo 0 (length/3))
    (hp : InBox (capWidth n) p) (hq : InBox (capWidth n) q) :
    hausdorffDist (tile d p) (tile d q) ≤ dist p q := by
  apply hausdorffDist_le_of_mem_dist dist_nonneg (nearby hd hp hq)
  rw [dist_comm]
  exact nearby hd hq hp

end Dissections.DodecagonPath.Rows
