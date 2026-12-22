module

public import Dissections.ChainLayout

/-! # A chain as both a polygonal union and a continuous band -/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family.Chain
open Set Metric Slivers

def spanAxis : Set ℝ := Icc 0 (1/16)
def edge {n : ℕ} (p : Fin n → ℝ) :=
  {x | level x ∈ spanAxis ∧ |offset x| = profile p (level x)}

variable {n : ℕ} {p q : Fin n → ℝ} {t u : ℝ} {i j : Fin (n+1)} {x : Plane}

theorem within (ht : |t-site i| ≤ pitch n) : t ∈ spanAxis := by
  obtain ⟨a,b⟩ := abs_le.mp ht
  obtain ⟨c,d⟩ := site_range i
  exact ⟨by linarith,by linarith⟩

theorem piece_iff (p : Fin n → ℝ) (ht : |t-site i| ≤ pitch n) :
    point t u ∈ piece p i ↔ |u| ≤ profile p t := by
  rw [piece,mem_kite,profile_on p ht,tent_on ht]
  conv_rhs => rw [← mul_le_mul_iff_left₀ (pitch_pos n),mul_assoc,sub_mul,one_mul,
    div_mul_cancel₀ _ (pitch_pos n).ne']
  constructor <;> intro h <;> linarith only [h]

theorem piece_range (hp : InBox (capWidth n) p) (hx : x ∈ piece p i) :
    |level x-site i| ≤ pitch n := (range_kite (pitch_pos n) (spread_pos hp i) hx).1

theorem row_iff (hp : InBox (capWidth n) p) :
    point t u ∈ row p ↔ t ∈ spanAxis ∧ |u| ≤ profile p t := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have ht := piece_range hp hi
    rw [level_point] at ht
    exact ⟨within ht,(piece_iff p ht).mp hi⟩
  rintro ⟨ht,hu⟩
  obtain ⟨i,hi⟩ := site_cover (n := n) ht
  exact mem_iUnion.mpr ⟨i,(piece_iff p hi).mpr hu⟩

theorem row_coords (hp : InBox (capWidth n) p) :
    x ∈ row p ↔ level x ∈ spanAxis ∧ |offset x| ≤ profile p (level x) := by
  exact (show x ∈ row p ↔ point (level x) (offset x) ∈ row p by rw [recover]).trans (row_iff hp)

theorem on_edge : point t u ∈ edge p ↔ t ∈ spanAxis ∧ |u| = profile p t := by
  simp only [edge,mem_ofPred_eq,level_point,offset_point]

theorem edge_sub (hp : InBox (capWidth n) p) : edge p ⊆ row p :=
  fun _ h => (row_coords hp).mpr ⟨h.1,h.2.le⟩

theorem first (p : Fin n → ℝ) : triangle.a ∈ edge p := by
  rw [← at_zero,on_edge,abs_zero,profile_zero]
  exact ⟨⟨le_refl _,by norm_num⟩,rfl⟩

theorem at_tip (hp : InBox (capWidth n) p) (hx : x ∈ row p) (ht : level x = 0) :
    x = triangle.a := by
  have hu := ((row_coords hp).mp hx).2
  rw [ht,profile_zero,abs_nonpos_iff] at hu
  exact (recover x).symm.trans (by rw [ht,hu,at_zero])

theorem in_room (hp : InBox (capWidth n) p) (hx : x ∈ row p) (hne : x ≠ triangle.a) :
    x ∈ interior (chip (2/5)) := by
  obtain ⟨ht,hu⟩ := (row_coords hp).mp hx
  have h := hu.trans (profile_slope hp ht)
  have h' := ht.1.lt_of_ne (Ne.symm fun e => hne (at_tip hp hx e))
  rw [← recover x]
  exact inside (by linarith only [ht.2]) (by linarith only [h,le_abs_self (offset x),h'])
    (by linarith only [h,neg_le_abs (offset x),h'])

theorem fits (hp : InBox (capWidth n) p) : row p ⊆ chip (2/5) := by
  intro x hx
  by_cases e : x = triangle.a
  · rw [e]; exact (triangle.cap _).member_a
  exact interior_subset (in_room hp hx e)

theorem poly (hp : InBox (capWidth n) p) : Polygonal (row p) := by
  have h (I : Finset (Fin (n+1))) : Polygonal (⋃ i ∈ I, piece p i) := by
    induction I using Finset.induction_on with
    | empty => simpa using Polygonal.empty
    | @insert i I _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (poly_kite _ (pitch_pos n) (spread_pos hp i)).overlay ih
  simpa [row] using h Finset.univ

theorem flip (hp : InBox (capWidth n) p) : flipBD '' row p = row p := by
  have h : ∀ x ∈ row p, flipBD x ∈ row p := by
    intro x hx
    obtain ⟨ht,hu⟩ := (row_coords hp).mp hx
    rw [← recover x,reflect_point,row_iff hp,abs_neg]
    exact ⟨ht,hu⟩
  exact Subset.antisymm (image_subset_iff.mpr h)
    (fun x hx => ⟨flipBD x,h x hx,flip_twice x⟩)

theorem edge_connected (hp : InBox (capWidth n) p) : IsPreconnected (edge p) := by
  let a := fun t => point t (profile p t)
  let b := fun t => point t (-profile p t)
  have ha : Continuous a := continuous_point continuous_id (continuous_profile p)
  have hb : Continuous b := continuous_point continuous_id (continuous_profile p).neg
  have eq : edge p = a '' spanAxis ∪ b '' spanAxis := by
    ext x
    constructor
    · rintro ⟨ht,hu⟩
      have e := (abs_eq (profile_nn hp _)).mp hu
      rcases e with e|e
      · exact Or.inl ⟨level x,ht,by simp only [a,← e]; exact recover x⟩
      · exact Or.inr ⟨level x,ht,by simp only [b,← e]; exact recover x⟩
    rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩) <;>
      exact on_edge.mpr ⟨ht,by simp [abs_of_nonneg (profile_nn hp t)]⟩
  have z : (0:ℝ) ∈ spanAxis := ⟨le_rfl,by norm_num⟩
  rw [eq]
  exact IsPreconnected.union triangle.a ⟨0,z,by simp [a,profile_zero,at_zero]⟩
    ⟨0,z,by simp [b,profile_zero,at_zero]⟩
    (isPreconnected_Icc.image _ ha.continuousOn) (isPreconnected_Icc.image _ hb.continuousOn)

end Dissections.Dodecagon.Family.Chain
