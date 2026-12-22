module

public import Dissections.RowUpper
public import Dissections.Stable

/-!
# Local windows around the two extremities of each adjustable width

The same windows work for all permitted lists of isolated components.
Their size only depends on the number of adjustable coordinates.
-/

@[expose] public section
noncomputable section
namespace Dissections.DodecagonPath.Rows
open Set Metric Dodecagon.Family Dodecagon.Family.Slivers Dodecagon.Family.Chain
open Dodecagon (grid)

variable {m n : ℕ} {d : Fin m → ℝ} {p q : Fin n → ℝ}

def port (i : Fin n) := mirror '' (bank ∩ {x | |Chain.level x-site i.succ| < pitch n})
def refTip (i : Fin n) (u : ℝ) := mirror (point (site i.succ) u)

theorem open_port (i : Fin n) : IsOpen (port i) :=
  mirror.toHomeomorph.isOpenMap _ (open_bank.inter
    (isOpen_lt (continuous_level.sub continuous_const).abs continuous_const))

theorem initial (i : Fin n) {u : ℝ} (h : |u| = pitch n) : refTip i u ∈ port i := by
  refine mem_image_of_mem _ ⟨bank_iff.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [(site_range i.succ).2,pitch_pos n]
  · rw [site_step]
    linarith only [h,(site_range i.castSucc).1,pitch_pos n]
  · change |Chain.level (point _ _)-site i.succ| < _
    rw [level_point,sub_self,abs_zero]
    exact pitch_pos n

theorem windows (n : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (i : Fin n) (u : ℝ), |u| = pitch n →
    ∀ y, dist y (refTip i u) < ρ → y ∈ port i := by
  let S (i : Fin n) (u : ℝ) := {v : Plane | v + refTip i u ∈ port i}
  let U := ⋂ i : Fin n, S i (pitch n) ∩ S i (-pitch n)
  have ho (i : Fin n) (u : ℝ) : IsOpen (S i u) :=
    (open_port i).preimage (continuous_id.add continuous_const)
  have hu : IsOpen U := isOpen_iInter_of_finite fun i => (ho i _).inter (ho i _)
  have hs (i : Fin n) (u : ℝ) (h : |u| = pitch n) : (0:Plane) ∈ S i u := by
    change (0:Plane) + refTip i u ∈ port i
    rw [zero_add]
    exact initial i h
  have hz : (0:Plane) ∈ U := mem_iInter.mpr fun i =>
    ⟨hs i _ (abs_of_pos (pitch_pos n)),hs i _ (by rw [abs_neg,abs_of_pos (pitch_pos n)])⟩
  obtain ⟨ρ,hp,hr⟩ := Metric.isOpen_iff.mp hu 0 hz
  refine ⟨ρ,hp,?_⟩
  intro i u h y hy
  have hm : y - refTip i u ∈ U :=
    hr (by rw [mem_ball,dist_zero_right,← dist_eq_norm]; exact hy)
  have he : y - refTip i u ∈ S i u := by
    rcases (abs_eq (pitch_pos n).le).mp h with rfl|rfl
    · exact (mem_iInter.mp hm i).1
    · exact (mem_iInter.mp hm i).2
  change y - refTip i u + refTip i u ∈ port i at he
  rwa [sub_add_cancel] at he

theorem classify (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p)
    {i : Fin n} {y : Plane} (hy : y ∈ tile d p) (hu : y ∈ port i) :
    y ∈ mirror '' piece p i.succ := by
  obtain ⟨x,⟨hx,ht⟩,rfl⟩ := hu
  rcases hy with (hb|hw)|hv
  · exact False.elim (disjoint_left.mp Room.avoid (base_old hd p hb)
      (mem_image_of_mem _ (interior_mono Room.contains (bank_in hx))))
  · have hm : x ∈ row p := by
      obtain ⟨z,hz,e⟩ := hw
      exact mirror.injective e ▸ hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    have he : j = i.succ := site_unique (piece_range hp hj) ht
    exact mem_image_of_mem _ (he ▸ hj)
  have hm : x ∈ islands d := by
    obtain ⟨z,hz,e⟩ := hv
    exact mirror.injective e ▸ hz
  exact False.elim (hx.1.not_ge (far hd hm).le)

theorem in_port (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p)
    {i : Fin n} {x y : Plane} (hx : x ∈ tile d p) (hy : y ∈ tile d p)
    (hx' : x ∈ port i) (hy' : y ∈ port i) :
    dist x y ≤ 2*(pitch n * length + p i) := by
  obtain ⟨x,h₁,rfl⟩ := classify hd hp hx hx'
  obtain ⟨y,h₂,rfl⟩ := classify hd hp hy hy'
  rw [mirror.isometry.dist_eq,← spread_length,← mul_assoc]
  exact diam_bound (pitch_pos n) (spread_ge hp i) h₁ h₂

theorem envelope (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    tile d p ⊆ convexHull ℝ Cage.points := by
  apply Subset.trans _ Cage.envelope
  exact union_subset (union_subset_union (base_old hd p)
    (image_mono ((Chain.fits hp).trans cap_half)))
    ((image_mono ((enough hd).trans (interior_subset.trans cap_half))).trans subset_union_right)

theorem stable (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m : ℕ} {d : Fin m → ℝ} {p q : Fin n → ℝ},
      (∀ i, d i ∈ Ioo 0 (length/3)) → InBox (capWidth n) p → InBox (capWidth n) q →
      ∀ (f : Plane ≃ᵢ Plane) (r : ℝ), r < δ → Nearby (f '' tile d p) (tile d q) r →
        ∀ x ∈ tile d p, dist (f x) x < ρ := by
  obtain ⟨δ,hδ,h⟩ := Cage.fixed.stable Cage.compact hρ
  refine ⟨δ,hδ,?_⟩
  intro m d p q hd hp hq
  have g : proto \ chip (1/2) ⊆ tile d p := fun _ e => Or.inl (Or.inl (saved hd hp e))
  obtain ⟨a,b,c,t⟩ := Cage.anchors
  exact h _ _ (envelope hd hp) (envelope hd hq) (g a) (g b) (g c) (g t)

theorem rigid (hd : ∀ i, d i ∈ Ioo 0 (length/3))
    (hp : InBox (capWidth n) p) (hq : InBox (capWidth n) q)
    (f : Plane ≃ᵢ Plane) (he : f '' tile d p = tile d q) :
    ∀ x, f x = x := by
  have g : ∀ x ∈ proto \ chip (1/2), f x ∈ convexHull ℝ Cage.points :=
    fun _ e => envelope hd hq (he ▸ mem_image_of_mem f
      (show _ ∈ tile d p from Or.inl (Or.inl (saved hd hp e))))
  obtain ⟨a,b,c,t⟩ := Cage.anchors
  obtain ⟨ha,hb,hc⟩ := Cage.fixed.identify (g _ a) (g _ b) (g _ c) (g _ t)
    (f.isometry.dist_eq _ _) (f.isometry.dist_eq _ _) (f.isometry.dist_eq _ _)
    (f.isometry.dist_eq _ _) (f.isometry.dist_eq _ _)
  intro x
  apply three_distances Cage.fixed.general
  · exact (congrArg (dist (f x)) ha.symm).trans (f.isometry.dist_eq _ _)
  · exact (congrArg (dist (f x)) hb.symm).trans (f.isometry.dist_eq _ _)
  · exact (congrArg (dist (f x)) hc.symm).trans (f.isometry.dist_eq _ _)

end Dissections.DodecagonPath.Rows
