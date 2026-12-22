module

public import Dissections.Cubes

/-!
# Reading length marks without knowing the frame

A marked centre has no other pieces within distance 12R and has two
antipodal points at distance s ≤ R. Other points either belong to such
a mark or see some material at a distance between 4R and 9R. This
distinction persists under arbitrary rigid motions and sufficiently
small Hausdorff perturbations.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric

structure Mark (X : Set Plane) (z : Plane) (R s : ℝ) : Prop where
  small : s ≤ R
  mem : z ∈ X
  isolated : ∀ x ∈ X, dist x z < 12*R → dist x z ≤ s
  ends : ∃ a ∈ X, ∃ b ∈ X, dist a z ≤ s ∧ dist b z ≤ s ∧ dist a b = 2*s

structure Marked {n : ℕ} (X : Set Plane) (R : ℝ) (s : Fin n → ℝ) : Prop where
  all : ∀ i, ∃ z, Mark X z R (s i)
  classify : ∀ y ∈ X, (∃ t ∈ X, 4*R ≤ dist y t ∧ dist y t ≤ 9*R) ∨
    ∃ i z, Mark X z R (s i) ∧ dist y z ≤ R

namespace Mark
variable {X Y : Set Plane} {z w : Plane} {R s t d : ℝ}

theorem move (h : Mark X z R s) (f : Plane ≃ᵢ Plane) : Mark (f '' X) (f z) R s := by
  refine ⟨h.small,mem_image_of_mem f h.mem,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [f.isometry.dist_eq]
    exact h.isolated p hp
  · obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := h.ends
    refine ⟨_,mem_image_of_mem f ha,_,mem_image_of_mem f hb,?_⟩
    simp only [f.isometry.dist_eq]
    exact ⟨h₁,h₂,h₃⟩

theorem compare (hx : Mark X z R s) (hy : Mark Y w R t) (hzw : dist z w ≤ 2*R)
    (hd : d < R) (hne : Nearby X Y d) : s - t ≤ d := by
  have hh (x : Plane) (h : x ∈ X) (hu : dist x z ≤ s) : dist x w ≤ d+t := by
    obtain ⟨y,hy',he⟩ := hne _ h
    have he' : dist y w < 12*R := by
      linarith [dist_triangle y x w,dist_triangle x z w,dist_comm x y,
        hx.small,dist_nonneg (x := z) (y := w)]
    exact (dist_triangle x y w).trans (add_le_add he (hy.isolated y hy' he'))
  obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := hx.ends
  linarith [dist_triangle a w b,dist_comm b w,hh a ha h₁,hh b hb h₂]

theorem match_one {n : ℕ} {u : Fin n → ℝ}
    (hx : Mark X z R s) (hy : Marked Y R u)
    (hd : d < R) (hne : Nearby X Y d) (hne' : Nearby Y X d) :
    ∃ i, |s - u i| ≤ d := by
  obtain ⟨y,hy',he⟩ := hne _ hx.mem
  rcases hy.classify y hy' with ⟨p,hp,hl,hu⟩|⟨i,w,hw,hw'⟩
  · obtain ⟨q,hq,hpq⟩ := hne' p hp
    have h₁ : dist q z < 12*R := by
      linarith [dist_triangle z y p,dist_triangle z p q,dist_comm z q,dist_nonneg (x := z) (y := y)]
    have h₂ := hx.isolated q hq h₁
    linarith [hx.small,dist_triangle y z p,dist_triangle z q p,dist_comm z y,dist_comm z q,
      dist_comm q p,dist_nonneg (x := z) (y := y)]
  · have hzw : dist z w ≤ 2*R := by linarith [dist_triangle z y w]
    exact ⟨i,abs_le.mpr ⟨by linarith [hw.compare hx (by rwa [dist_comm]) hd hne'],
      hx.compare hw hzw hd hne⟩⟩

end Mark

/-- Adjacent labels are separated by at least twice the allowed variation. -/
def label {n : ℕ} (ε : ℝ) (p : Fin n → ℝ) (i : Fin n) :=
  (3 * (i.val : ℝ) + 1) * ε + p i

theorem label_recover {n : ℕ} {ε d : ℝ} {p q : Fin n → ℝ}
    (hp : InBox ε p) (hq : InBox ε q) (hd : d < ε)
    {i j : Fin n} (h : |label ε p i - label ε q j| ≤ d) : |p i - q i| ≤ d := by
  have lt {u v : Fin n → ℝ} {a b : Fin n} (hu : InBox ε u) (hv : InBox ε v)
      (e : (a : ℕ) < (b : ℕ)) : d < label ε v b - label ε u a := by
    have h₁ : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast e
    have he : 0 ≤ ε := (hu a).1.trans (hu a).2
    unfold label
    linarith [(hu a).2,(hv b).1,mul_le_mul_of_nonneg_right h₁ he]
  rcases lt_trichotomy i.val j.val with e|e|e
  · linarith [(abs_le.mp h).1,lt hp hq e]
  · have hh := Fin.ext e
    subst j
    simpa only [label,add_sub_add_left_eq_sub] using h
  · linarith [(abs_le.mp h).2,lt hq hp e]

theorem Marked.lower {n : ℕ} {X Y : Set Plane} {p q : Fin n → ℝ} {ε R : ℝ}
    (hε : 0 ≤ ε) (hr : ε ≤ R) (hp : InBox ε p) (hq : InBox ε q)
    (hx : Marked X R (label ε p)) (hy : Marked Y R (label ε q))
    (hX : IsCompact X) (hY : IsCompact Y) (ne : X.Nonempty) (ne' : Y.Nonempty)
    (f : Plane ≃ᵢ Plane) : dist p q ≤ hausdorffDist (f '' X) Y := by
  by_contra! he
  obtain ⟨d,hd,hd'⟩ := exists_between he
  have hl := hd'.trans_le (hp.dist_le hq hε)
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded (ne.image f) ne'
    (hX.image f.continuous).isBounded hY.isBounded
  have hne : Nearby (f '' X) Y d := by
    intro x h
    obtain ⟨y,hy',h'⟩ := exists_dist_lt_of_hausdorffDist_lt h hd fin
    exact ⟨y,hy',h'.le⟩
  have hne' : Nearby Y (f '' X) d := by
    intro y h
    obtain ⟨x,hx',h'⟩ := exists_dist_lt_of_hausdorffDist_lt' h hd fin
    exact ⟨x,hx',by rw [dist_comm]; exact h'.le⟩
  apply hd'.not_ge
  apply (dist_pi_le_iff (hausdorffDist_nonneg.trans hd.le)).mpr
  intro i
  obtain ⟨z,hz⟩ := hx.all i
  obtain ⟨j,hj⟩ := (hz.move f).match_one hy (hl.trans_le hr) hne hne'
  rw [Real.dist_eq]
  exact label_recover hp hq hl hj

end Dissections
