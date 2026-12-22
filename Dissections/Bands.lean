module

public import Dissections.Polygonal

/-!
# Bands between two homothetic equilateral triangles

The same permutation works for a band by taking the closure of a
difference. Its diameter is the outer edge length, regardless of its width.
A positive gap between radial intervals gives disjoint closed bands.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family
open Set Metric

def band (a b : ℝ) := (triangle.cap b).band (a/b)
def anchor : Tri Plane := ⟨grid.read C, grid.read D, grid.read E⟩

theorem anchor_mem : anchor ∈ rest :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem anchor_sub : anchor.region ⊆ Patch.region rest :=
  fun _ hx => ⟨anchor,anchor_mem,hx⟩

theorem cap_good {t : ℝ} (ht : 0 < t) : (triangle.cap t).good := by
  have he : side (triangle.cap t).a (triangle.cap t).b (triangle.cap t).c =
      t^2 * side triangle.a triangle.b triangle.c := by
    simp only [Tri.cap,side,along,add_f,smul_f]
    ring
  exact lt_of_lt_of_eq (mul_pos (pow_pos ht 2) triangle_good) he.symm

theorem chip_poly {t : ℝ} (ht : 0 < t) : Polygonal (chip t) := Polygonal.tri (cap_good ht)

theorem chip_one : chip 1 = triangle.region := by simp [chip,Tri.cap,along]

theorem twice (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (triangle.cap b).cap (a/b) = triangle.cap a := by
  have he (x : Plane) : along triangle.a (along triangle.a x b) (a/b) = along triangle.a x a := by
    apply xy_ext <;> simp only [along,add_f,smul_f] <;> field_simp <;> ring
  simp only [Tri.cap,he]

theorem band_cut {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Polygonal (band a b) ∧ chip b = band a b ∪ chip a ∧ Apart (band a b) (chip a) := by
  have hb := ha.trans hab
  have hi := div_pos ha hb
  have hj := (div_lt_one hb).mpr hab
  obtain ⟨_,hu,hv,he,hd⟩ := Tri.cut (cap_good hb) hi hj
  rw [twice a hb] at he hd
  exact ⟨(Polygonal.tri hu).union (Polygonal.tri hv)
    (Tri.band_apart (cap_good hb) hi hj), he, hd⟩

theorem band_sub {a b : ℝ} (ha : 0 < a) (hab : a < b) : band a b ⊆ chip b := by
  rw [(band_cut ha hab).2.1]; exact subset_union_left

theorem band_connected (a b : ℝ) : IsPreconnected (band a b) := Tri.band_preconnected _ _

theorem band_contact {a b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    (band a b ∩ anchor.region).Nonempty := by
  refine ⟨(triangle.cap b).c,Or.inl ((triangle.cap b).band₁ (a/b)).member_c,?_⟩
  exact along_mem (convex_convexHull ℝ _) anchor.member_a anchor.member_b hb.le hu

theorem band_diam {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    diam (band a b) = b * length := by
  have hb := ha.trans hab
  have hu : diam (chip b) = b * length :=
    Tri.cap_diam hb.le rfl equilateral.2.1 equilateral.2.2
  have h := Tri.band_large (triangle.cap b) (a/b)
  simp only [Tri.cap,along_dist _ _ _ hb.le,equilateral.2.2] at h
  exact le_antisymm ((diam_mono (band_sub ha hab)
    (triangle.cap b).compact.isBounded).trans hu.le) h

def Exchangeable (U : Set Plane) : Prop :=
  ∀ i, place i '' (mirror '' U) = place (partner i) '' U

theorem Exchangeable.union {S U : Set Plane} (hs : Exchangeable S) (hu : Exchangeable U) :
    Exchangeable (S ∪ U) := by
  intro i
  rw [image_union,image_union,image_union,hs i,hu i]

theorem band_exchange {a b : ℝ} (ha : 0 < a) (hab : a < b) : Exchangeable (band a b) := by
  obtain ⟨hp,he,hd⟩ := band_cut ha hab
  have h : closure (chip b \ chip a) = band a b := by
    rw [he, Polygonal.closure_cut hp (chip_poly ha) hd]
  have him (f : Plane ≃ᵃⁱ[ℝ] Plane) (U : Set Plane) :
      f '' closure U = closure (f '' U) := f.toHomeomorph.image_closure _
  intro i
  rw [← h,him,him,him,image_sdiff mirror.injective,
    image_sdiff (place i).injective,image_sdiff (place (partner i)).injective,
    exchange,exchange]

/-- Affine height is zero at C and one on the base BD, up to a fixed scale. -/
def height (p : Plane) : ℝ :=
  side triangle.b triangle.c triangle.a - side triangle.b triangle.c p

def altitude : ℝ := side triangle.b triangle.c triangle.a

theorem altitude_pos : 0 < altitude := by
  unfold altitude
  rw [← side_cycle]
  exact triangle_good

theorem height_along (t : ℝ) :
    height (along triangle.a triangle.b t) = t*altitude ∧
    height (along triangle.a triangle.c t) = t*altitude := by
  simp only [height,altitude,along,side_combo _ _ _ _ (show 1 - t + t = 1 by ring),
    side_left,side_right]
  constructor <;> ring

theorem height_combo (p q : Plane) (s t : ℝ) (h : s+t = 1) :
    height (s • p + t • q) = s * height p + t * height q := by
  simp only [height,side_combo _ _ _ _ h]
  linear_combination -side triangle.b triangle.c triangle.a * h

theorem band_high {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ p ∈ band a b, a*altitude ≤ height p := by
  have hb := ha.trans hab
  let H := {p : Plane | a*altitude ≤ height p}
  have hc : Convex ℝ H := by
    intro p hp q hq s t hs ht hst
    change a*altitude ≤ _
    rw [height_combo p q s t hst]
    exact le_trans (le_of_eq (by rw [← add_mul,hst,one_mul]))
      (add_le_add (mul_le_mul_of_nonneg_left (show a*altitude ≤ height p from hp) hs)
        (mul_le_mul_of_nonneg_left (show a*altitude ≤ height q from hq) ht))
  have he := twice a hb
  have h₁ : ((triangle.cap b).cap (a/b)).b ∈ H := by rw [he]; exact (height_along a).1.ge
  have h₂ : ((triangle.cap b).cap (a/b)).c ∈ H := by rw [he]; exact (height_along a).2.ge
  have h₃ : (triangle.cap b).b ∈ H :=
    (mul_le_mul_of_nonneg_right hab.le altitude_pos.le).trans (height_along b).1.ge
  have h₄ : (triangle.cap b).c ∈ H :=
    (mul_le_mul_of_nonneg_right hab.le altitude_pos.le).trans (height_along b).2.ge
  exact fun _ hp => union_subset (Tri.hull_sub hc h₁ h₃ h₄) (Tri.hull_sub hc h₄ h₂ h₁) hp

theorem chip_low {a : ℝ} (ha : 0 < a) : ∀ p ∈ chip a, height p ≤ a*altitude := by
  let H := {p : Plane | height p ≤ a*altitude}
  have hc : Convex ℝ H := by
    intro p hp q hq s t hs ht hst
    change height _ ≤ a*altitude
    rw [height_combo p q s t hst]
    calc
      _ ≤ s*(a*altitude) + t*(a*altitude) :=
        add_le_add (mul_le_mul_of_nonneg_left hp hs) (mul_le_mul_of_nonneg_left hq ht)
      _ = _ := by rw [← add_mul,hst,one_mul]
  have h₀ : triangle.a ∈ H := by
    change height triangle.a ≤ _
    rw [height,sub_self]
    exact (mul_pos ha altitude_pos).le
  exact fun _ hp => Tri.hull_sub hc h₀ (height_along a).1.le (height_along a).2.le hp

theorem gap_between {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    Disjoint (band b c) (chip a) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hab altitude_pos))
    ((band_high (ha.trans hab) hbc p hp).trans (chip_low ha p hq))

end Dissections.Dodecagon.Family
