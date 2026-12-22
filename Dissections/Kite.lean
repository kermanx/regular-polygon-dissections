module

public import Dissections.ChainCoordinates

/-!
# A symmetric quadrilateral with a fixed axial diagonal

Coordinates are dimensionless. A unit of offset has Euclidean length L.
-/

@[expose] public section
noncomputable section
namespace Dissections.Dodecagon.Family.Chain
open Set Metric Slivers

def kite (s H W : ℝ) := {p : Plane | |offset p| * H + |level p-s| * W ≤ W * H}

def back (s H W : ℝ) : Tri Plane :=
  ⟨point (s+H) 0,point s W,point s (-W)⟩

set_option maxHeartbeats 1500000 in
theorem oriented (s u t v r w : ℝ) :
    side (point s u) (point t v) (point r w) =
      ((t-s)*(w-u)-(v-u)*(r-s))*altitude := by
  simp only [side,point_coords,altitude]
  ring

variable {s H W t u : ℝ}

theorem back_good (hh : 0 < H) (hw : 0 < W) : (back s H W).good := by
  simp only [Tri.good,back,oriented]
  rw [show (s-(s+H))*(-W-0)-(W-0)*(s-(s+H)) = 2*W*H by ring]
  exact mul_pos (by positivity) altitude_pos

theorem sides_iff {T : Tri Plane} (hg : T.good) (p : Plane) :
    p ∈ T.region ↔ 0 ≤ side T.b T.c p ∧ 0 ≤ side T.c T.a p ∧
      0 ≤ side T.a T.b p :=
  ⟨fun h => ⟨(Tri.sides hg).1 p h,(Tri.sides hg).2.1 p h,(Tri.sides hg).2.2 p h⟩,
    fun h => Tri.mem_of_sides hg h.1 h.2.1 h.2.2⟩

theorem front_iff (hh : 0 < H) (hw : 0 < W) :
    point t u ∈ (cut s W H).region ↔ t ≤ s ∧ |u| * H + (s-t)*W ≤ W*H := by
  rw [sides_iff (good hw hh)]
  simp only [cut,oriented,mul_nonneg_iff_of_pos_right altitude_pos]
  constructor
  · rintro ⟨a,b,c⟩
    have h : t ≤ s := le_of_mul_le_mul_left (by linarith only [a] : W*t ≤ W*s) hw
    exact ⟨h,by rcases le_total 0 u with e|e
                · rw [abs_of_nonneg e]; linarith only [b,c]
                · rw [abs_of_nonpos e]; linarith only [b,c]⟩
  · rintro ⟨a,b⟩
    have e := mul_le_mul_of_nonneg_left a hw.le
    have k := mul_le_mul_of_nonneg_right (le_abs_self u) hh.le
    have l := mul_le_mul_of_nonneg_right (neg_le_abs u) hh.le
    exact ⟨by linarith only [e],by linarith only [k,l,b],by linarith only [k,l,b]⟩

theorem back_iff (hh : 0 < H) (hw : 0 < W) :
    point t u ∈ (back s H W).region ↔ s ≤ t ∧ |u| * H + (t-s)*W ≤ W*H := by
  rw [sides_iff (back_good hh hw)]
  simp only [back,oriented,mul_nonneg_iff_of_pos_right altitude_pos]
  constructor
  · rintro ⟨a,b,c⟩
    have h : s ≤ t := le_of_mul_le_mul_left (by linarith only [a] : W*s ≤ W*t) hw
    exact ⟨h,by rcases le_total 0 u with e|e
                · rw [abs_of_nonneg e]; linarith only [b,c]
                · rw [abs_of_nonpos e]; linarith only [b,c]⟩
  · rintro ⟨a,b⟩
    have e := mul_le_mul_of_nonneg_left a hw.le
    have k := mul_le_mul_of_nonneg_right (le_abs_self u) hh.le
    have l := mul_le_mul_of_nonneg_right (neg_le_abs u) hh.le
    exact ⟨by linarith only [e],by linarith only [k,l,b],by linarith only [k,l,b]⟩

theorem mem_kite : point t u ∈ kite s H W ↔ |u| * H + |t-s| * W ≤ W * H := by
  simp only [kite,mem_ofPred_eq,level_point,offset_point]

theorem kite_split (hh : 0 < H) (hw : 0 < W) :
    kite s H W = (cut s W H).region ∪ (back s H W).region := by
  ext x
  let t := level x
  let u := offset x
  have eq : x = point t u := (recover x).symm
  rw [eq,mem_kite,mem_union,front_iff hh hw,back_iff hh hw]
  rcases le_total t s with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact ⟨fun g => Or.inl ⟨h,g⟩,fun g => g.elim And.right fun e =>
      by rw [le_antisymm h e.1]; simpa [le_antisymm h e.1] using e.2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨fun g => Or.inr ⟨h,g⟩,fun g => g.elim (fun e =>
      by rw [le_antisymm h e.1]; simpa [le_antisymm h e.1] using e.2) And.right⟩

theorem poly_kite (s : ℝ) (hh : 0 < H) (hw : 0 < W) :
    Polygonal (kite s H W) := by
  rw [kite_split hh hw]
  refine (Polygonal.tri (good hw hh)).union (.tri (back_good hh hw)) ?_
  apply disjoint_left.mpr
  intro x hf hb
  have ha := (Tri.strict (good hw hh) hf).1
  have hc := (Tri.strict (back_good hh hw) hb).1
  change 0 < side (point s (-W)) (point s W) x at ha
  change 0 < side (point s W) (point s (-W)) x at hc
  unfold side at ha hc
  linarith only [ha,hc]

theorem range_kite (hh : 0 < H) (hw : 0 < W) {p : Plane} (hp : p ∈ kite s H W) :
    |level p-s| ≤ H ∧ |offset p| ≤ W := by
  change |offset p| * H + |level p-s| * W ≤ W * H at hp
  constructor
  · exact le_of_mul_le_mul_right (by linarith only [hp,mul_nonneg (abs_nonneg (offset p)) hh.le] : |level p-s| * W ≤ H * W) hw
  · exact le_of_mul_le_mul_right (by linarith only [hp,mul_nonneg (abs_nonneg (level p-s)) hw.le] : |offset p| * H ≤ W * H) hh

theorem radius (hh : 0 < H) (hw : H ≤ W) {p : Plane} (hp : p ∈ kite s H W) :
    dist p (point s 0) ≤ W * length := by
  change |offset p| * H + |level p-s| * W ≤ W * H at hp
  have he : |offset p| + |level p-s| ≤ W := le_of_mul_le_mul_right
    (by linarith only [hp,mul_le_mul_of_nonneg_left hw (abs_nonneg (level p-s))] :
      (|offset p| + |level p-s|)*H ≤ W*H) hh
  calc
    _ ≤ dist p (point (level p) 0) + dist (point (level p) 0) (point s 0) := dist_triangle _ _ _
    _ ≤ |offset p| * length + |level p-s| * length := by
      apply add_le_add
      · calc
          _ = dist (point (level p) (offset p)) (point (level p) 0) := by rw [recover]
          _ ≤ _ := by rw [width,sub_zero]
      · rw [axis,axis,along_change]
        exact mul_le_mul_of_nonneg_left axis_short (abs_nonneg _)
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right he equilateral.1.le

theorem diam_bound (hh : 0 < H) (hw : H ≤ W) {p q : Plane}
    (hp : p ∈ kite s H W) (hq : q ∈ kite s H W) :
    dist p q ≤ 2 * W * length := by
  linarith only [dist_triangle_right p q (point s 0),radius hh hw hp,radius hh hw hq]

theorem tips (s : ℝ) (_hh : 0 < H) (hw : 0 < W) :
    point s (-W) ∈ kite s H W ∧ point s W ∈ kite s H W ∧
    dist (point s (-W)) (point s W) = 2 * W * length := by
  simp only [mem_kite,sub_self,abs_zero,zero_mul,add_zero,abs_neg,abs_of_pos hw,
    le_refl,true_and,width]
  rw [abs_of_neg (by linarith : -W-W < 0)]
  ring

theorem convex_kite (s : ℝ) (hh : 0 < H) (hw : 0 < W) : Convex ℝ (kite s H W) := by
  intro x hx y hy a b ha hb hab
  change |offset x| * H + |level x-s| * W ≤ W*H at hx
  change |offset y| * H + |level y-s| * W ≤ W*H at hy
  change |offset _| * H + |level _-s| * W ≤ W*H
  rw [affine_offset _ _ _ _ hab,affine_level _ _ _ _ hab,
    show a * level x+b * level y-s = a*(level x-s)+b*(level y-s) by
      linear_combination s * hab]
  have h (x y : ℝ) : |a*x+b*y| ≤ a*|x| + b*|y| := by
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  linarith only [mul_le_mul_of_nonneg_right (h (offset x) (offset y)) hh.le,
    mul_le_mul_of_nonneg_right (h (level x-s) (level y-s)) hw.le,
    mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
    congrArg (· * (W*H)) hab]

end Dissections.Dodecagon.Family.Chain
