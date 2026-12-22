module

public import Dissections.Reassembly

/-!
# A variable triangular cut

The small triangle is a homothetic copy at the first vertex. The two
remaining triangles meet on a full edge. These statements hold at every
real scale strictly between zero and one.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set

def along (a b : Plane) (t : ℝ) := (1 - t) • a + t • b

theorem along_mem {S : Set Plane} (h : Convex ℝ S) {a b : Plane} (ha : a ∈ S) (hb : b ∈ S)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : along a b t ∈ S :=
  h ha hb (sub_nonneg.mpr hu) ht (sub_add_cancel _ _)

theorem along_map (f : Plane ≃ᵃⁱ[ℝ] Plane) (a b : Plane) (t : ℝ) :
    f (along a b t) = along (f a) (f b) t := by
  have he (x y : Plane) : along x y t = t • (y - x) + x := by
    apply xy_ext <;> simp [along] <;> ring
  rw [he,he]
  change f (t • (b -ᵥ a) +ᵥ a) = _
  rw [f.map_vadd,map_smul]
  congr 2
  exact f.map_vsub b a

theorem Tri.hull_sub {a b c : Plane} {S : Set Plane} (hs : Convex ℝ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : (Tri.mk a b c).region ⊆ S :=
  convexHull_min (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))) hs

theorem Tri.cycle (a b c : Plane) : (Tri.mk a b c).region = (Tri.mk c a b).region := by
  unfold Tri.region
  congr 1
  ext
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem cut_once {a b c : Plane} (h : 0 < side a b c) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    let p := along a b t
    (Tri.mk a p c).good ∧ (Tri.mk p b c).good ∧
    (Tri.mk a b c).region = (Tri.mk a p c).region ∪ (Tri.mk p b c).region ∧
    Apart (Tri.mk a p c).region (Tri.mk p b c).region := by
  let p := along a b t
  have f (x : Plane) : side a p x = t * side a b x := by
    simp only [p, along, side, add_f, smul_f]; ring
  have g (x : Plane) : side p b x = (1-t) * side a b x := by
    simp only [p, along, side, add_f, smul_f]; ring
  have h₁ : (Tri.mk a p c).good := by
    change 0 < side a p c
    rw [f]; exact mul_pos ht h
  have h₂ : (Tri.mk p b c).good := by
    change 0 < side p b c
    rw [g]; exact mul_pos (sub_pos.mpr hu) h
  have h₀ : (Tri.mk a b c).good := h
  refine ⟨h₁,h₂,Subset.antisymm ?_ ?_,?_⟩
  · intro x hx
    have ha := (Tri.sides h₀).1 x hx
    have hb := (Tri.sides h₀).2.1 x hx
    have hc := (Tri.sides h₀).2.2 x hx
    rcases le_total 0 (side p c x) with hl|hr
    · exact Or.inl (Tri.mem_of_sides h₁ hl hb (by
        change 0 ≤ side a p x
        rw [f]; exact mul_nonneg ht.le hc))
    · exact Or.inr (Tri.mem_of_sides h₂ ha (by
        change 0 ≤ side c p x
        rw [side_flip]; exact neg_nonneg.mpr hr) (by
        change 0 ≤ side p b x
        rw [g]; exact mul_nonneg (sub_nonneg.mpr hu.le) hc))
  · let T := Tri.mk a b c
    have cv : Convex ℝ T.region := convex_convexHull ℝ _
    have hp := along_mem cv T.member_a T.member_b ht.le hu.le
    exact union_subset (Tri.hull_sub cv T.member_a hp T.member_c)
      (Tri.hull_sub cv hp T.member_b T.member_c)
  · apply disjoint_left.mpr
    intro x hx hy
    have hA : 0 < side p c x := (Tri.strict h₁ hx).1
    have hB : 0 < side c p x := (Tri.strict h₂ hy).2.1
    rw [side_flip] at hB
    linarith

namespace Tri

def cap (T : Tri Plane) (t : ℝ) : Tri Plane :=
  ⟨T.a, along T.a T.b t, along T.a T.c t⟩
def band₁ (T : Tri Plane) (t : ℝ) : Tri Plane :=
  ⟨along T.a T.b t, T.b, T.c⟩
def band₂ (T : Tri Plane) (t : ℝ) : Tri Plane :=
  ⟨T.c, along T.a T.c t, along T.a T.b t⟩
def band (T : Tri Plane) (t : ℝ) : Set Plane :=
  (T.band₁ t).region ∪ (T.band₂ t).region

theorem cut {T : Tri Plane} (h : T.good) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    (T.cap t).good ∧ (T.band₁ t).good ∧ (T.band₂ t).good ∧
    T.region = T.band t ∪ (T.cap t).region ∧ Apart (T.band t) (T.cap t).region := by
  rcases T with ⟨a,b,c⟩
  change 0 < side a b c at h
  obtain ⟨h₁,h₂,e,h₃⟩ := cut_once h ht hu
  let p := along a b t
  let q := along a c t
  have h₄ : 0 < side c a p := by rw [side_cycle]; exact h₁
  have hs := cut_once h₄ (sub_pos.mpr hu) (show 1-t < 1 by linarith)
  have he : along c a (1-t) = q := by apply xy_ext <;> simp [q,along] <;> ring
  dsimp only at hs
  rw [he] at hs
  obtain ⟨h₅,h₆,hs,h₇⟩ := hs
  have hc : (Tri.mk a p q).good := by
    change 0 < side a p q
    rw [side_cycle,side_cycle]
    exact h₆
  rw [← Tri.cycle a p q] at hs h₇
  rw [← Tri.cycle a p c] at hs
  rw [hs] at e h₃
  refine ⟨hc,h₂,h₅,?_,?_⟩
  · rw [e,union_comm,← union_assoc]; rfl
  · exact (Apart.join (Apart.smaller h₃ subset_union_right (Subset.refl _))
      h₇.symm (Tri.compact _).isClosed).symm

theorem band_preconnected (T : Tri Plane) (t : ℝ) : IsPreconnected (T.band t) :=
  IsPreconnected.union T.c (T.band₁ t).member_c (T.band₂ t).member_a
    (convex_convexHull ℝ _).isPreconnected (convex_convexHull ℝ _).isPreconnected

theorem cap_mono (T : Tri Plane) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (T.cap s).region ⊆ (T.cap t).region := by
  have ht := lt_of_lt_of_le hs hst
  have he (b : Plane) : along T.a b s = along T.a (along T.a b t) (s/t) := by
    apply xy_ext <;> simp only [along,add_f,smul_f] <;> field_simp <;> ring
  have cv : Convex ℝ (T.cap t).region := convex_convexHull ℝ _
  have hp : 0 ≤ s/t := (div_pos hs ht).le
  have hu : s/t ≤ 1 := (div_le_one ht).mpr hst
  apply hull_sub cv (T.cap t).member_a
  · rw [he]
    exact along_mem cv (T.cap t).member_a (T.cap t).member_b hp hu
  · rw [he]
    exact along_mem cv (T.cap t).member_a (T.cap t).member_c hp hu

end Tri
end Dissections
