module

public import Dissections.Banks
public import Dissections.Cage
public import Dissections.AllCounts

/-!
# Simultaneous exchange of a connected row and isolated triangles

The rows attach to the retained piece at one end after reflection.
The optional isolated triangles are away from both the row and that piece.
-/

@[expose] public section
noncomputable section
namespace Dissections.DodecagonPath.Rows
open Set Metric Dodecagon.Family Dodecagon.Family.Slivers Dodecagon.Family.Chain
open Dodecagon (grid place)

variable {m n : ℕ} {d : Fin m → ℝ} {p : Fin n → ℝ}

def islands (d : Fin m → ℝ) := Puncture.holes (island d)
def base (d : Fin m → ℝ) (p : Fin n → ℝ) := closure (mainland d \ row p)
def main (d : Fin m → ℝ) (p : Fin n → ℝ) := base d p ∪ mirror '' row p
def tile (d : Fin m → ℝ) (p : Fin n → ℝ) := main d p ∪ mirror '' islands d

theorem island_cut (hd : ∀ i, d i ∈ Ioo 0 (length/3)) :
    Polygonal (islands d) ∧ Counts (islands d) m ∧
    componentsOf (islands d) = range (fun i => (island d i).region) ∧
    Polygonal (mainland d) ∧ IsPreconnected (mainland d) ∧
    (innerComponents (mainland d)).encard = (innerComponents proto).encard ∧
    proto = mainland d ∪ islands d ∧ Apart (mainland d) (islands d) :=
  Puncture.cut (island d) mesh.poly path.isConnected.isPreconnected
    (fun i => (exhibit hd i).1) (fun i => (exhibit hd i).2.1.trans (interior_mono Room.contains))
    (Slivers.separate hd)

theorem far (hd : ∀ i, d i ∈ Ioo 0 (length/3)) {x : Plane} (hx : x ∈ islands d) :
    1/6 < Chain.level x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨_,hw,hh,hh',_⟩ := ranges (hd i) m
  have hl : 1/6 < top i - thickness m (d i) := by
    linarith only [hw,hh',(room i).1]
  exact (lt_div_iff₀ altitude_pos).mpr
    ((mul_lt_mul_of_pos_right hl altitude_pos).trans_le (levels hh hi).1)

theorem away (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    Disjoint (row p) (islands d) := by
  apply disjoint_left.mpr
  intro x hx hy
  linarith only [((row_coords hp).mp hx).1.2,far hd hy]

theorem low (hd : ∀ i, d i ∈ Ioo 0 (length/3)) :
    bank ⊆ interior (mainland d) := by
  refine interior_maximal ?_ open_bank
  intro x hx
  exact subset_closure ⟨Room.contains (interior_subset (bank_in hx)),
    fun h => hx.1.not_ge (far hd h).le⟩

theorem keep (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    row p ⊆ mainland d := fun _ hx =>
  subset_closure ⟨Room.contains (Chain.fits hp hx),disjoint_left.mp (away hd hp) hx⟩

theorem sub (d : Fin m → ℝ) : mainland d ⊆ proto :=
  closure_minimal sdiff_subset mesh.poly.closed

theorem base_sub (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (p : Fin n → ℝ) :
    base d p ⊆ mainland d :=
  closure_minimal sdiff_subset (island_cut hd).2.2.2.1.closed

theorem base_old (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (p : Fin n → ℝ) :
    base d p ⊆ proto := (base_sub hd p).trans (sub d)

theorem cap_half : chip (2/5) ⊆ chip (1/2) := triangle.cap_mono (by norm_num) (by norm_num)

theorem saved (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    proto \ chip (1/2) ⊆ base d p := by
  intro x hx
  exact subset_closure ⟨subset_closure ⟨hx.1,fun e => hx.2 (cap_half (interior_subset
    (enough hd e)))⟩,fun e => hx.2 (cap_half (Chain.fits hp e))⟩

theorem latch : mirror triangle.a ∈ proto \ chip (1/2) := by
  rw [mirror_vertices.1]
  exact Cage.stays C' (by decide +kernel) (by decide +kernel)

theorem tip_not_in : triangle.a ∉ interior proto :=
  fun h => disjoint_left.mp Room.avoid latch.1 (mem_image_of_mem mirror h)

theorem joined (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    Polygonal (base d p) ∧ IsPreconnected (base d p) ∧
    Polygonal (main d p) ∧ IsPathConnected (main d p) ∧ 1 ≤ diam (main d p) := by
  obtain ⟨_,_,_,ha,hc,_⟩ := island_cut hd
  have hy : Polygonal (base d p) := (ha.remove (Chain.poly hp) (keep hd hp)).1
  have hc' : IsPreconnected (base d p) :=
    Chain.remainder hp ha hc (keep hd hp) ((low hd).trans interior_subset)
  have hm : Polygonal (main d p) := hy.overlay (Chain.poly hp).reflect
  have hs := saved hd hp latch
  have h : IsPreconnected (main d p) :=
    IsPreconnected.union _ hs (mem_image_of_mem _ (edge_sub hp (first p))) hc'
      ((Chain.connected hp).image _ mirror.continuous.continuousOn)
  have ca : triangle.a ∈ base d p :=
    (closure_mono (sdiff_subset_sdiff_left ((low hd).trans interior_subset))) (tip_limit hp)
  have pt : grid.read Room.other.c ∈ base d p := by
    exact saved hd hp Cage.anchors.2.1
  exact ⟨hy,hc',hm,hm.path ⟨⟨_,Or.inl hs⟩,h⟩,Room.distant.trans
    (dist_le_diam_of_mem hm.compact.isBounded (Or.inl ca) (Or.inl pt))⟩

theorem remote (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    Disjoint (main d p) (mirror '' islands d) := by
  have hg : Disjoint (base d p) (mirror '' islands d) :=
    Room.avoid.mono (base_old hd p) (image_mono ((enough hd).trans (interior_mono Room.contains)))
  exact disjoint_union_left.mpr ⟨hg,disjoint_image_of_injective mirror.injective (away hd hp)⟩

theorem tiled (hd : ∀ i, d i ∈ Ioo 0 (length/3)) (hp : InBox (capWidth n) p) :
    Polygonal (tile d p) ∧ Tiling (fun i => place i '' tile d p) (regularPolygon 12) := by
  obtain ⟨hv,_,_,ha,_,_,he,hg⟩ := island_cut hd
  obtain ⟨hy,he',hg'⟩ := ha.remove (Chain.poly hp) (keep hd hp)
  have eq : proto = base d p ∪ (row p ∪ islands d) := by
    rw [← union_assoc]
    exact he.trans (congrArg (· ∪ islands d) he')
  have ap : Apart (base d p) (row p ∪ islands d) :=
    Apart.join hg' (Apart.smaller hg (base_sub hd p) (Subset.refl _)) (Chain.poly hp).closed
  have inv : Exchangeable (row p ∪ islands d) := by
    apply invariant_exchange
    rw [image_union,Chain.flip hp]
    simp only [islands,Puncture.holes,image_iUnion,island,reflect_cut]
  refine ⟨(joined hd hp).2.2.1.overlay hv.reflect,?_⟩
  have h := exchange_parts hy ((Chain.poly hp).overlay hv) eq ap inv
  simp only [image_union,← union_assoc] at h
  simpa only [tile,main,base,image_union] using h

end Dissections.DodecagonPath.Rows
