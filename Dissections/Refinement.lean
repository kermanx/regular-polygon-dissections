module

public import Dissections.Cut
public import Dissections.Dodecagon

/-!
# Isolating an equilateral triangle in the 12-gon prototype

Replace just the fourth block BAEF by a four-triangle subdivision, inserting
D on AE and C on FB. The two subdivisions have the same ray count everywhere.
-/

@[expose] public section
namespace Dissections
open Set

theorem Chart.valid_of_all (G : Chart) {L : Patch Pt}
    (h : L.all (fun T => Quad.pos G.d (Pt.area G.d T.a T.b T.c)) = true) :
    Patch.valid (L.map (Tri.map G.read)) := by
  intro _ ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact G.area_pos (List.all_eq_true.mp h u hu)

/-- A supporting line of the first triangle with the second on the other side. -/
def beyond (d : ℕ) (T U : Tri Pt) : Bool :=
  T.edges.any fun e => U.vs.all (fun p => Quad.nn d (Pt.area d e.2 e.1 p))

theorem beyond_sound {G : Chart} {T U : Tri Pt}
    (hv : (T.map G.read).good) (h : beyond G.d T U = true) :
    Apart (T.map G.read).region (U.map G.read).region := by
  obtain ⟨⟨a,b⟩,he,hu⟩ := List.any_eq_true.mp h
  apply disjoint_left.mpr
  intro x ht hx
  have h₁ : 0 < side (G.read a) (G.read b) x := by
    have hs := Tri.strict hv ht
    simp only [Tri.edges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hs.2.2
    · exact hs.1
    · exact hs.2.1
  have h₂ : 0 ≤ side (G.read b) (G.read a) x := by
    replace hx := interior_subset hx
    rw [← Tri.hull_vs,Tri.map_vs] at hx
    refine side_hull _ _ ?_ x hx
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact G.area_nn (List.all_eq_true.mp hu p hp)
  rw [side_flip] at h₂
  linarith

theorem apart_patch {G : Chart} {T : Tri Pt} {L : Patch Pt}
    (hv : (T.map G.read).good) (hl : Patch.valid (L.map (Tri.map G.read)))
    (h : L.all (fun U => beyond G.d T U || beyond G.d U T) = true) :
    Apart (T.map G.read).region (Patch.region (L.map (Tri.map G.read))) := by
  apply disjoint_left.mpr
  intro x ht hx
  obtain ⟨u,hu,y,hy,huy⟩ := find_open_piece Tri.region (fun t => t.compact.isClosed)
    (isOpen_interior.inter isOpen_interior) ⟨x,ht,hx⟩
    (ts := L.map (Tri.map G.read)) (fun _ hq => interior_subset hq.2)
  have hgu := hl u hu
  obtain ⟨v,hvL,rfl⟩ := List.mem_map.mp hu
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h v hvL) with h|h
  · exact disjoint_left.mp (beyond_sound hv h) hy.1 huy
  · exact disjoint_left.mp (beyond_sound hgu h) huy hy.1

namespace Dodecagon.Family

def A := pt 0 (-12) 12 0
def B := pt (-12) (-4) 0 8
def C := pt (-6) (-6) (-18) 18
def D := pt 6 (-14) (-6) 10
def E := pt 6 (-12) 0 6
def F := pt (-9) (-3) (-3) 9

def seed : Tri Pt := ⟨C,B,D⟩
def extra : Patch Pt := [⟨B,A,D⟩,⟨C,D,E⟩,⟨C,E,F⟩]
def initial : Patch Pt := [⟨B,E,F⟩,⟨B,A,E⟩]
def fixed : Patch Pt := extra ++ (prototype.take 7 ++ prototype.drop 9)
def outline : Outline Pt := ⟨E,B,[F],[A]⟩

noncomputable section
def triangle := seed.map grid.read
def rest := fixed.map (Tri.map grid.read)

theorem valid : Patch.valid (triangle :: rest) := by
  change Patch.valid ((seed :: fixed).map (Tri.map grid.read))
  apply Chart.valid_of_all
  decide +kernel

theorem triangle_good : triangle.good := valid triangle List.mem_cons_self

theorem rest_valid : Patch.valid rest :=
  fun T hT => valid T (List.mem_cons_of_mem _ hT)

theorem separate : Apart triangle.region (Patch.region rest) := by
  apply apart_patch (G := grid.toChart) (T := seed) (L := fixed) triangle_good rest_valid
  decide +kernel

theorem same_block :
    Patch.region (initial.map (Tri.map grid.read)) =
      Patch.region ((seed :: extra).map (Tri.map grid.read)) := by
  apply Patch.equal_of_counts
  · apply Chart.valid_of_all; decide +kernel
  · apply Chart.valid_of_all; decide +kernel
  · intro p
    rw [Patch.weight_eq, Patch.weight_eq]
    exact (seams_count grid.toChart outline initial [] (by rfl) (by decide +kernel) p).trans
      (seams_count grid.toChart outline (seed :: extra) [⟨A,E,D⟩, ⟨F,B,C⟩]
        (by decide +kernel) (by decide +kernel) p).symm

theorem refinement : proto = triangle.region ∪ Patch.region rest := by
  let U := prototype.take 7
  let V := prototype.drop 9
  let f := Tri.map grid.read
  change Patch.region ((U ++ (initial ++ V)).map f) =
    triangle.region ∪ Patch.region ((extra ++ (U ++ V)).map f)
  simp only [List.map_append,Patch.union_append]
  unfold f
  rw [same_block, List.map_cons, Patch.union_cons]
  change _ = (seed.map grid.read).region ∪ _
  ext p
  simp only [mem_union]
  tauto

end
end Dodecagon.Family
end Dissections
