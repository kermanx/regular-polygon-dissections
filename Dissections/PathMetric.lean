module

public import Dissections.RowLeast
public import Dissections.Distances

/-!
# Every finite metric in path-connected dodecagon dissections

Take the list of isolated components to be empty. All prototypes are
path connected. The positive scale is uniform in the dimension
of the cube but is obtained by compactness.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set Metric Dodecagon.Family Dodecagon.Family.Chain DodecagonPath.Rows
open Dodecagon (place)

theorem DodecagonPath.Rows.optimal (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ capWidth n ∧
    ∀ {m : ℕ} {d : Fin m → ℝ} {p q : Fin n → ℝ},
      (∀ i, d i ∈ Ioo 0 (length/3)) → InBox ε p → InBox ε q →
      hausdorffDist (tile d p) (tile d q) = dist p q ∧
      IsLeast (range fun f : Plane ≃ᵢ Plane => hausdorffDist (f '' tile d p) (tile d q))
        (dist p q) ∧
      ∀ f : Plane ≃ᵢ Plane, f '' tile d p = tile d q → p = q ∧ ∀ x, f x = x := by
  obtain ⟨ε,hε,he,h⟩ := lower n
  refine ⟨ε,hε,he,?_⟩
  intro m d p q hd hp hq
  have ht : hausdorffDist (tile d p) (tile d q) = dist p q := by
    refine (upper hd (hp.weaken he) (hq.weaken he)).antisymm ?_
    have g := h hd hp hq (IsometryEquiv.refl _)
    rwa [show ⇑(IsometryEquiv.refl Plane) = id by rfl,image_id] at g
  refine ⟨ht,⟨⟨IsometryEquiv.refl _,?_⟩,?_⟩,?_⟩
  · change hausdorffDist (id '' tile d p) (tile d q) = dist p q
    rwa [image_id]
  · rintro _ ⟨f,rfl⟩
    exact h hd hp hq f
  intro f eq
  have e := h hd hp hq f
  rw [eq,hausdorffDist_self_zero] at e
  exact ⟨dist_eq_zero.mp (e.antisymm dist_nonneg),
    rigid hd (hp.weaken he) (hq.weaken he) f eq⟩

/-- Cubes of every finite dimension, using only path-connected prototypes.
Reflections are permitted in the infimum and the minimum is attained. -/
theorem dodecagon_path_cubes (n : ℕ) :
    ∃ (ε : ℝ) (X : (Fin n → ℝ) → Set Plane), 0 < ε ∧
      (∀ p, InBox ε p → Polygonal (X p) ∧ IsPathConnected (X p) ∧
        Tiling (fun i => place i '' X p) (regularPolygon 12)) ∧
      (∀ p q, InBox ε p → InBox ε q →
        hausdorffDist (X p) (X q) = dist p q ∧
        IsLeast (range fun f : Plane ≃ᵢ Plane => hausdorffDist (f '' X p) (X q)) (dist p q) ∧
        ∀ f : Plane ≃ᵢ Plane, f '' X p = X q → p = q ∧ ∀ x, f x = x) := by
  obtain ⟨ε,hε,he,h⟩ := optimal n
  let d : Fin 0 → ℝ := Fin.elim0
  have hd : ∀ i, d i ∈ Ioo 0 (length/3) := fun i => Fin.elim0 i
  refine ⟨ε,tile d,hε,?_,fun _ _ hp hq => h hd hp hq⟩
  intro p hp
  have ht := tiled hd (hp.weaken he)
  refine ⟨ht.1,?_,ht.2⟩
  have eq : islands d = ∅ := by simp [islands,Puncture.holes]
  rw [tile,eq,image_empty,union_empty]
  exact (joined hd (hp.weaken he)).2.2.2.1

/-- Given any finite metric space, a single positive similarity factor works for
all pairs, even after allowing arbitrary independent Euclidean motions. -/
theorem dodecagon_path_metric (A : Type*) [MetricSpace A] [Fintype A] :
    ∃ (c : ℝ) (X : A → Set Plane), 0 < c ∧
      (∀ a, Polygonal (X a) ∧ IsPathConnected (X a) ∧
        Tiling (fun i => place i '' X a) (regularPolygon 12)) ∧
      (∀ a b, hausdorffDist (X a) (X b) = c * dist a b ∧
        IsLeast (range fun f : Plane ≃ᵢ Plane => hausdorffDist (f '' X a) (X b)) (c * dist a b) ∧
        ∀ f : Plane ≃ᵢ Plane, f '' X a = X b → a = b ∧ ∀ x, f x = x) := by
  obtain ⟨ε,Y,hε,valid,isom⟩ := dodecagon_path_cubes (Fintype.card A)
  obtain ⟨c,u,hc,_,box,metric⟩ := distance_coordinates A hε
  refine ⟨c,fun a => Y (u a),hc,fun a => valid _ (box a),?_⟩
  intro a b
  obtain ⟨hd,hl,hi⟩ := isom _ _ (box a) (box b)
  rw [metric a b] at hd hl
  refine ⟨hd,hl,fun f he => ⟨?_,(hi f he).2⟩⟩
  have h := metric a b
  rw [(hi f he).1,dist_self] at h
  exact dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hc.ne')

end Dissections
