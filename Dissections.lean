module

public import Dissections.Circle
public import Dissections.Result
public import Dissections.Decagon
public import Dissections.Dodecagon
public import Dissections.Formula
public import Dissections.Area
public import Dissections.FiniteMetric
public import Dissections.Window
public import Dissections.ShapeMetric
public import Dissections.Closed
public import Dissections.PentagonRoutes
public import Dissections.DecagonPathRoutes
public import Dissections.DodecagonPathRoutes
public import Dissections.AllCounts
public import Dissections.Combined

/-!
# Congruent planar dissections

See `HasDissection` for the statement entirely in terms of triangle hulls,
compact sets and Euclidean isometries. The unit polygons are by definition
the convex hulls of the equally spaced points (cos(2πi/n), sin(2πi/n)).
-/

@[expose] public section
namespace Dissections

/-- A regular decagon admits eight congruent copies of one union of 31 triangles. -/
theorem decagon_in_eight : HasDissection (regularPolygon 10) 8 31 :=
  Decagon.certificate.dissection Decagon.target (by rfl) Decagon.prototype_positive

/-- A regular dodecagon admits sixteen congruent copies of one union of 17 triangles. -/
theorem dodecagon_in_sixteen : HasDissection (regularPolygon 12) 16 17 :=
  Dodecagon.certificate.dissection Dodecagon.target (by rfl) Dodecagon.prototype_positive

theorem decagon_triangles : noOverlaps (allCells fun i =>
    ((Decagon.motions i).patch 5 Decagon.prototype).map (Tri.map Decagon.grid.out.read)) :=
  Decagon.certificate.all_triangles

theorem dodecagon_triangles : noOverlaps (allCells fun i =>
    ((Dodecagon.motions i).patch 3 Dodecagon.prototype).map (Tri.map Dodecagon.grid.out.read)) :=
  Dodecagon.certificate.all_triangles

open Set Metric Dodecagon.Family in
/-- One fixed array of 16 Euclidean motions tiles the regular dodecagon
with a Lipschitz family of pairwise noncongruent 21-triangle prototypes.
The parameter is recoverable from a component diameter. -/
theorem dodecagon_continuum :
    ∃ (X : ℝ → Set Plane) (g : Fin 16 → Plane ≃ᵢ Plane) (L : ℝ),
      0 < L ∧ L = (2 - Real.sqrt 3) / Real.sqrt 6 ∧
      (∀ t ∈ Ioc (0 : ℝ) (1/2),
        (∃ P : Patch Plane, P.length = 21 ∧ Patch.valid P ∧
          noOverlaps P ∧ X t = Patch.region P) ∧
        Tiling (fun i => g i '' X t) (regularPolygon 12) ∧
        (∀ i, (componentsOf (g i '' X t)).ncard = 11) ∧
        (∀ i, (innerComponents (g i '' X t)).ncard = 11) ∧
        IsLeast {d : ℝ | ∃ p ∈ X t, diam (connectedComponentIn (X t) p) = d} (t * L)) ∧
      (∀ s t : ℝ, hausdorffDist (X s) (X t) ≤ |s-t| * L) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Ioc (0 : ℝ) (1/2),
        ∀ f : Plane ≃ᵢ Plane, f '' X s = X t → s = t) := by
  refine ⟨shape, fun i => (Dodecagon.place i).toIsometryEquiv, length,
    equilateral.1, length_exact, ?_, variation, fun _ hs _ ht => parameter_unique hs ht⟩
  intro t ht
  have h₁ : t < 1 := ht.2.trans_lt (by norm_num)
  exact ⟨⟨cells t, rfl, cells_valid ht.1 h₁, cells_noOverlaps ht.1 ht.2, (cells_region t).symm⟩,
    tiling ht.1 h₁, part_closed_components ht.1 ht.2, part_components ht.1 ht.2, minimum ht.1 ht.2⟩

open Set MeasureTheory

/-- A tiling by congruent path-connected sets. The parameters fix the
number of sides, the number of copies, a triangulation size, the exact
number of interior components and an upper bound for straight segments
between any two points in the same closed part. -/
def ConnectedDissection (n k faces components links : ℕ) : Prop :=
  ∃ (X : Set Plane) (g : Fin k → Plane ≃ᵢ Plane),
    Triangulated X faces ∧ IsPathConnected X ∧
    Tiling (fun i => g i '' X) (regularPolygon n) ∧
    ∀ i, Triangulated (g i '' X) faces ∧
      IsPathConnected (g i '' X) ∧ BoundedRoutes (g i '' X) links ∧
      (componentsOf (g i '' X)).ncard = 1 ∧
      (innerComponents (g i '' X)).ncard = components ∧
      0 < volume (g i '' X) ∧ volume (g i '' X) < ⊤ ∧
      volume (regularPolygon n) = (k : ENNReal) * volume (g i '' X)

/-- Congruent and path connected in all three cases. -/
theorem connected_dissections :
    ConnectedDissection 5 4 175 91 44 ∧
    ConnectedDissection 10 8 295 165 56 ∧
    ConnectedDissection 12 16 151 91 45 := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨Pentagon.proto,fun i => (Pentagon.place i).toIsometryEquiv,
      Pentagon.mesh,Pentagon.path,Pentagon.tiling,fun i => ?_⟩
    refine ⟨Pentagon.part_mesh i,Pentagon.part_path i,Pentagon.part_routes i,
      Pentagon.part_closed_components i,Pentagon.part_components i,?_⟩
    simp only [Nat.cast_ofNat]
    exact Pentagon.part_area i
  · refine ⟨DecagonPath.proto,fun i => (DecagonPath.place i).toIsometryEquiv,
      DecagonPath.mesh,DecagonPath.path,DecagonPath.tiling,fun i => ?_⟩
    refine ⟨DecagonPath.part_mesh i,DecagonPath.part_path i,DecagonPath.part_routes i,
      DecagonPath.part_closed_components i,DecagonPath.part_components i,?_⟩
    simp only [Nat.cast_ofNat]
    exact DecagonPath.part_area i
  · refine ⟨DodecagonPath.proto,fun i => (Dodecagon.place i).toIsometryEquiv,
      DodecagonPath.mesh,DodecagonPath.path,DodecagonPath.tiling,fun i => ?_⟩
    refine ⟨DodecagonPath.part_mesh i,DodecagonPath.part_path i,DodecagonPath.part_routes i,
      DodecagonPath.part_closed_components i,DodecagonPath.part_components i,?_⟩
    simp only [Nat.cast_ofNat]
    exact DodecagonPath.part_area i

end Dissections
