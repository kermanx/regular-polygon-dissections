module

public import Dissections.Regular
public import Dissections.Checker

/-!
# What a successful certificate proves

The predicate below uses only finite lists, convex hulls, Euclidean isometries,
and topological operations. It says that *one* motion moves a whole copy.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set

/-- A shape made of exactly `t` genuine closed triangles admits a tiling by
`k` congruent copies of it, with target `S`. Reflections are allowed. -/
def HasDissection (S : Set Plane) (k t : ℕ) : Prop :=
  ∃ (cells : List (List Plane)) (proto : Set Plane) (iso : Fin k → Plane ≃ᵢ Plane),
    cells.length = t ∧ cells ≠ [] ∧
    (∀ c ∈ cells, c.length = 3 ∧ IsClosed (convexHull ℝ {p | p ∈ c}) ∧
      (interior (convexHull ℝ {p | p ∈ c})).Nonempty) ∧
    proto = (⋃ c ∈ cells, convexHull ℝ {p | p ∈ c}) ∧
    IsCompact proto ∧ IsClosed proto ∧ (interior proto).Nonempty ∧
    (∀ i, IsCompact (iso i '' proto) ∧ IsClosed (iso i '' proto) ∧
      (interior (iso i '' proto)).Nonempty) ∧
    (⋃ i, iso i '' proto) = S ∧
    Pairwise (fun i j => Disjoint (interior (iso i '' proto)) (interior (iso j '' proto)))

def Tri.vertices (T : Tri Plane) := [T.a,T.b,T.c]

theorem Tri.hull_vertices (T : Tri Plane) :
    convexHull ℝ {p | p ∈ T.vertices} = T.region := by
  unfold region
  congr 1
  ext p
  simp [vertices]

theorem Patch.compact (A : Patch Plane) : IsCompact (region A) := by
  induction A with
  | nil =>
    have he : region ([] : Patch Plane) = ∅ := by ext; simp [region]
    rw [he]; exact isCompact_empty
  | cons T A ih =>
    have he : region (T :: A) = T.region ∪ region A := by ext; simp [region]
    rw [he]; exact T.compact.union ih

theorem of_triangles {S : Set Plane} {k t : ℕ} (A : Patch Plane)
    (iso : Fin k → Plane ≃ᵃⁱ[ℝ] Plane)
    (hl : A.length = t) (hn : A ≠ []) (ha : Patch.valid A)
    (ht : Tiling (fun i => iso i '' Patch.region A) S) : HasDissection S k t := by
  refine ⟨A.map Tri.vertices,Patch.region A,fun i => (iso i).toIsometryEquiv,
    by simpa using hl, by simpa using hn,?_,?_,Patch.compact A, Patch.closed A,
    Patch.hasInterior ha hn,?_,ht.cover,ht.separate⟩
  · intro c hc
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hc
    rw [Tri.hull_vertices]
    exact ⟨rfl,T.compact.isClosed,Tri.hasInterior (ha T hT)⟩
  · ext p
    simp only [Patch.region,mem_ofPred_eq,mem_iUnion,List.mem_map]
    constructor
    · rintro ⟨T,hT,hp⟩
      exact ⟨_,⟨T,hT,rfl⟩,by rwa [Tri.hull_vertices]⟩
    · rintro ⟨_,⟨T,hT,rfl⟩,hp⟩
      exact ⟨T,hT,by rwa [Tri.hull_vertices] at hp⟩
  · intro i
    exact ⟨(Patch.compact A).image (iso i).continuous,ht.closed i,ht.thick i⟩

namespace accepts
variable {k : ℕ} {G : Grid} {B : Outline Pt} {ms : Fin k → Move}
  {A ghosts : Patch Pt} (cert : accepts G B ms A ghosts)
include cert

theorem dissection {S : Set Plane} {t : ℕ}
    (hB : (B.map G.out.read).hull = S) (hl : A.length = t)
    (ha : A.all (fun x => Quad.pos G.d (Pt.area G.d x.a x.b x.c)) = true) :
    HasDissection S k t := by
  subst S
  refine of_triangles _ _ (by rw [List.length_map,hl]) ?_ ?_ cert.tiling
  · have h := cert
    simp only [accepts,check,Bool.and_eq_true] at h
    simpa using h.1.1.1.1.1.2
  · intro _ h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact G.toChart.area_pos (List.all_eq_true.mp ha u hu)

end accepts

/-- The stronger assertion that no two of the individual triangles (even
within a single copy) have intersecting interiors. List positions matter. -/
def noOverlaps (A : Patch Plane) : Prop :=
  A.Pairwise (fun T U => Disjoint (interior T.region) (interior U.region))

theorem noOverlaps_of_weight {A : Patch Plane} (ha : Patch.valid A)
    (h : ∀ p, Patch.weight A p ≤ 1) : noOverlaps A := by
  induction A with
  | nil => exact .nil
  | cons t A ih =>
    have ht := ha t List.mem_cons_self
    have hA : Patch.valid A := fun u hu => ha u (List.mem_cons_of_mem _ hu)
    have he (p : Plane) : turns p t.a t.b t.c + Patch.weight A p ≤ 1 := by
      simpa [Patch.weight] using h p
    apply List.pairwise_cons.mpr
    constructor
    · intro u hu
      apply disjoint_left.mpr
      intro p hp hp'
      have hi := (Patch.spec (A := [t]) (by simp [Patch.valid,ht]) p).2.2 t
        List.mem_cons_self hp
      simp only [Patch.weight,List.map_singleton,List.sum_singleton] at hi
      have hj := (Patch.spec hA p).2.2 u hu hp'
      have := he p
      omega
    · apply ih hA
      intro p
      have hn := (scan_triangle p t.a t.b t.c ht).1
      have := he p
      omega

theorem accepts.all_triangles {k : ℕ} {G : Grid} {B : Outline Pt} {ms : Fin k → Move}
    {A ghosts : Patch Pt} (cert : accepts G B ms A ghosts) :
    noOverlaps (allCells fun i => ((ms i).patch G.d A).map (Tri.map G.out.read)) := by
  apply noOverlaps_of_weight
  · intro t ht
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
    exact cert.valid i t hi
  · simp only [accepts,check,Bool.and_eq_true] at cert
    obtain ⟨⟨⟨⟨⟨⟨_,_⟩,hb⟩,_⟩,_⟩,hz⟩,hs⟩ := cert
    intro p
    have h := seams_count G.out B _ ghosts hz hs p
    rw [allCells,List.map_flatMap] at h
    rw [Patch.weight_eq]
    apply le_trans _ (Outline.count_spec (Outline.test_sound G.out B hb) p).1
    exact le_of_eq h

end Dissections
