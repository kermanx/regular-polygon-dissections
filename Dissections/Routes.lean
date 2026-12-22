module

public import Dissections.PathCheck

/-!
# A bound on the number of line segments in a path

A certificate consists of layers. Each triangle in a new layer
shares a certified vertex with a triangle in the preceding layer.
An arbitrary point can reach that vertex in just one segment.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set

/-- An n-segment polygonal chain in S. Stationary segments are allowed,
so this also expresses the existence of a chain of at most n segments. -/
inductive Route (S : Set Plane) : ℕ → Plane → Plane → Prop where
  | stay {x} : x ∈ S → Route S 0 x x
  | step {x y z n} : segment ℝ x y ⊆ S → Route S n y z → Route S (n+1) x z

namespace Route
variable {S : Set Plane} {x y z : Plane} {m n : ℕ}

theorem line (h : segment ℝ x y ⊆ S) : Route S 1 x y :=
  .step h (.stay (h (right_mem_segment ℝ _ _)))

theorem start (h : Route S n x y) : x ∈ S := by
  cases h with
  | stay h => exact h
  | step h _ => exact h (left_mem_segment ℝ _ _)

theorem append (h : Route S m x y) (k : Route S n y z) : Route S (m+n) x z := by
  induction h with
  | stay => simpa using k
  | step h _ ih =>
    rw [Nat.succ_add]
    exact .step h (ih k)

theorem reverse (h : Route S n x y) : Route S n y x := by
  induction h with
  | stay h => exact .stay h
  | step h _ ih => exact ih.append (.line (by rw [segment_symm]; exact h))

theorem mono (h : Route S n x y) (hle : n ≤ m) : Route S m x y := by
  induction hle with
  | refl => exact h
  | step _ ih =>
    exact .step (y := x) (by rw [segment_same]; exact singleton_subset_iff.mpr h.start) ih

theorem image (f : Plane ≃ᵃⁱ[ℝ] Plane) (h : Route S n x y) :
    Route (f '' S) n (f x) (f y) := by
  induction h with
  | stay h => exact .stay (mem_image_of_mem _ h)
  | @step x y z n h _ ih =>
    refine .step ?_ ih
    let g := f.toAffineEquiv.toAffineMap
    change segment ℝ (g x) (g y) ⊆ g '' S
    rw [← image_segment]
    exact image_mono h

end Route

def BoundedRoutes (S : Set Plane) (n : ℕ) : Prop := ∀ x ∈ S, ∀ y ∈ S, Route S n x y

theorem BoundedRoutes.image {S : Set Plane} {n : ℕ} (h : BoundedRoutes S n)
    (f : Plane ≃ᵃⁱ[ℝ] Plane) : BoundedRoutes (f '' S) n := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (h _ hx _ hy).image _

namespace Layers

def attached (A B : Patch Pt) : Bool :=
  B.all fun t => A.any fun u => t.vs.any fun p => u.vs.any fun q => p.eqb q

def check : Patch Pt → List (Patch Pt) → Bool
  | _, [] => true
  | A, B :: L => attached A B && check B L

def region (G : Chart) (A : Patch Pt) := Patch.region (A.map (Tri.map G.read))

def reaches (S K : Set Plane) (n : ℕ) (U : Set Plane) : Prop :=
  ∀ x ∈ U, ∃ p ∈ K, Route S n x p

theorem reaches.next {S K : Set Plane} {G : Chart} {A B : Patch Pt} {n : ℕ}
    (h : reaches S K n (region G A)) (hc : attached A B = true)
    (hb : region G B ⊆ S) : reaches S K (n+1) (region G B) := by
  simp only [attached,List.all_eq_true,List.any_eq_true,Pt.eqb_iff] at hc
  rintro x ⟨_,hT,hx⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hT
  obtain ⟨u,hu,p,hp,_,hq,rfl⟩ := hc _ ht
  obtain ⟨q,hk,hr⟩ := h _ ⟨_,List.mem_map_of_mem hu,Tri.read_mem G hq⟩
  have hv : Convex ℝ (t.map G.read).region := convex_convexHull ℝ _
  exact ⟨q,hk,.step (fun _ hy => hb ⟨_,List.mem_map_of_mem ht,
    hv.segment_subset hx (Tri.read_mem G hp) hy⟩) hr⟩

theorem propagate {G : Chart} {A : Patch Pt} {L : List (Patch Pt)} {n : ℕ}
    {S K : Set Plane} (hs : region G (A :: L).flatten ⊆ S)
    (h : reaches S K n (region G A)) (hc : check A L = true) :
    reaches S K (n+L.length) (region G (A :: L).flatten) := by
  induction L generalizing A n with
  | nil => simpa using h
  | cons B L ih =>
    rw [check,Bool.and_eq_true] at hc
    have un (A : Patch Pt) (R : List (Patch Pt)) :
        region G (A :: R).flatten = region G A ∪ region G R.flatten := by
      rw [List.flatten_cons,region,List.map_append,Patch.union_append]
      rfl
    rw [un] at hs ⊢
    have hb : region G (B :: L).flatten ⊆ S := (union_subset_iff.mp hs).2
    have hb' : region G B ⊆ S := by rw [un] at hb; exact (union_subset_iff.mp hb).1
    have hr := ih hb (h.next hc.1 hb') hc.2
    rw [List.length_cons,show n + (L.length + 1) = (n+1) + L.length by omega]
    rintro p (hp|hp)
    · obtain ⟨q,hq,hr⟩ := h p hp
      exact ⟨q,hq,hr.mono (by omega)⟩
    · exact hr _ hp

theorem vertex_center (G : Chart) {A : Patch Pt} {L : List (Patch Pt)} (p : Pt)
    (ha : A.all (fun t => t.vs.any (fun x => p.eqb x)) = true)
    (hc : check A L = true) :
    BoundedRoutes (region G (A :: L).flatten) ((1+L.length)+(1+L.length)) := by
  let S := region G (A :: L).flatten
  have h : reaches S {G.read p} 1 (region G A) := by
    simp only [List.all_eq_true,List.any_eq_true,Pt.eqb_iff] at ha
    rintro x ⟨_,hT,hx⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hT
    obtain ⟨_,hp,rfl⟩ := ha t ht
    have hv : Convex ℝ (t.map G.read).region := convex_convexHull ℝ _
    exact ⟨_,rfl,Route.line (fun _ hy => ⟨_,
      List.mem_map_of_mem (List.mem_flatten.mpr ⟨A,List.mem_cons_self,ht⟩),
      hv.segment_subset hx (Tri.read_mem G hp) hy⟩)⟩
  have hr := propagate (G := G) (Subset.refl _) h hc
  intro x hx y hy
  obtain ⟨_,hp,hx⟩ := hr x hx
  obtain ⟨_,hq,hy⟩ := hr y hy
  rw [mem_singleton_iff] at hp hq
  rw [hp] at hx
  rw [hq] at hy
  exact hx.append hy.reverse

theorem face_center (G : Chart) (t : Tri Pt) {L : List (Patch Pt)}
    (hc : check [t] L = true) :
    BoundedRoutes (region G ([t] :: L).flatten) ((L.length+1)+L.length) := by
  let S := region G ([t] :: L).flatten
  let K := (t.map G.read).region
  have hs : K ⊆ S := fun _ h => ⟨_,List.mem_map_of_mem
    (List.mem_flatten.mpr ⟨[t],List.mem_cons_self,List.mem_cons_self⟩),h⟩
  have h : reaches S K 0 (region G [t]) := by
    rw [region,List.map_singleton,Patch.region_single]
    exact fun _ hx => ⟨_,hx,.stay (hs hx)⟩
  have hr := propagate (G := G) (Subset.refl _) h hc
  rw [zero_add] at hr
  intro x hx y hy
  obtain ⟨p,hp,hx⟩ := hr _ hx
  obtain ⟨q,hq,hy⟩ := hr _ hy
  have hv : Convex ℝ K := convex_convexHull ℝ _
  exact (hx.append (.line ((hv.segment_subset hp hq).trans hs))).append hy.reverse

end Layers
end Dissections
