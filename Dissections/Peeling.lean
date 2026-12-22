module

public import Dissections.PathCheck
public import Dissections.Polygonal

/-!
# Removing a region along a connected interface

A preconnected finite union of compact triangles is path connected
whenever it is nonempty. This also applies to the pieces after clipping.
-/

@[expose] public section
noncomputable section
namespace Dissections
open Set

theorem connected_remainder {A Y Z E : Set Plane} (ha : IsPreconnected A)
    (hy : IsClosed Y) (hz : IsClosed Z) (he : IsPreconnected E) (eq : A = Y ∪ Z)
    (h₁ : Y ∩ Z ⊆ E) (h₂ : E ⊆ Y) (hne : E.Nonempty) : IsPreconnected Y := by
  rw [eq] at ha
  apply isPreconnected_closed_iff.mpr
  intro U V hu hv hs u v
  have meet (P Q : Set Plane) (hp : IsClosed P) (hq : IsClosed Q)
      (h : Y ⊆ P ∪ Q) (p : (Y ∩ P).Nonempty) (q : (Y ∩ Q).Nonempty)
      (hpe : (E ∩ P).Nonempty) : (Y ∩ (P ∩ Q)).Nonempty := by
    have sub : Y ∪ Z ⊆ (P ∪ Z) ∪ (Y ∩ Q) := by
      rintro x (hx|hx)
      · exact (h hx).elim (fun f => Or.inl (Or.inl f)) (fun f => Or.inr ⟨hx,f⟩)
      exact Or.inl (Or.inr hx)
    obtain ⟨x,hx,hp'⟩ := p
    obtain ⟨y,hy',hq'⟩ := q
    obtain ⟨z,_,ez,hz',eq'⟩ := isPreconnected_closed_iff.mp ha _ _ (hp.union hz) (hy.inter hq)
      sub ⟨x,Or.inl hx,Or.inl hp'⟩ ⟨y,Or.inl hy',hy',hq'⟩
    rcases ez with e|e
    · exact ⟨z,hz',e,eq'⟩
    obtain ⟨w,hw,f⟩ := isPreconnected_closed_iff.mp he _ _ hp hq (h₂.trans h)
      hpe ⟨z,h₁ ⟨hz',e⟩,eq'⟩
    exact ⟨w,h₂ hw,f⟩
  obtain ⟨x,hx⟩ := hne
  rcases hs (h₂ hx) with h|h
  · exact meet U V hu hv hs u v ⟨x,hx,h⟩
  rw [inter_comm U V]
  exact meet V U hv hu (union_comm U V ▸ hs) v u ⟨x,hx,h⟩

theorem Polygonal.path {S : Set Plane} (h : Polygonal S) (hc : IsConnected S) :
    IsPathConnected S := by
  classical
  obtain ⟨x,hx⟩ := hc.nonempty
  refine ⟨x,hx,?_⟩
  intro y hy
  by_contra hn
  obtain ⟨L,_,_,rfl⟩ := h
  let A := Patch.region L
  let U := {z ∈ A | JoinedIn A x z}
  let V := {z ∈ A | ¬JoinedIn A x z}
  have cl (P : Plane → Prop) (hp : ∀ a b, JoinedIn A a b → P a → P b) :
      IsClosed {z ∈ A | P z} := by
    let I := {T : Tri Plane | T ∈ L ∧ P T.a}
    have hi : I.Finite := (List.finite_toSet L).subset (fun _ h => h.1)
    have he : {z ∈ A | P z} = ⋃ T ∈ I, T.region := by
      have pair {T : Tri Plane} (ht : T ∈ L) {z : Plane} (hz : z ∈ T.region) :
          JoinedIn A T.a z := by
        have hc' : IsPathConnected T.region :=
          (convex_convexHull ℝ _).isPathConnected ⟨T.a,T.member_a⟩
        exact (hc'.joinedIn _ T.member_a _ hz).mono (fun _ e => ⟨T,ht,e⟩)
      ext z
      constructor
      · rintro ⟨⟨T,ht,hz⟩,p⟩
        exact mem_iUnion₂.mpr ⟨T,⟨ht,hp _ _ (pair ht hz).symm p⟩,hz⟩
      intro h
      obtain ⟨T,ht,hz⟩ := mem_iUnion₂.mp h
      exact ⟨⟨T,ht.1,hz⟩,hp _ _ (pair ht.1 hz) ht.2⟩
    rw [he]
    exact hi.isClosed_biUnion (fun T _ => T.compact.isClosed)
  have hu : IsClosed U := cl _ (fun _ _ h g => g.trans h)
  have hv : IsClosed V := cl _ (fun _ _ h g e => g (e.trans h.symm))
  have cov : A ⊆ U ∪ V := fun z hz =>
    (em (JoinedIn A x z)).elim (fun e => Or.inl ⟨hz,e⟩) (fun e => Or.inr ⟨hz,e⟩)
  obtain ⟨z,_,a,b⟩ := isPreconnected_closed_iff.mp hc.isPreconnected U V hu hv cov
    ⟨x,hx,hx,JoinedIn.refl hx⟩ ⟨y,hy,hy,hn⟩
  exact b.2 a.2

end Dissections
