module

public import PlanarHom.PlaneDrawingFiniteStripPlacement

/-!
# Plane drawing of a finite disjoint union

The index tags retain every vertex and edge occurrence. Compact support
gives one scale for all component drawings, and the finite strip placement
separates distinct indices.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.MultiGraph

variable {I : Type*} {V E : I → Type*}

/-- A vertex-disjoint finite family of directed multigraphs, with every
component index retained in both vertex and edge types. -/
def finiteDisjointUnion (G : ∀ i, MultiGraph (V i) (E i)) :
    MultiGraph (Σ i, V i) (Σ i, E i) where
  src e := ⟨e.1, (G e.1).src e.2⟩
  dst e := ⟨e.1, (G e.1).dst e.2⟩

/-- The canonical strip placement is a literal drawing of the finite
disjoint union of any supplied family of plane drawings. -/
def finiteDisjointDrawing [Finite I]
    (hV : ∀ i, Finite (V i)) (hE : ∀ i, Finite (E i))
    (G : ∀ i, MultiGraph (V i) (E i))
    (D : ∀ i, PlaneDrawing (G i)) :
    PlaneDrawing (finiteDisjointUnion G) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  have hcompact : IsCompact (⋃ i, (D i).support) := by
    apply isCompact_iUnion
    intro i
    letI : Finite (V i) := hV i
    letI : Finite (E i) := hE i
    exact (D i).isCompact_support
  let boundWitness := hcompact.isBounded.subset_ball_lt 1 (0 : Plane)
  let R : ℝ := Classical.choose boundWitness
  have hR : 1 < R := (Classical.choose_spec boundWitness).1
  have hbound : (⋃ i, (D i).support) ⊆ Metric.ball 0 R :=
    (Classical.choose_spec boundWitness).2
  have hRpos : 0 < R := by linarith
  have hinside (i : I) (p : Plane) (hp : p ∈ (D i).support) :
      dist p 0 < R := by
    exact Metric.mem_ball.mp (hbound (Set.mem_iUnion.mpr ⟨i, hp⟩))
  have hseparate (i j : I) (p q : Plane)
      (hp : p ∈ (D i).support) (hq : q ∈ (D j).support)
      (h : finiteStripPlace R i p = finiteStripPlace R j q) :
      i = j :=
    finiteStripPlace_separated R hRpos i j p q
      (hinside i p hp) (hinside j q hq) h
  refine
    { point := fun a => finiteStripPlace R a.1 ((D a.1).point a.2)
      point_injective := ?_
      curve := fun a =>
        ⟨fun t => finiteStripPlace R a.1 ((D a.1).curve a.2 t),
          (finiteStripPlace_continuous R a.1).comp
            ((D a.1).curve a.2).continuous⟩
      curve_zero := ?_
      curve_one := ?_
      interior_injective := ?_
      interior_avoids := ?_ }
  · rintro ⟨i, u⟩ ⟨j, v⟩ heq
    have hij : i = j := hseparate i j _ _
      (Or.inl ⟨u, rfl⟩) (Or.inl ⟨v, rfl⟩) heq
    subst j
    have huv : (D i).point u = (D i).point v :=
      finiteStripPlace_injective R hRpos i heq
    exact congrArg (Sigma.mk i) ((D i).point_injective huv)
  · rintro ⟨i, e⟩
    exact congrArg (finiteStripPlace R i) ((D i).curve_zero e)
  · rintro ⟨i, e⟩
    exact congrArg (finiteStripPlace R i) ((D i).curve_one e)
  · rintro ⟨i, e⟩ ⟨j, f⟩ s t hs ht heq
    have hi : (D i).curve e s ∈ (D i).support :=
      Or.inr (Set.mem_iUnion.mpr ⟨e, ⟨s, rfl⟩⟩)
    have hj : (D j).curve f t ∈ (D j).support :=
      Or.inr (Set.mem_iUnion.mpr ⟨f, ⟨t, rfl⟩⟩)
    have hij : i = j := hseparate i j _ _ hi hj heq
    subst j
    have hraw : (D i).curve e s = (D i).curve f t :=
      finiteStripPlace_injective R hRpos i heq
    obtain ⟨hef, hst⟩ := (D i).interior_injective e f s t hs ht hraw
    exact ⟨congrArg (Sigma.mk i) hef, hst⟩
  · rintro ⟨i, e⟩ t ht ⟨j, v⟩ heq
    have hi : (D i).curve e t ∈ (D i).support :=
      Or.inr (Set.mem_iUnion.mpr ⟨e, ⟨t, rfl⟩⟩)
    have hj : (D j).point v ∈ (D j).support :=
      Or.inl ⟨v, rfl⟩
    have hij : i = j := hseparate i j _ _ hi hj heq
    subst j
    have hraw : (D i).curve e t = (D i).point v :=
      finiteStripPlace_injective R hRpos i heq
    exact (D i).interior_avoids e t ht v hraw

theorem finiteDisjointUnion_planar [Finite I]
    (hV : ∀ i, Finite (V i)) (hE : ∀ i, Finite (E i))
    (G : ∀ i, MultiGraph (V i) (E i))
    (h : ∀ i, (G i).Planar) : (finiteDisjointUnion G).Planar := by
  classical
  exact ⟨finiteDisjointDrawing hV hE G (fun i => Classical.choice (h i))⟩

end PlanarHom.MultiGraph
