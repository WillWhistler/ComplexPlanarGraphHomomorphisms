module

public import SymPlGH.Core.ChannelAnchoredOperator
public import SymPlGH.Core.Finite.FiniteChannelMorphisms
public import SymPlGH.Core.ChoiGramFiniteness

/-!
# Finite channels from typed binary readouts

Each object belongs to one colour sort. Composition and the adjoint
preserve the object anchors, and both binary readouts of an
endomorphism are at the same sort. Finiteness of these readout rays
then implies finiteness of channels between any two objects.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical

variable {S : Type*} (D : S → Type*) [∀ s, Fintype (D s)]

/-- Typed channel operators with their projective binary readouts.
The closure laws refer to operators at matching projected objects. -/
structure ProjectedChannelFamily where
  arrows : ∀ (s t : S), ChannelProjection (D s) → ChannelProjection (D t) →
    Set (Matrix (D t × D t) (D s × D s) ℂ)
  anchored : ∀ {s t : S} {P Q} {A}, A ∈ arrows s t P Q → ChannelAnchorLaws P Q A
  comp_mem : ∀ {s t u : S} {P Q R} {A B},
    A ∈ arrows s t P Q → B ∈ arrows t u Q R → B * A ∈ arrows s u P R
  adjoint_mem : ∀ {s t : S} {P Q} {A},
    A ∈ arrows s t P Q → Aᴴ ∈ arrows t s Q P
  diagonalRays : ∀ s P,
    (projectiveRay ℂ '' (channelDiagonalReadout '' arrows s s P P)).Finite
  traceRays : ∀ s P,
    (projectiveRay ℂ '' (channelTraceReadout '' arrows s s P P)).Finite

namespace ProjectedChannelFamily

variable {D} [∀ s, DecidableEq (D s)]

/-- The binary diagonal mass and the nonzero anchored entry belong
to a nonzero diagonal of the projected object itself. -/
noncomputable def endomorphisms (F : ProjectedChannelFamily D)
    (s : S) (P : ChannelProjection (D s)) : ChannelEndomorphismFamily (D s) where
  operators := F.arrows s s P P
  mul_mem _ ha _ hb := F.comp_mem hb ha
  adjoint_mem _ ha := F.adjoint_mem ha
  root := P.exists_diagonal_ne_zero.choose
  anchor := P.anchor
  anchor_live :=
    mul_ne_zero (inv_ne_zero P.scale_ne_zero) P.exists_diagonal_ne_zero.choose_spec
  fixed_anchor _ ha := (F.anchored ha).forward
  mass := P.matrix P.exists_diagonal_ne_zero.choose P.exists_diagonal_ne_zero.choose
  mass_nonzero := P.exists_diagonal_ne_zero.choose_spec
  readout_row A ha := (F.anchored ha).diagonalReadout_row A _
  diagonalRays := F.diagonalRays s P
  traceRays := F.traceRays s P

/-- There are finitely many arrows between two anchored channels. -/
theorem arrows_finite (F : ProjectedChannelFamily D)
    (s t : S) (P : ChannelProjection (D s)) (Q : ChannelProjection (D t)) :
    (F.arrows s t P Q).Finite := by
  apply (F.endomorphisms s P).morphisms_finite (F.endomorphisms t Q)
  · intro A ha
    exact F.comp_mem ha (F.adjoint_mem ha)
  · intro A ha
    exact F.comp_mem (F.adjoint_mem ha) ha
  · intro A ha B hb
    exact F.comp_mem hb (F.adjoint_mem ha)

/-- With finitely many object projections at each endpoint, the
normalized adjacent Grams represented by their arrows are finite.
The representation uses the same source and target sorts for
every member. -/
theorem adjacentGrams_finite (F : ProjectedChannelFamily D)
    (s t : S)
    (sources : Set (ChannelProjection (D s))) (targets : Set (ChannelProjection (D t)))
    (sourceFinite : sources.Finite) (targetFinite : targets.Finite)
    (grams : Set (Matrix (D s × D t) (D s × D t) ℂ))
    (normalized : ∀ R ∈ grams, R.trace = 1)
    (presents : ∀ R ∈ grams, ∃ P ∈ sources, ∃ Q ∈ targets,
      ∃ c : ℂ, c ≠ 0 ∧ c • adjacentChoiOperator R ∈ F.arrows s t P Q) :
    grams.Finite := by
  classical
  let operators (p : ChannelProjection (D s) × ChannelProjection (D t)) :=
    F.arrows s t p.1 p.2
  have finite := (sourceFinite.prod targetFinite).biUnion
    (fun p _ => F.arrows_finite s t p.1 p.2)
  apply finite_normalized_adjacentGrams_of_finiteChoi grams
    (⋃ p ∈ sources ×ˢ targets, operators p) finite normalized
  intro R hR
  obtain ⟨P, hP, Q, hQ, c, hc, hT⟩ := presents R hR
  have hp : (P,Q) ∈ sources ×ˢ targets := ⟨hP,hQ⟩
  exact ⟨c, hc, Set.mem_biUnion hp hT⟩

end ProjectedChannelFamily
end SymPlGH
