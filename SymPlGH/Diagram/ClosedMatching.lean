module

public import SymPlGH.Source.CanonicalRotation

/-!
# Closed numeric shapes from ordered ports and a matching

A finite family of ordered vertex ports may be numbered by a `Fin` type.
Given a fixed-point-free involution on those flags, this module constructs
the corresponding closed `ShapeCode`. The port equivalence supplies both
the attachment table and its completeness proof, including nullary vertices
and the empty flag set.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- A boundary-free numeric shape from a complete flag numbering and an
edge matching. -/
def closedMatching {vertexCount flag_count : ℕ}
    (arity : Fin vertexCount → ℕ)
    (slots : (Σ vertex, Fin (arity vertex)) ≃ Fin flag_count)
    (pairing : Fin flag_count → Fin flag_count) : ShapeCode where
  flag_count := flag_count
  vertexCount := vertexCount
  boundaryCount := 0
  attach := fun flag => Sum.inl (slots.symm flag).1
  pairing := pairing
  arity := arity
  portFlag := fun vertex port => slots ⟨vertex, port⟩
  boundaryFlag := Fin.elim0
  circles := 0

/-- The complete port numbering supplies all shape-table axioms; only the
edge matching axioms remain as hypotheses. -/
theorem closedMatching_wellFormed {vertexCount flag_count : ℕ}
    (arity : Fin vertexCount → ℕ)
    (slots : (Σ vertex, Fin (arity vertex)) ≃ Fin flag_count)
    (pairing : Fin flag_count → Fin flag_count)
    (hinvolutive : Function.Involutive pairing)
    (hfixedPointFree : ∀ flag, pairing flag ≠ flag) :
    (closedMatching arity slots pairing).WellFormed := by
  constructor
  · exact hinvolutive
  · exact hfixedPointFree
  · intro vertex port
    simp [closedMatching]
  · intro vertex first second heq
    have hslot := slots.injective heq
    cases hslot
    rfl
  · intro vertex flag hattach
    have hvertex : (slots.symm flag).1 = vertex := by
      exact Sum.inl.inj hattach
    cases hposition : slots.symm flag with
    | mk source port =>
        simp only [hposition] at hvertex
        subst source
        refine ⟨port, ?_⟩
        change slots ⟨vertex, port⟩ = flag
        simpa only [hposition] using slots.apply_symm_apply flag
  · intro boundary
    exact Fin.elim0 boundary
  · intro boundary
    exact Fin.elim0 boundary

/-- Exactly one port occupies each flag, hence a closed matching stores
two flag-indexed tables and one vertex entry per vertex. -/
theorem closedMatching_itemCount {vertexCount flag_count : ℕ}
    (arity : Fin vertexCount → ℕ)
    (slots : (Σ vertex, Fin (arity vertex)) ≃ Fin flag_count)
    (pairing : Fin flag_count → Fin flag_count) :
    (closedMatching arity slots pairing).itemCount =
      2 * flag_count + vertexCount := by
  have hports :
      (∑ vertex : Fin vertexCount, arity vertex) = flag_count := by
    have hcard := Fintype.card_congr slots
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hcard
  change flag_count + vertexCount + 0 +
    (∑ vertex : Fin vertexCount, arity vertex) + 0 =
      2 * flag_count + vertexCount
  rw [hports]
  omega

end SymPlGH.Diagram.ShapeCode
