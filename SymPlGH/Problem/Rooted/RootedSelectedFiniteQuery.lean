module

public import SymPlGH.Problem.Rooted.RootedSelectedPolynomial
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Costed colour-restricted planar GH queries

A connected nonempty plane host uses its ordinary public graph word.
For any fixed colour subset, one presentation-fixed rooted polynomial
supplies a nonadaptive batch of official planar GH queries and exact
polynomial-time recovery.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

/-- A nonempty plane graph input is connected. -/
def ConnectedNonempty (input : NonemptyPlaneGraphInput) : Prop :=
  (input.val.val.toGraph
    (Classical.choose input.val.property)).Preconnected

/-- The connected nonempty plane graph inputs. -/
abbrev ConnectedNonemptyPlaneGraphInput :=
  {input : NonemptyPlaneGraphInput // ConnectedNonempty input}

/-- The bit encoding of `ConnectedNonemptyPlaneGraphInput`. -/
def connectedNonemptyPublicBits :
    SymPlGH.BitEncoding ConnectedNonemptyPlaneGraphInput :=
  SymPlGH.BitEncoding.restrict
    nonemptyPublicBits.toFinEncoding ConnectedNonempty

/-- The sum over the selected colours of the rooted value at vertex zero. -/
def selectedRootedValueAtZero {q : ℕ}
    (P : Presentation q) (selected : Finset (Fin q))
    (input : ConnectedNonemptyPlaneGraphInput) : P.field.K :=
  ∑ colour ∈ selected,
    rootedValueAt P input.val.val
      ⟨0, input.val.property⟩ colour

/-- One fixed colour subset can be pinned by a nonadaptive reduction
to the same symmetric planar GH problem. -/
def selectedRootedFiniteQuery {q : ℕ}
    (P : Presentation q) (selected : Finset (Fin q)) :
    StructuredFiniteQuery
      connectedNonemptyPublicBits
      publicInputBits.toFinEncoding
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (selectedRootedValueAtZero P selected) (value P) := by
  let poly := selectedOrbitPolynomial P selected
  let answerProgram := rootedPolynomialRecoverProgram P poly
  let queryProgram :=
    (rootedPolynomialQueriesAtZeroProgram P poly).restrictInput
      (predicate := ConnectedNonempty)
  let answerListEncoding := SymPlGH.listBitEncoding
    (SymPlGH.Bridge.valueBitEncoding
      P.field.toValueCodecPresentation)
  exact {
    toFiniteQuery := {
      queries := fun input =>
        rootedPolynomialQueriesAtZero P poly input.val
      recover := fun _ answers => answerProgram.run answers
      correct := by
        intro input
        change (rootedPolynomialRecoverProgram P
            (selectedOrbitPolynomial P selected)).run
              ((rootedPolynomialQueriesAtZero P
                (selectedOrbitPolynomial P selected)
                input.val).map (value P)) =
          ∑ colour ∈ selected,
            rootedValueAt P input.val.val
              ⟨0, input.val.property⟩ colour
        simpa only [rootedPolynomialQueriesAtZeroProgram_run] using
          selectedOrbitPolynomial_atZero_costed_recovery
            P selected input.val input.property
    }
    queryProgram := queryProgram
    recoveryProgram := answerProgram.comp
      (projectSecond connectedNonemptyPublicBits
        answerListEncoding)
    queryProgram_run := by
      intro input
      exact rootedPolynomialQueriesAtZeroProgram_run P poly input.val
    recoveryProgram_run := by
      intro input
      rfl
  }

end
end SymPlGH.GHStatement
