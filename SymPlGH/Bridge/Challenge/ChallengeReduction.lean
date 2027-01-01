module

public import SymPlGH.Statement.ResponseSize
public import SymPlGH.Reduction.Basic
public import SymPlGH.Complexity.TM2.Composition

/-!
# Planar oracle reductions as finite-query reductions

The challenge's truth-table reduction and the integrated `FiniteQuery`
currency have the same ordered-query correctness equation. This file
separates that semantic equation from the two machine witnesses and the
query-transcript bound. The response-transcript bound is derived from the
fixed-field output-size theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- The fixed-palette exact target function on valid planar inputs. -/
def planarHolantTarget {d : ℕ} (P : Presentation d) :
    PlaneInput P → P.K :=
  fun query => holant P.palette query.val

/-- A finite-query reduction to planar Holant with explicit TM2 machines
and one polynomial bound for its query transcript. -/
structure PlanarFiniteQuery {d : ℕ} (P : Presentation d)
    (source : List Bool → ℕ) extends
    FiniteQuery source (planarHolantTarget P) where
  queriesPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime encodeBits
      (encodeList (encodePlaneInput P)) queries)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeRecoveryInput P)
      encodeNat (fun xy => recover xy.1 xy.2))
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList (encodePlaneInput P) (queries input)).length ≤
      bound.eval (encodeBits input).length

/-- Forget machine and length witnesses, retaining the semantic
finite-query reduction. -/
def TruthTableReduction.toFiniteQuery {d : ℕ} {P : Presentation d}
    {source : List Bool → ℕ} (reduction : TruthTableReduction P source) :
    FiniteQuery source (planarHolantTarget P) where
  queries := reduction.queries
  recover := fun input answers => reduction.recover (input, answers)
  correct := reduction.correct

end SymPlGH.Bridge
