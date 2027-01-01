module

public import SymPlGH.Core.PositiveHadamardPowerClosureCompatibility
public import SymPlGH.Core.MonoidCharacterClassTransfer
public import Mathlib.Algebra.Star.BigOperators
public import SymPlGH.Problem.ExactBinaryFrameClosure
public import SymPlGH.Problem.AllOnesFrameAbsorption
public import SymPlGH.Problem.Binary.BinaryGraphFrameClosure
public import SymPlGH.Problem.Actual.ActualBinaryEndpointLoops

@[expose] public section

attribute [local simp] Function.swap

/-!
# Operations in the actual ordinary binary frame

The cofacial closure accepts exact scaled gadget insertions
whose labels already belong to the same frame. Positive
entrywise powers also give reciprocal and conjugate tables
and arbitrary bases for a positive rational distance probe.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open SymPlGH.TwoSorted SymPlGH
open scoped Matrix BigOperators Classical

variable {q : ℕ} (P : Presentation q)

end SymPlGH.GHStatement
