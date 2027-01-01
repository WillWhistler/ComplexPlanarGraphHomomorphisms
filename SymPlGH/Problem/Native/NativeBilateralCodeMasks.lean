module

public import SymPlGH.Problem.Native.NativeNeutralJointPayment
public import SymPlGH.Problem.Native.NativePumpSelection
public import SymPlGH.Problem.Native.NativeSchurPumpGadget
public import SymPlGH.Problem.Paid.PaidBinarySupport
public import SymPlGH.Problem.Marked.MarkedChordInterpolation
public import SymPlGH.Problem.Flat.FlatGramUnitLevel
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics
/-!
# Exact queries for the two neutral pump codes

The top level of the selected return reads equal rows. The
opposite return's nonzero support reads the dual code. Both
indicator labels belong to one paid planar language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFullRowPump

open Matrix PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open PlanarHom.FiniteLanguageAliases PlanarHom.PrescribedDomains
open SymPlGH.TwoSorted.NativeNeutralReturn SymPlGH.Reduction.Exact
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The original exact positive diagonal entry normalizes the
unit-level mask without a coefficient extension. -/
def diagonalUnit (X : NativeFullRowPump P R) (a : Fin q) : P.field.Kˣ :=
  Units.mk0 (X.gadget.table (squareColour X.side a) (squareColour X.side a)) (by
    intro zero
    have read := X.read a a
    rw [zero,map_zero] at read
    exact (X.positiveDiagonal a).ne' (Complex.ofReal_eq_zero.mp read.symm))

end SymPlGH.TwoSorted.NativeFullRowPump
