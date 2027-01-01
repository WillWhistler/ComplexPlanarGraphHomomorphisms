module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctLabelProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceRows
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Source-paid chosen label row for a whole distinct-scope CSP instance

The writer visits constraints in their public order and concatenates
the three chosen-label streams of each fixed-resource physical factor.
It uses no instance-supplied palette labels or gadget certificates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- The polynomial-time program sending `source` to `((publicDistinctInstanceCanonicalInputs L
    source).map R.distinctScopeLabelWordsProgram.run).flatten`. -/
noncomputable def FixedActualCSPRoutingResources.distinctWholeLabelWordsProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) :
    Program (PublicDistinctInstanceInput L) (List (List Bool))
      (publicDistinctInstanceInputBitEncoding L)
      (listBitEncoding bitstringEncoding) :=
  (flattenFramedList bitstringEncoding).comp
    ((mapFramedList R.distinctScopeLabelWordsProgram).comp
      (publicDistinctInstanceCanonicalInputsProgram L))

/-- The whole label program writes the label words of a distinct instance. -/
@[simp] theorem FixedActualCSPRoutingResources.distinctWholeLabelWordsProgram_run
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (source : PublicDistinctInstanceInput L) :
    (R.distinctWholeLabelWordsProgram).run source =
      ((publicDistinctInstanceCanonicalInputs L source).map
        R.distinctScopeLabelWordsProgram.run).flatten := rfl

end SymPlGH.Bridge
