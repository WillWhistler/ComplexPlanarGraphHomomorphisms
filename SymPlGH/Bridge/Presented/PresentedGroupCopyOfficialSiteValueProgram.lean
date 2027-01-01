module

public import SymPlGH.Core.Finite.FiniteGroupCopyAffineSolutionKernel
public import SymPlGH.Problem.HolographicRows
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRootUnity
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRadicalBridge
public import SymPlGH.Statement.FieldQuadraticSiteGramRowProgram
public import SymPlGH.Statement.OfficialSiteValueWordProgram
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding

/-!
# Costed site-value printer on official planar inputs

The printer takes an official planar input and a physically framed edge
assignment word. It reads the public code and the fixed palette tables.
The exactness theorem applies when the assignment word is the numeric
encoding of a typed group assignment.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

abbrev PresentedGroupCopyOfficialSiteValueProgram.LN := listBitEncoding natBitEncoding
open PresentedGroupCopyOfficialSiteValueProgram
noncomputable abbrev PresentedGroupCopyOfficialSiteValueProgram.FV := listBitEncoding P.bitEncoding

/-- Official TM2 site-value printer with a source-paid assignment word. -/
noncomputable def Presentation.officialSiteValuesProgram :
    Program (PlaneInput P × List ℕ) (List P.K)
      (prodBitEncoding (planeInputBitEncoding P) LN) (FV P) := by
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize :=
        ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime :=
        ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  exact P.rawCodeSiteValuesProgram.comp
    (erase.mapFirst LN)

/-- The official site values program computes the site values of the raw code. -/
@[simp] theorem Presentation.officialSiteValuesProgram_run
    (input : PlaneInput P) (assignmentWord : List ℕ) :
    P.officialSiteValuesProgram.run
      (input, assignmentWord) =
      P.rawCodeSiteValuesProgram.run
        (input.val, assignmentWord) := by
  simp [officialSiteValuesProgram]

end SymPlGH.Statement
