module

public import SymPlGH.Bridge.Challenge.ChallengeClosedAttachmentUniform
public import SymPlGH.Bridge.Challenge.ChallengeOfficialRightRowOrbitOrder
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRotation
public import SymPlGH.Statement.DisjointUnionMachine

/-!
# Recover an official row from a numeric dart

The parity of a numeric dart rank determines its shore. The edge
number and the costed first-occurrence side lookup determine its
unique official row under unit incidence. Applied to a canonical
vertex seed, this prints the inverse of the active-row numbering.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Complexity.Structured

abbrev ChallengeOfficialCanonicalRowIndexProgram.N := natBitEncoding
open ChallengeOfficialCanonicalRowIndexProgram
abbrev ChallengeOfficialCanonicalRowIndexProgram.InputEncoding :=
  prodBitEncoding numericCodeBitEncoding N

/-- Total standard TM2 for the shore and row index containing a
numeric dart rank. An absent edge uses the side lookup's default. -/
noncomputable def officialNumericDartRowIndexProgram :
    Program (NumericCode × ℕ) (Bool × ℕ) InputEncoding
      (prodBitEncoding boolBitEncoding N) := by
  let flag : Program _ _ InputEncoding N :=
    ClosedAttachmentUniform.flagProgram
  let shore : Program _ _ InputEncoding boolBitEncoding :=
    parity.comp flag
  let left : Program _ _ InputEncoding N :=
    ClosedAttachmentUniform.leftLookupProgram
  let right : Program _ _ InputEncoding N :=
    ClosedAttachmentUniform.rightLookupProgram
  let row : Program _ _ InputEncoding N :=
    (selectByBool N).comp (shore.fanout (right.fanout left))
  exact shore.fanout row

/-- The dart row index program returns the shore bit of a flag, the parity of the flag, together
    with the row of its edge `flag / 2` looked up on that shore. -/
@[simp] theorem officialNumericDartRowIndexProgram_run
    (code : NumericCode) (flag : ℕ) :
    officialNumericDartRowIndexProgram.run (code, flag) =
      let edge := flag / 2
      let shore := decide (flag % 2 = 1)
      (shore,
        if shore then
          ClosedSideLookupUniform.vertexLookup edge code.2.2
        else
          ClosedSideLookupUniform.vertexLookup edge code.2.1) := by
  rfl

end SymPlGH.Bridge
