module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.StartBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayersStep
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The blocks of the first support as a program

See Section 17. From the group codes, `startBlocksSProgram` prints one coordinate
marker per reader and the blocks of the guarded groups (`groupBlocksFrom`): for the group with index
`i`, its readers start after the readers of the groups before it, and its admissible tuples are a
fixed table of its role (`startBlocksSProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement SymPlGH.Algorithm.BlockFrame
open Strand

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R D : ℕ} [NeZero R] [NeZero D] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

abbrev GB (M : ℕ) := groupCodeBits M
private abbrev TB (D : ℕ) := listBitEncoding (listBitEncoding (finBitEncoding D))
private abbrev BB (D : ℕ) := prodBitEncoding (listBitEncoding natBitEncoding) (TB D)

/-- The kind and the role of a group code. -/
def kindRoleProg : Program (GroupCode M) (Bool × Fin M) (GB M) (prodBitEncoding boolBitEncoding (finBitEncoding M)) :=
  (projectFirst _ _).fanout ((projectSecond natBitEncoding (finBitEncoding M)).comp
    (projectSecond boolBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding M))))

/-- The number of readers of a group code. -/
def groupReadsProg : Program (GroupCode M) ℕ (GB M) natBitEncoding :=
  (ofFiniteDomain (prodBitEncoding boolBitEncoding (finBitEncoding M)) natBitEncoding
    fun p : Bool × Fin M => if p.1 then (portLetters ρ (roleCode.symm p.2)).length else 0).comp (kindRoleProg (M := M))

/-- The group reads program computes the reads of a group. -/
theorem groupReadsProg_run (g : Group N W) :
    (groupReadsProg ρ roleCode).run (encodeGroup roleCode g) = groupReads ρ g := by
  cases g <;> simp [groupReadsProg, kindRoleProg, encodeGroup, groupReads]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
