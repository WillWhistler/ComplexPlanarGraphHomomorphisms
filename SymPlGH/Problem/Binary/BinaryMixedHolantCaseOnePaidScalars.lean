module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOnePhysicalPacketBatch
public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOneLocalNormalForm
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Paid nullary factors in case-one mixed Holant instances

An isolated arity-zero vertex contributes its table value without
appearing in any physical port tour. The same fixed table returns one
for every positive-arity roster member, so multiplying over the
public vertex-label list handles all isolated vertices exactly.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev N_binaryMixedHolantCaseOnePaidScalars := SymPlGH.natBitEncoding
abbrev Labels_binaryMixedHolantCaseOnePaidScalars := SymPlGH.listBitEncoding N_binaryMixedHolantCaseOnePaidScalars
abbrev P_binaryMixedHolantCaseOnePaidScalars (E : ExactFieldPresentation) :=
  binaryMixedHolantValueCodec E

/-- Total nullary factor lookup, using one outside the fixed roster. -/
def binaryMixedCaseOneNullaryAtLabel
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (label : ℕ) : E.K :=
  if h : label < roster.length then
    binaryMixedCaseOneNullaryFactor E roster ⟨label, h⟩
  else 1

/-- The fixed roster's nullary table is finite and independent of
the public graph. -/
noncomputable def binaryMixedCaseOneNullaryTableProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2)) :
    Program ℕ E.K N_binaryMixedHolantCaseOnePaidScalars (P_binaryMixedHolantCaseOnePaidScalars E).bitEncoding :=
  fixedFiniteValueTableProgram N_binaryMixedHolantCaseOnePaidScalars (P_binaryMixedHolantCaseOnePaidScalars E).bitEncoding
    (List.range roster.length)
    (binaryMixedCaseOneNullaryAtLabel E roster) 1

/-- The exact product of nullary factors at all public vertices.
The printer reads labels directly and never discards isolates. -/
noncomputable def binaryMixedCaseOneNullaryProductProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2)) :
    Program BinaryMixedHolantRaw E.K binaryMixedHolantRawBits
      (P_binaryMixedHolantCaseOnePaidScalars E).bitEncoding :=
  (P_binaryMixedHolantCaseOnePaidScalars E).fieldListProduct.comp
    ((mapFramedList
      (binaryMixedCaseOneNullaryTableProgram E roster)).comp
        (projectSecond ghBits Labels_binaryMixedHolantCaseOnePaidScalars))

/-- Running `binaryMixedCaseOneNullaryProductProgram` on `raw` returns `(raw.2.map
    (binaryMixedCaseOneNullaryTableProgram E roster).run).prod`. -/
@[simp] theorem binaryMixedCaseOneNullaryProductProgram_run
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (raw : BinaryMixedHolantRaw) :
    (binaryMixedCaseOneNullaryProductProgram E roster).run raw =
      (raw.2.map
        (binaryMixedCaseOneNullaryTableProgram E roster).run).prod := by
  simp [binaryMixedCaseOneNullaryProductProgram]
  rfl

end SymPlGH.GHStatement
