module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchBitCap
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchMarkers
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize

/-!
# Source-built unary size cap for physical type discovery

The current context and supplied Mal'tsev frame stay in every search
state. Their exact encoded sizes can be measured from the public
source. The bounded stack, faithful cache, and last row fit a fixed
polynomial in the source marker count. Combining these physical
measurements constructs the cap used by the costed fold.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeSearchCapProgram (d : ℕ) := finBitEncoding d
abbrev Rows_caiChenPhysicalTypeSearchCapProgram (d : ℕ) :=
  listBitEncoding (listBitEncoding (F_caiChenPhysicalTypeSearchCapProgram d))
abbrev CaiChenPhysicalTypeSearchCapProgram.Source (d : ℕ) :=
  physicalTypeSearchSourceEncoding d
open CaiChenPhysicalTypeSearchCapProgram
abbrev Input_caiChenPhysicalTypeSearchCapProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (Source d)
abbrev U_caiChenPhysicalTypeSearchCapProgram := unaryNatBitEncoding

/-- The stack-and-cache part of the exact state bit cap is a fixed
natural polynomial in the physical variable count. -/
noncomputable def physicalTypeSearchEnvelopePolynomial
    (d : ℕ) : Polynomial ℕ := by
  let X : Polynomial ℕ := Polynomial.X
  let C : ℕ → Polynomial ℕ := Polynomial.C
  let B : ℕ := finBitEncodingUniformBound d + 1
  exact C (6 + physicalTypeSearchRowBitBudget d) +
    C 4 *
      (C 2 * (X + C 1) *
        (C 5 + C 4 * (X * C B + C 1) +
          C 4 * C (d * B + 1) +
          C 2 * C (d *
            (2 * (d * B + 1) + 1) + 1) +
          C 1) + C 2) +
    C 2 *
      (C 2 * (X + C 1) *
        C (2 * (d *
          (2 * (d * B + 1) + 1) + 1) + 1) +
        C 2)

/-- Evaluating the envelope gives precisely the structural part of
the checked state cap. -/
theorem physicalTypeSearchEnvelopePolynomial_eval
    (d n : ℕ) :
    (physicalTypeSearchEnvelopePolynomial
      d).eval n =
      6 + 4 * physicalTypeSearchStackBitBudget
        d n +
      2 * physicalTypeSearchCacheBitBudget
        d n +
      physicalTypeSearchRowBitBudget d := by
  simp [physicalTypeSearchEnvelopePolynomial,
    physicalTypeSearchStackBitBudget,
    physicalTypeSearchCacheBitBudget]
  ring

/-- Read the literal context and source encoding sizes, read the
variable count from the physical unit-marker list, and print the
exact uniform cap in unary. Every arithmetic operation has a
standard TM2 program. -/
noncomputable def physicalTypeSearchCapProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :
    Program
      (Context ×
        (List Unit × List (List (Fin d))))
      ℕ
      (Input_caiChenPhysicalTypeSearchCapProgram contextEncoding d) U_caiChenPhysicalTypeSearchCapProgram := by
  let In := Input_caiChenPhysicalTypeSearchCapProgram contextEncoding d
  let S := Source d
  let M := listBitEncoding unitBitEncoding
  let context : Program _ Context In
      contextEncoding :=
    projectFirst contextEncoding S
  let source : Program _
      (List Unit × List (List (Fin d)))
      In S :=
    projectSecond contextEncoding S
  let markers : Program _ (List Unit)
      In M :=
    (projectFirst M (Rows_caiChenPhysicalTypeSearchCapProgram d)).comp source
  let arityUnary : Program _ ℕ In U_caiChenPhysicalTypeSearchCapProgram :=
    (framedListLengthUnary unitBitEncoding).comp
      markers
  let contextSize : Program _ ℕ In U_caiChenPhysicalTypeSearchCapProgram :=
    (physicalEncodingSizeUnary
      contextEncoding).comp context
  let sourceSize : Program _ ℕ In U_caiChenPhysicalTypeSearchCapProgram :=
    (physicalEncodingSizeUnary S).comp
      source
  let fourContext : Program _ ℕ In U_caiChenPhysicalTypeSearchCapProgram :=
    mulUnary.comp
      ((constant In U_caiChenPhysicalTypeSearchCapProgram 4).fanout
        contextSize)
  let twoSource : Program _ ℕ In U_caiChenPhysicalTypeSearchCapProgram :=
    mulUnary.comp
      ((constant In U_caiChenPhysicalTypeSearchCapProgram 2).fanout
        sourceSize)
  let copied : Program _ ℕ In U_caiChenPhysicalTypeSearchCapProgram :=
    addUnary.comp
      (fourContext.fanout twoSource)
  let envelope : Program _ ℕ In U_caiChenPhysicalTypeSearchCapProgram :=
    (fixedNaturalPolynomialEval
      (physicalTypeSearchEnvelopePolynomial
        d)).comp arityUnary
  exact addUnary.comp
    (copied.fanout envelope)

/-- The search cap program computes the search cap. -/
@[simp] theorem physicalTypeSearchCapProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    (physicalTypeSearchCapProgram
      contextEncoding d).run
        (context, (markers, rows)) =
      physicalTypeSearchBitCap
        contextEncoding d markers.length
          context (markers, rows) := by
  simp [physicalTypeSearchCapProgram,
    physicalTypeSearchBitCap,
    physicalTypeSearchEnvelopePolynomial_eval]
  omega

/-- The source-built cap dominates every state satisfying the
checked bounded-stack, faithful-cache, and duplicate-free-row
conditions. -/
theorem physicalTypeSearchFullState_size_le_sourceCap
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d n : ℕ)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (context : Context)
    (markers : List Unit)
    (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack
      d n stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    (physicalTypeSearchFullStateEncoding
      contextEncoding d).size
        ((context, (markers, rows)),
          ((stack, cache), lastRow)) ≤
      (physicalTypeSearchCapProgram
        contextEncoding d).run
          (context, (markers, rows)) := by
  rw [physicalTypeSearchCapProgram_run,
    hlen]
  exact physicalTypeSearchFullState_size_le_cap
    contextEncoding d n support label
      hpartition context (markers, rows)
        stack hstack cache hcache
          lastRow hlast

end SymPlGH.Problem.CaiChen
