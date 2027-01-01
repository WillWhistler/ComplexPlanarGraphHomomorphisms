module

public import SymPlGH.Evaluation.Ordinary.Record.Assembly
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Witness

/-!
# The record evaluation from its parts on strands

See Section 17. `StrandRecordParts` collects what the typed parity branch must supply at a
presentation: the record data for Theorem 17.23 and Lemma 17.24, the factor of Lemma 17.28, and for
Lemmas 17.26 and 17.27 the strand data (slot parity, letter table, the table of coupon letters at
configurations of tags), the programs
printing the entry template, the product start and the cap steps, and the facts relating their strand values to the
record. `StrandRecordParts.evaluation` builds the
`TypedRecordEvaluation`, with the complete-entry program `refEntryProgram` and the witness
`capStepWitness`. Entries of templates carry references to tags, so a coupon letter depends on the
configuration of the tags of its readers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.BlockFrame
open Strand

/-- **The parts of the record evaluation** at a presentation `P`. -/
structure StrandRecordParts {q : ℕ} (P : Presentation q) where
  L : ExactFieldPresentation
  ι : P.field.K →ₐ[ℚ] L.K
  tables : TypedRecordTables L
  expr : NonemptyConnectedPublicGraphInput → Expr tables.signature [] []
  scalar : NonemptyConnectedPublicGraphInput → L.K
  value_eq : ∀ G, ι (value P G.val.val) = scalar G * tables.value (expr G)
  d : ℕ
  [neZero_d : NeZero d]
  hr : ∀ a, tables.readers a ≤ d
  family : ClosedRecordFamily (L.toMatrixValuePresentation d)
  finite : (projectiveRay (L.toMatrixValuePresentation d).K '' family.functions (d * d)).Finite
  member : ∀ G, tables.tupleRecord (d := d) (expr G) = 0 ∨
    tables.tupleRecord (d := d) (expr G) ∈ family.scaled.functions (tagCount (expr G))
  factor : Program NonemptyConnectedPublicGraphInput L.K nonemptyConnectedPublicGraphBits
    L.toValueCodecPresentation.bitEncoding
  factor_eq : ∀ G, factor.run G = scalar G
  /-- The strand data: letters, table kinds, slot dimension and parity, letter table, the table of letters at
  configurations. -/
  m : ℕ
  R : ℕ
  [neZero_R : NeZero R]
  sd : ℕ
  [neZero_sd : NeZero sd]
  par : Fin sd → ZMod 2
  T : Fin m → Matrix (Fin sd) (Fin sd) L.K
  tab : Fin R → Config d → Fin m × ZMod 2
  /-- (iv) The entry template of every input. -/
  template : Program NonemptyConnectedPublicGraphInput (List (RefEntry m R))
    nonemptyConnectedPublicGraphBits (listBitEncoding (refEntryBits m R))
  entry_eq : ∀ G (z : Fin (tagCount (expr G)) → Fin d),
    (strandValueProgram L par T).run ((template.run G).map (instantiateRef tab (List.ofFn z, List.ofFn z))) =
      tables.tupleRecord (d := d) (expr G) z
  /-- (iii) The cap rule data. -/
  r : ℕ
  positive : 0 < r
  fallback : Fin d
  operation : Fin d → Fin d → Fin d → Fin d
  startBlocks : Program NonemptyConnectedPublicGraphInput (List Unit × List (List ℕ × List (List (Fin d))))
    nonemptyConnectedPublicGraphBits
    (prodBitEncoding (listBitEncoding unitBitEncoding)
      (listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
        (listBitEncoding (listBitEncoding (finBitEncoding d))))))
  steps : Program NonemptyConnectedPublicGraphInput (List (CapStep m R)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (capStepBits m R))
  /-- (iii) The facts of the cap rule at every input. -/
  witness_facts : ∀ G, (startBlocks.run G).1.length = tagCount (expr G) ∧
    ∃ (support : ℕ → (Fin (tagCount (expr G)) → Fin d) → Prop)
      (cls : ℕ → (Fin (tagCount (expr G)) → Fin d) → Fin r)
      (pass : ℕ → (Fin (tagCount (expr G)) → Fin d) → Prop),
      Partition (startBlocks.run G).2 (tagCount (expr G)) ∧
      support 0 = BlockRel (startBlocks.run G).2 ∧
      (∀ j, support (j + 1) = fun a => support j a ∧ pass j a) ∧
      (∀ j (h : j < (steps.run G).length),
        CapStepFacts L par T tab operation (steps.run G)[j] (support j) (cls j) (pass j)) ∧
      support (steps.run G).length = fun z => tables.tupleRecord (d := d) (expr G) z ≠ 0

namespace StrandRecordParts

variable {q : ℕ} {P : Presentation q} (X : StrandRecordParts P)

attribute [instance] StrandRecordParts.neZero_d StrandRecordParts.neZero_R StrandRecordParts.neZero_sd

/-- **The record evaluation from its parts.** -/
def evaluation : TypedRecordEvaluation P where
  L := X.L
  ι := X.ι
  tables := X.tables
  expr := X.expr
  scalar := X.scalar
  value_eq := X.value_eq
  d := X.d
  hd := Nat.pos_of_ne_zero (NeZero.ne X.d)
  hr := X.hr
  family := X.family
  finite := X.finite
  member := X.member
  witness := capStepWitness X.L X.par X.T X.tab nonemptyConnectedPublicGraphBits X.r X.positive
    X.fallback X.operation X.startBlocks X.steps
  witness_sound := fun G => by
    obtain ⟨hn, support, cls, pass, hpart, first, next, facts, last⟩ := X.witness_facts G
    exact capStepWitness_isSupportWitness X.L X.par X.T X.tab nonemptyConnectedPublicGraphBits
      X.r X.positive X.fallback X.operation X.startBlocks X.steps G hn hpart _ support cls pass first next
      facts last
  entry := refEntryProgram X.tab X.L X.par X.T nonemptyConnectedPublicGraphBits X.template
  entry_eq := fun G z => by
    rw [refEntryProgram_run]
    exact X.entry_eq G z
  factor := X.factor
  factor_eq := X.factor_eq

/-- **The typed parity evaluation from the parts on strands at every normal-form presentation.** -/
theorem nonempty_evaluation (X : StrandRecordParts P) : Nonempty (TypedRecordEvaluation P) :=
  ⟨X.evaluation⟩

end StrandRecordParts

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
