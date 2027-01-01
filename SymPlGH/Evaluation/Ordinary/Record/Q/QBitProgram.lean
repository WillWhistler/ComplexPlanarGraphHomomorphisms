module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhaseProgram
public import SymPlGH.Evaluation.Ordinary.Record.Q.QRecordParts

/-!
# The bit program of a type Q record from its bit system

See Lemma 17.27 (Clifford summands; the cost of a complete entry). A printed bit system is the
width, the rows, the phase packet, and for every occurrence
its right-attachment row and its fixed fourth-root exponent (`QSystem`). The bit program (`qBitOfSystem`) returns the
costed phase sum (`qPhaseProgram`) and the code of every occurrence at the solution returned by the solver
(`qBitSolveProgram`): the exponent plus twice the attachment row at that solution (`qCodeAt`). So a complete entry costs
one elimination, one back-substitution, one evaluator call, one dot product per occurrence and one strand evaluation.
The rows are one linear system (`rowsMap`, `rowsMap_eq_iff`); the solution solves it whenever it has a solution
(`qBitSolve_solves`), and the codes are the codes `qCode` of `value_qCodes` at that solution (`qCodeAt_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand
open scoped BigOperators

abbrev QBitProgram.Bits := listBitEncoding boolBitEncoding
open QBitProgram
abbrev Att := prodBitEncoding Bits (finBitEncoding 4)

/-- A printed bit system: the width and the rows, the phase packet, and the attachment rows and exponents. -/
abbrev QSystem := ((ℕ × List BoolParityRow) × BooleanFullPhaseBranchInput) × List (List Bool × Fin 4)

/-- Bits of a printed bit system. -/
abbrev qSystemFullBits : BitEncoding QSystem :=
  prodBitEncoding (prodBitEncoding qSystemBits booleanFullPhaseBranchInputEncoding) (listBitEncoding Att)

/-- **The code of an occurrence at a solution**: its exponent plus twice its attachment row at the solution. -/
def qCodeAt (x : List Bool) (a : List Bool × Fin 4) : Fin 4 := (if boolDot a.1 x then 2 else 0) + a.2

/-- The client of the codes. -/
def qCodeClient : Program (List Bool × (List Bool × Fin 4)) (Fin 4) (prodBitEncoding Bits Att) (finBitEncoding 4) := by
  let x := projectFirst Bits Att
  let a := projectSecond Bits Att
  let dot := boolDotProgram.comp (((projectFirst _ _).comp a).fanout x)
  exact (ofFiniteDomain (prodBitEncoding boolBitEncoding (finBitEncoding 4)) (finBitEncoding 4)
    fun p : Bool × Fin 4 => (if p.1 then 2 else 0) + p.2).comp (dot.fanout ((projectSecond _ _).comp a))

/-- The code client computes the code at an assignment. -/
theorem qCodeClient_run (x : List Bool) (a : List Bool × Fin 4) : qCodeClient.run (x, a) = qCodeAt x a := by
  simp [qCodeClient, qCodeAt]

variable {q : ℕ} (P : Presentation q) (ι : P.K)

/-- **The bit program of a printed bit system**: the costed phase sum and the codes of the occurrences at the solution
returned by the solver. -/
def qBitOfSystem : Program QSystem (P.K × List (Fin 4)) qSystemFullBits (prodBitEncoding P.bitEncoding qCodesBits) := by
  let sb := prodBitEncoding qSystemBits booleanFullPhaseBranchInputEncoding
  let first := projectFirst sb (listBitEncoding Att)
  let phase := (qPhaseProgram P ι).comp first
  let x₀ := (optionGetD Bits []).comp
    (qBitSolveProgram.comp ((projectFirst qSystemBits booleanFullPhaseBranchInputEncoding).comp first))
  let codes := (retainedWordRow qCodeClient).comp (x₀.fanout (projectSecond sb (listBitEncoding Att)))
  exact phase.fanout codes

set_option backward.isDefEq.respectTransparency false in
/-- The bit program computes the phase and the codes of a bit system. -/
theorem qBitOfSystem_run (s : QSystem) :
    (qBitOfSystem P ι).run s =
      ((qPhaseProgram P ι).run s.1, s.2.map (qCodeAt ((qBitSolveProgram.run s.1.1).getD []))) := by
  simp [qBitOfSystem, qCodeClient_run]

/-- **The rows as one linear system** over `ZMod 2`. -/
def rowsMap (w : ℕ) (rows : List BoolParityRow) : (Fin w → ZMod 2) →ₗ[ZMod 2] (Fin rows.length → ZMod 2) where
  toFun x r := ∑ j, bitVec w rows[r].1 j * x j
  map_add' x y := by
    funext r
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext r
    simp [Finset.mul_sum, mul_left_comm]

/-- **The returned solution solves the rows whenever they have a solution.** -/
theorem qBitSolve_solves (w : ℕ) (rows : List BoolParityRow) (hw : ∀ row ∈ rows, row.1.length = w)
    (hex : ∃ x : Fin w → ZMod 2, ∀ row ∈ rows, RowHolds w row x) :
    ∀ row ∈ rows, RowHolds w row (bitVec w ((qBitSolveProgram.run (w, rows)).getD [])) := by
  cases h : qBitSolveProgram.run (w, rows) with
  | none => exact absurd hex.choose_spec (qBitSolve_none w rows hw h _)
  | some vals => exact qBitSolve_some w rows hw vals h

/-- The attachment row of an occurrence as a linear form. -/
def rowForm (w : ℕ) (c : List Bool) : (Fin w → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ j, bitVec w c j * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

/-- **The code at a solution is the code `qCode` of `value_qCodes`**: twice the attachment form at the solution plus
the exponent. -/
theorem qCodeAt_eq (w : ℕ) (x : List Bool) (hx : x.length = w) (a : List Bool × Fin 4) (ha : a.1.length = w) :
    ((qCodeAt x a).val : ZMod 4) = evenLift (rowForm w a.1 (bitVec w x)) + (a.2.val : ZMod 4) := by
  have h : rowForm w a.1 (bitVec w x) = boolToF2 (boolDot a.1 x) := (boolDot_eq_sum w a.1 x ha hx).symm
  have key : ∀ (b : Bool) (k : Fin 4),
      ((((if b then 2 else 0) + k : Fin 4)).val : ZMod 4) = evenLift (boolToF2 b) + (k.val : ZMod 4) := by decide
  rw [h, qCodeAt]
  exact key _ _

end SymPlGH.Evaluation.Ordinary
