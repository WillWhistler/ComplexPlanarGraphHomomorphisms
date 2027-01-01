module

public import SymPlGH.Evaluation.Odd.Phase.StepFour
public import SymPlGH.Complexity.Structured.Conditional

/-!
# The program of Step 4 with its zero cases

See Section 15.

The program of Step 4 forms the checking entry `ω(PQ)_{xy} = s_P s_Q conj(ψ_Q^* ψ_P) / (conj((ψ_P)_x) (ψ_Q)_y)`
and multiplies its answer by the zero test of that entry. When the coordinate `(ψ_P)_x` or `(ψ_Q)_y` of the
tables is zero the denominator vanishes, the entry is `0` and the program returns `0`, whatever the other tables
are (`Solve.phaseSolveProgram_run_of_psi_zero`).

`physPhaseProgram_of_testedTables`: the program of Lemma 15.24 from a Boolean test of the tree input and a tables
program, returning `0` where the test answers `true` and the linear solve after the tables otherwise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace Solve

variable {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K)

/-- The checking entry of `PQ` vanishes when one of the two coordinates of the tables does. -/
theorem readZProgram_run_of_psi_zero (rows : List (List P.K) × List (List P.K)) (dens : List P.K × List P.K)
    (checks : List P.K × (List P.K × List P.K)) (ψP ψQ ov : P.K) (h : ψP = 0 ∨ ψQ = 0) :
    (readZProgram P conj).run (rows, (dens, (checks, (ψP, (ψQ, ov))))) = 0 := by
  have hden : conj ψP * ψQ = 0 := by
    rcases h with h | h <;> simp [h]
  simp only [readZProgram, Program.comp_run, Program.fanout_run, Presentation.divisionProgram_run,
    Presentation.multiplicationProgram_run, conjProgram_run]
  change _ / (conj ψP * ψQ) = 0
  rw [hden, div_zero]

open scoped Classical in
/-- **The program of the linear equations returns zero when a coordinate of the tables vanishes** (Lemma 15.24:
the zero case). -/
theorem phaseSolveProgram_run_of_psi_zero (a' : ℕ) (w : Fin (a' + 1) → P.K)
    (rows : List (List P.K) × List (List P.K)) (dens : List P.K × List P.K)
    (checks : List P.K × (List P.K × List P.K)) (ψP ψQ ov : P.K) (h : ψP = 0 ∨ ψQ = 0) :
    (phaseSolveProgram P conj a' w).run (rows, (dens, (checks, (ψP, (ψQ, ov))))) = 0 := by
  have hz := readZProgram_run_of_psi_zero P conj rows dens checks ψP ψQ ov h
  simp only [phaseSolveProgram, Program.comp_run, Program.fanout_run, Presentation.multiplicationProgram_run,
    Presentation.naturalCastProgram_run, Presentation.fieldNonzeroFlagProgram_run, hz]
  simp

end Solve

variable {F : PhaseFrame} {L : ExactFieldPresentation}

/-- **The program of Lemma 15.24 from a test and a tables program** (Lemma 15.24: a vanishing tree is answered by
`0`): `0` where the test of the tree input answers `true`, otherwise the solve of Step 4 after the tables program.
At every valid admissible tree input the coefficient vanishes where the test answers `true`, and the solve of the
tables returns the coefficient where it answers `false`. -/
def physPhaseProgram_of_testedTables (T : TreeAlphabet L F.phys) (spinors : SpinorList L F.sites)
    (conj : L.K →+* L.K) (reading : ℕ → ℕ → L.K) (admissible : PhysTreeInput T spinors.size → Prop)
    (a' : ℕ) (w : Fin (a' + 1) → L.K)
    (test : Program (PhysTreeInput T spinors.size) Bool (physTreeInputBits T spinors.size) boolBitEncoding)
    (tables : Program (PhysTreeInput T spinors.size) (Solve.Tables L.K) (physTreeInputBits T spinors.size)
      (Solve.tablesBits L.toValueCodecPresentation))
    (htrue : ∀ raw, PhysTreeValid T spinors raw → admissible raw → test.run raw = true →
      physTreeCoefficient T conj reading raw = 0)
    (hfalse : ∀ raw, PhysTreeValid T spinors raw → admissible raw → test.run raw = false →
      (Solve.phaseSolveProgram L.toValueCodecPresentation conj a' w).run (tables.run raw) =
        physTreeCoefficient T conj reading raw) :
    PhysPhaseProgram T spinors conj reading admissible where
  program := (selectByBool L.toValueCodecPresentation.bitEncoding).comp
    (test.fanout ((constant (physTreeInputBits T spinors.size) L.toValueCodecPresentation.bitEncoding 0).fanout
      ((Solve.phaseSolveProgram L.toValueCodecPresentation conj a' w).comp tables)))
  correct raw hvalid hadm := by
    change (if test.run raw then 0 else
      (Solve.phaseSolveProgram L.toValueCodecPresentation conj a' w).run (tables.run raw)) = _
    cases ht : test.run raw with
    | true => exact (htrue raw hvalid hadm ht).symm
    | false => exact hfalse raw hvalid hadm ht

/-- **The solve of Step 4 returns zero when a coordinate of the tables vanishes**, over an exact field
presentation. -/
theorem phaseSolveProgram_run_of_psi_zero' (conj : L.K →+* L.K) (a' : ℕ) (w : Fin (a' + 1) → L.K)
    (rows : List (List L.K) × List (List L.K)) (dens : List L.K × List L.K)
    (checks : List L.K × (List L.K × List L.K)) (ψP ψQ ov : L.K) (h : ψP = 0 ∨ ψQ = 0) :
    (Solve.phaseSolveProgram L.toValueCodecPresentation conj a' w).run (rows, (dens, (checks, (ψP, (ψQ, ov))))) =
      0 :=
  Solve.phaseSolveProgram_run_of_psi_zero L.toValueCodecPresentation conj a' w rows dens checks ψP ψQ ov h

end SymPlGH.Evaluation.Odd.Phase
