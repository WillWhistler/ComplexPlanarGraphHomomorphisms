module

public import SymPlGH.Evaluation.Odd.Phase.PhaseSolveCorrect
public import SymPlGH.Evaluation.Odd.Phase.PhysicalTrees
public import SymPlGH.Problem.Planar.PlanarHomAnswerWriter

/-!
# The program of Lemma 15.24 from the tables of its linear equations

See Section 15.

The program of Lemma 15.24 at a tree input is the linear solve (`Solve.phaseSolveProgram`) after a
program printing the tables of the linear equations at that input: the rows of the spanning list and of the block
components and the compressed densities, the checking entries (Lemma 15.24), the spinor coordinates
and their overlap (Theorem 15.22). `StepFourTables` states that a table is
correct for a target value: it is the table of explicit vectors (`Solve.tablesOf`) for which the
hypotheses of `Solve.phaseSolveProgram_exact` hold and whose answer `∑_α conj(c_α) w_α` is the
target. `physPhaseProgram_of_tables`: a tables program correct at every valid admissible input,
with the coefficient `ζ(v^* u)` as target, gives `PhysPhaseProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open Solve
open scoped BigOperators

/-- **The tables of the linear equations are correct for a target value** (Lemma 15.24): the table is
the table of explicit vectors (rows `A_j`, block components `M_α`, compressed densities `P_0, Q_0`,
checking entries, spinor coordinates `ψ_P x, ψ_Q y` and overlap) for which relations on the rows
transfer to the checking entries, the two density systems have solutions with the checking
entries of `ω(P) = μ_P ψ_P ψ_P^*`, `ω(Q) = μ_Q ψ_Q ψ_Q^*`, the system for `P Q` has the solution `c` and
only it when the overlap and the two norms `μ_P`, `μ_Q` are nonzero, `c = 0` when the overlap or a norm
vanishes (Lemma 15.24: each tree is contracted against its mirror to detect a zero norm, and zero is
returned in that case), and `∑_α conj(c_α) w_α` is the target. -/
def StepFourTables {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K) (a' : ℕ) (w : Fin (a' + 1) → P.K)
    (tables : Tables P.K) (target : P.K) : Prop :=
  ∃ (J E : ℕ) (A : Fin J → Fin E → P.K) (M : Fin (a' + 1) → Fin E → P.K) (P0 Q0 : Fin E → P.K)
    (Bxx Byy Bxy : Fin J → P.K) (ψP ψQ ov : P.K) (c : Fin (a' + 1) → P.K) (μP μQ : P.K),
    tables = tablesOf P A M P0 Q0 Bxx Byy Bxy ψP ψQ ov ∧ ψP ≠ 0 ∧ ψQ ≠ 0 ∧
    (∀ q : Fin J → P.K, (∀ e, ∑ j, A j e * q j = 0) → ∑ j, Bxx j * q j = 0 ∧ ∑ j, Byy j * q j = 0) ∧
    (∃ p : Fin J → P.K, (∀ e, ∑ j, A j e * p j = P0 e) ∧ ∑ j, Bxx j * p j = μP * (ψP * conj ψP)) ∧
    (∃ q : Fin J → P.K, (∀ e, ∑ j, A j e * q j = Q0 e) ∧ ∑ j, Byy j * q j = μQ * (ψQ * conj ψQ)) ∧
    (μP ≠ 0 → μQ ≠ 0 → ov ≠ 0 → ∃ z : Fin J → P.K, (∀ e, ∑ j, A j e * z j = ∑ β, c β * M β e) ∧
      ∑ j, Bxy j * z j = μP * μQ * ψP * conj ov * conj ψQ) ∧
    (μP ≠ 0 → μQ ≠ 0 → ov ≠ 0 → ∀ (z : Fin J → P.K) (t : Fin (a' + 1) → P.K),
      (∀ e, ∑ j, A j e * z j = ∑ β, t β * M β e) →
        ∑ j, Bxy j * z j = μP * μQ * ψP * conj ov * conj ψQ → t = c) ∧
    (ov = 0 → c = 0) ∧ (μP = 0 ∨ μQ = 0 → c = 0) ∧
    ∑ α, conj (c α) * w α = target

/-- **The solve of Step 4 returns the target of correct tables.** -/
theorem phaseSolveProgram_of_stepFour {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K) (a' : ℕ)
    (w : Fin (a' + 1) → P.K) {tables : Tables P.K} {target : P.K}
    (h : StepFourTables P conj a' w tables target) :
    (phaseSolveProgram P conj a' w).run tables = target := by
  obtain ⟨J, E, A, M, P0, Q0, Bxx, Byy, Bxy, ψP, ψQ, ov, c, μP, μQ, rfl, hψP, hψQ, htr, hP, hQ, hZ, hU, h0,
    hμ0, hc⟩ := h
  rw [phaseSolveProgram_exact P conj A M P0 Q0 Bxx Byy Bxy ψP ψQ ov w c μP μQ hψP hψQ htr hP hQ hZ hU h0 hμ0,
    hc]

variable {F : PhaseFrame} {L : ExactFieldPresentation}

end SymPlGH.Evaluation.Odd.Phase
