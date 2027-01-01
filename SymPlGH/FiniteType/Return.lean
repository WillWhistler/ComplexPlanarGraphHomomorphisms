module

public import SymPlGH.FiniteType.SortedCriterion
public import SymPlGH.FiniteType.Pump
public import SymPlGH.Statement.GHDefs

/-!
# The actual neutral return: statement

See Corollary 26.8. The statement of the
common obstruction used by ordinary and sorted necessity; the proof is in
`SymPlGH.FiniteType.ReturnProof`.

* `ActualReturn ι Ex`: a real matrix `P` that is a pump (`IsPump`:
  entrywise nonnegative, positive semidefinite, two distinct positive
  eigenvalues) and is realized up to a complex scalar by a table of `Ex`
  (`RealizedBy`: `P = c • t.map ι` with `t ∈ Ex`; `c` is the
  normalization, `ι` the complex embedding of the coefficient field),
  together with the record of its source: either `P = R Rᵗ` for a
  nonnegative realized `R` (`B Bᵗ` of Lemma 26.4) or `P = D ∘ D̄` for a
  realized `D`.
* `EdgeProblem.NeutralReturn S h`: an actual return among the connected
  two-mark tables of `S` at two distinct cofacial marks of the chosen
  shore (the row shore in sorted mode), both of degree exactly the full
  period `S.sheetPeriod h` (neutral ends).
* `EdgeProblem.UnaryTest S`: every actual physical unary on the chosen
  shore has torsion ratios (the first sentence of Theorem 26.1).
* `UnaryTestOfNonhard`: Theorem 26.1 from nonhardness, through Section 18 and
  the two-bridge test of Theorem 26.1; the hypothesis of the
  return theorem.
* `ReturnTheorem`: for every sheet, nonhardness and failure of FRT give
  an actual neutral return.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open scoped Matrix

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]

/-- A return `B Bᵗ`: `P = R Rᵗ` for a nonnegative `R` realized by `Ex`. -/
def GramReturn (ι : K →+* ℂ) (Ex : Set (Matrix C C K)) (P : Matrix C C ℝ) : Prop :=
  ∃ R : Matrix C C ℝ, (∀ x y, 0 ≤ R x y) ∧ RealizedBy ι Ex (R.map (↑)) ∧ P = R * Rᵀ

/-- A return `D ∘ D̄`: `P = |D|^2` entrywise for a `D` realized by `Ex`. -/
def SchurReturn (ι : K →+* ℂ) (Ex : Set (Matrix C C K)) (P : Matrix C C ℝ) : Prop :=
  ∃ D : Matrix C C ℂ, RealizedBy ι Ex D ∧ P = Matrix.of fun x y => Complex.normSq (D x y)

/-- **An actual return** (Theorem 26.7): a pump realized by a table of
`Ex` up to a complex scalar, with the record of which of `B Bᵗ` and
`D ∘ D̄` supplies it. -/
def ActualReturn (ι : K →+* ℂ) (Ex : Set (Matrix C C K)) : Prop :=
  ∃ P : Matrix C C ℝ, IsPump P ∧ RealizedBy ι Ex (P.map (↑)) ∧
    (GramReturn ι Ex P ∨ SchurReturn ι Ex P)

end SymPlGH.FiniteType

namespace SymPlGH.Assembly

open SymPlGH.FiniteType

/-- **An actual neutral return of a sheet** (Theorem 26.7): an actual return
among the connected tables at two distinct cofacial marks of the chosen
shore, both of degree exactly the full period. -/
def EdgeProblem.NeutralReturn : (S : EdgeProblem) → S.IsSheet → Prop
  | .ordinary P, h => ActualReturn P.field.complexEmbedding
      (ordinaryExactTables (Matrix.of P.interaction.table) ((EdgeProblem.ordinary P).sheetPeriod h))
  | .sorted F B, h => ActualReturn F.complexEmbedding
      (sortedExactTables (Matrix.of B) ((EdgeProblem.sorted F B).sheetPeriod h))

/-- **The unary test** (Theorem 26.1, first sentence): every actual physical
unary at one mark of the chosen shore has torsion ratios. -/
def EdgeProblem.UnaryTest : EdgeProblem → Prop
  | .ordinary P => ∀ f ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 1,
      SymPlGH.HasTorsionRatios f
  | .sorted _ B => ∀ f ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 1 => (0 : Fin 2)),
      SymPlGH.HasTorsionRatios f

/-- **The unary test** (Theorem 26.1 via Theorem 26.1): under nonhardness of the public problem of a
sheet, the unary test
holds. -/
def UnaryTestOfNonhard : Prop :=
  ∀ S : EdgeProblem, S.IsSheet → ¬ SymPlGH.GHStatement.IsTuringHard S.member.2 → S.UnaryTest

/-- **The common obstruction** (Theorem 26.7): for every sheet whose public
problem is not Turing hard and which is not FRT, there is an actual
neutral return on the chosen shore. -/
def ReturnTheorem : Prop :=
  ∀ (S : EdgeProblem) (h : S.IsSheet), ¬ SymPlGH.GHStatement.IsTuringHard S.member.2 →
    ¬ S.FRT → S.NeutralReturn h

/-- An **actual neutral pump** of a sorted edge at the period `h`: an
exact-degree table at two row marks whose complex image is a nonzero
multiple of a real `IsPump` matrix (Theorem 26.7; the sorted analogue of
`SymPlGH.Hardness.Ordinary.HasActualPump`). -/
def HasActualSortedPump {l r : ℕ} (F : PlanarCounting.Statement.ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (h : ℕ) : Prop :=
  ∃ t ∈ sortedExactTables (Matrix.of B) h,
    ∃ (N : Matrix (Fin l) (Fin l) ℝ) (c : ℂ), c ≠ 0 ∧ IsPump N ∧
      t.map F.complexEmbedding = c • N.map Complex.ofReal

/-- **(Corollary 26.8), sorted mode**: under nonhardness, failure of physical
FRT gives an actual neutral pump on the row shore at the period of every
lift. -/
def SortedNeutralPump : Prop :=
  ∀ {l r : ℕ} (F : PlanarCounting.Statement.ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y)),
    ¬ SymPlGH.GHStatement.IsTuringHard (EdgeProblem.sorted F B).member.2 →
    ¬ (EdgeProblem.sorted F B).FRT → HasActualSortedPump F B P.period

end SymPlGH.Assembly
