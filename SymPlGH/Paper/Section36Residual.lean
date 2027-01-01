module

public import SymPlGH.Hardness.Ordinary.ResidualAmplify
public import SymPlGH.Hardness.Ordinary.ResidualNoPumpExact
public import SymPlGH.Hardness.Ordinary.ResidualOCodeTest
public import SymPlGH.Hardness.Ordinary.ResidualOCodeInstance
public import SymPlGH.Paper.Section32CrossingTestPrintedExact
public import SymPlGH.Hardness.Ordinary.Chart.AssembleClosed

/-!
# No rows distinguished and no residual pump (Lemmas 36.3 and 36.4)

Lemmas 36.3 and 36.4 of the paper, at a host whose problem is not `#P`-hard, for an extremal pump
with a separated chart, with the standing unit diagonal of the core. The planar nonnegative
theorem for class binaries (`Chart.actual_nonnegative_class_theorem`) and the crossed test on the
outer code (`o_code_test_statement`) are theorems.

* `noRows`: Lemma 36.3.
* `exact_o_crossed_test`: the exact crossed test on the outer code.
* `noResidualPump`: Lemma 36.4.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Residual

open SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **Lemma 36.3** (no rows distinguished): let `Q ∈ Σ(2)` be real with nonnegative entries,
positive semidefinite, whose nonzero diagonal entries all equal `δ > 0`. Then every entry of `Q`
between two components with the same outer label is `0` or `δ`. -/
theorem noRows (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ)
    {f : List (Fin C.h × Fin C.s) → ℂ} (hf : f ∈ (residualCalculus C ι).mem 2)
    {Q : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ} (hQ : ∀ x y, f [x, y] = (Q x y : ℂ))
    (nn : ∀ a b, 0 ≤ Q a b) (psd : Q.PosSemidef) {δ : ℝ} (hδ : 0 < δ)
    (hdg : ∀ a, Q a a = 0 ∨ Q a a = δ) :
    ∀ a b, a.1 = b.1 → Q a b ≠ 0 → Q a b = δ :=
  NoPump.residual_amplify Chart.actual_nonnegative_class_theorem hdiag nh hX C ι hf hQ nn psd hδ hdg

/-- The exact crossed test on the outer code. -/
theorem exact_o_crossed_test (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) : ExactOCrossedTest C :=
  exactOCrossedTest_printed nh hX C

/-- **Lemma 36.4** (no residual pump): no member of `Σ(2)` is a pump, that is, a real matrix with
nonnegative entries that is positive semidefinite and has two distinct positive eigenvalues. -/
theorem noResidualPump (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ) :
    ResidualNoPump C ι :=
  residualNoPump_of_exact Chart.actual_nonnegative_class_theorem hdiag nh hX C ι
    (exact_o_crossed_test nh hX C)

end SymPlGH.Paper.Residual
