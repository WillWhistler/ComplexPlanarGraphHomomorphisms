module

public import SymPlGH.Paper.Section15StepsSingleLiftsRangeRulePadded
public import SymPlGH.Paper.Section15StepsLiftsProjectionRuleShore
public import SymPlGH.Paper.Section15StepsAssemblyConcrete

/-!
# Section 15.11, Lemma 15.53 ((10i)): the range rule for a single wire

At a place of the distinguished classes, the lift of a single wire satisfies (15.rangerule): for a realisable
orthogonal projection `J` of `𝒩 ⊗ T` that commutes with the two actions and a nonzero map `g : 𝒩 → 𝒩 ⊗ T` that
commutes with the two actions, with `J g = g` and `R^c_{D,T} (1 ⊗ g) = g ⊗ 1`, `R^c_{D,T} (1 ⊗ J) = (J ⊗ 1) R^c_{D,T}`.
The padding `J⁺` of `J` is a realisable idempotent of `T⁺` below the cut, and the padded rule is the range lemma
applied with the vector `g⁺(u_E)` (`relRule_of_padded_range`).

* `rangeRule_shore`: Lemma 15.53, with the unit of the host transparent for the fine classes (7d).
* `rangeRule_seedHost`: Lemma 15.53 for the passages of Lemma 15.39 with their seeds and host.
* `rangeRule_bothSides`: Lemma 15.53 for the passages `bothSidesFP` of Lemma 15.39 at a place.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **Lemma 15.53 ((10i) The range rule for a single wire)**, at a place of the distinguished classes, for the
passages `FP` of the fine classes through the padded strings for which the unit `u_E` of the host is transparent
(7d): the lift of every single wire satisfies (15.rangerule). -/
theorem rangeRule_shore (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) {d : FineCodeData M.X S.charts.right S.charts.left} {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (hhost : ∀ b : Bool, Transparent (finePassOf (FP []) b) (hostUnit M sort pc))
    (b : Bool) (Pw : LiftedString (FP := FP) [(b, false)]) : rangeRule_statement b Pw := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    obtain ⟨lnum, rnum, hl, hr, -⟩ := hpc
    have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  intro T J g hJr hJh hJJ hJc hg0 hgl hgr hJg hpass
  have hEl : ∀ η, J * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * J := fun η => (hJc η).1
  have hEr : ∀ η, J * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * J := fun η => (hJc η).2
  exact relRule_of_padded_range xfer conj keep hpc hhost Pw hJh hJc hg0 hgl hgr hJg hpass
    (padIdem_realisable xfer roots conj keep positive hpc T J hJr) (padIdem_idem hpc T J hJJ hEl hEr)
    (returning_padIdem hpc T J)

/-- **Lemma 15.53 for the passages of Lemma 15.39 with their seeds and host**: the unit of the host is transparent
(7d), so the lift of every single wire satisfies (15.rangerule). -/
theorem rangeRule_seedHost (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) {d : FineCodeData M.X S.charts.right S.charts.left} {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (hSH : Corner.FinePassesSeedHost M d sort pc FPc)
    (b : Bool) (Pw : LiftedString (FP := fun T => FPc (padded T)) [(b, false)]) : rangeRule_statement b Pw := by
  refine rangeRule_shore xfer roots conj keep positive hpc (fun b' => ?_) b Pw
  cases b'
  · exact hSH.2.2.2.2.1
  · exact hSH.2.2.2.2.2

/-- **Lemma 15.53 at a place**, for the passages `bothSidesFP` of Lemma 15.39: the lift of every single wire
satisfies (15.rangerule). -/
theorem rangeRule_bothSides [Nonempty pair.leftSupport] (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left) {N : ℕ} {sort : Fin (N + 1) → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) (b : Bool)
    (Pw : LiftedString (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))
      [(b, false)]) :
    rangeRule_statement b Pw :=
  rangeRule_seedHost xfer roots conj keep positive hpc _
    (Corner.bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc) b Pw

end SymPlGH.Paper.Section15Steps
