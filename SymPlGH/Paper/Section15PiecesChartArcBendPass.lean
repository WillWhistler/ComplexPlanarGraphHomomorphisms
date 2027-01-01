module

public import SymPlGH.Paper.Section15PiecesChartArcBend
public import SymPlGH.Paper.Section15PiecesT3_1572ProjVectorAct

/-!
# Lemma 15.76. Passage through the bent action
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

open StrandPass

/-- Bending the action by a passed cup gives a passed map. -/
theorem chart_arc_bend_passed {W Y T Z : Type} [Fintype W] [Fintype Y] [Fintype T] [Fintype Z]
    [DecidableEq W] [DecidableEq Y] [DecidableEq T] [DecidableEq Z]
    {σW : Matrix (Z × W) (W × Z) ℂ} {σY : Matrix (Z × Y) (Y × Z) ℂ}
    {σT : Matrix (Z × T) (T × Z) ℂ} {σ₀ : Matrix (Z × Unit) (Unit × Z) ℂ}
    {B : Matrix Y (W × Y) ℂ} {c : Matrix (Y × T) Unit ℂ}
    (h₀ : ∀ z z', σ₀ (z, ()) ((), z') = if z = z' then (1 : ℂ) else 0)
    (hB : Passed (prodPass σW σY) σY B) (hc : Passed σ₀ (prodPass σY σT) c) :
    Passed σW (prodPass σY σT) (chartArcBend B c) := by
  have hn : reindexPass (Equiv.prodPUnit W).symm (prodPass σW σ₀) = σW := by
    ext ⟨z, w⟩ ⟨w', z'⟩
    simp only [reindexPass_apply, Equiv.prodPUnit_symm_apply, prodPass_apply, h₀,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h := (Passed.one_kron_passed σW hc).reindex (Equiv.prodPUnit W).symm (Equiv.prodAssoc W Y T)
  rw [hn, ← prodPass_assoc] at h
  exact h.mul_passed (hB.kron_one_passed σT)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- The crossing of the empty word with a bundle is the interchange. -/
theorem chart_arc_z_nil (Z : LiftObj M xfer roots conj keep positive d hpc) (z z' : Z.L) :
    wordZCross M xfer roots conj keep positive d hpc [] Z (z, ()) ((), z') = if z = z' then (1 : ℂ) else 0 := by
  simp [wordZCross, reindexZ, singleWordEquiv, wordCross]

end SymPlGH.Paper.Section15Steps

