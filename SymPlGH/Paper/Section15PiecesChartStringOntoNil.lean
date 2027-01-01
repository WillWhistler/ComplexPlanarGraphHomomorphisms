module

public import SymPlGH.Paper.Section15PiecesT2_1572String
public import SymPlGH.Paper.Section15PiecesStringRight1572
public import SymPlGH.Paper.Section15PiecesPartialTraces1572

/-!
# Lemma 15.75 · Range of the chart on the empty string

On the empty string, the right action is the right regular representation
with a singleton tensor factor. Evaluating the operator at the unit supplies
the chart vector. The left support hypothesis removes the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem chart_nil_regular {I : Type} [Fintype I] [DecidableEq I] (A : RegAlgebra I ℂ)
    (X : Matrix (I × Unit) (I × Unit) ℂ)
    (hr : ∀ z, X * (rightMulR A z ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      (rightMulR A z ⊗ₖ (1 : Matrix Unit Unit ℂ)) * X) :
    ∃ a, leftMulR A a ⊗ₖ (1 : Matrix Unit Unit ℂ) = X := by
  let Y : Matrix I I ℂ := Matrix.of fun i j => X (i, ()) (j, ())
  have hy : ∀ z, Y * rightMulR A z = rightMulR A z * Y := by
    intro z
    ext i j
    simpa [Y, Matrix.mul_apply, Fintype.sum_prod_type] using
      congrFun (congrFun (hr z) (i, ())) (j, ())
  refine ⟨Y *ᵥ A.unit, ?_⟩
  rw [← eq_leftMulR_of_comm_rightMulR hy]
  ext ⟨i, _⟩ ⟨j, _⟩
  simp [Y]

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  {k : ℕ} (R : Cs.FrameResolution k)

local notation "Tn" => fun n => strType q (doubledWord n)

/-- A left-supported map commuting with the right action on the empty string belongs to the chart. -/
theorem chart_string_onto_nil (e : Fin k → ℂ)
    (X : Matrix (Fin k × (Tn) 0) (Fin k × (Tn) 0) ℂ)
    (h1 : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) *
      pieceString M xfer roots conj keep positive d lxfer hpc R [] * X = X)
    (hr : ∀ z, X * numRightString M xfer roots conj keep positive d lxfer hpc R 0 z =
      numRightString M xfer roots conj keep positive d lxfer hpc R 0 z * X) :
    ∃ v, pieceStringChart M xfer roots conj keep positive d lxfer hpc R e [] v = X := by
  obtain ⟨a, ha⟩ := chart_nil_regular (frobRegAlg R) X hr
  refine ⟨fun p => a p.1, ?_⟩
  have ha' : leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ) = X := ha
  change (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) * 1 *
    (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) * 1 = X
  rw [ha', Matrix.mul_one]
  exact h1

end SymPlGH.Paper.Section15Steps
