module

public import SymPlGH.Paper.Section15PiecesChartDomain1572

/-!
# The left action of the central projection on the domain of the chart

The first numbered summand already carries the cut by the left action.
That cut is unchanged by regrouping the two wires and by the bundle
identification, which acts on the last two factors only.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

private theorem chartDomain_left_factor
    {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (L : Matrix X X ℂ) (hL : L * L = L) (U : Matrix (Y × Y) Z ℂ)
    (A : Matrix (X × Y) (X × Y) ℂ) (B : Matrix ((X × Y) × Y) ((X × Y) × Y) ℂ) :
    let T := (((L ⊗ₖ (1 : Matrix Y Y ℂ)) * A) ⊗ₖ (1 : Matrix Y Y ℂ)) * B
    let s := (Equiv.prodAssoc X Y Y).symm
    let W := (1 : Matrix X X ℂ) ⊗ₖ U
    (L ⊗ₖ (1 : Matrix Z Z ℂ)) * (Wᴴ * T.submatrix s s * W) = Wᴴ * T.submatrix s s * W := by
  intro T s W
  have hT : (((L ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * T) = T := by
    unfold T
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, hL, Matrix.one_mul]
  have hs : (L ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ)) * T.submatrix s s = T.submatrix s s := by
    have h := congrArg (fun P => P.submatrix s s) hT
    dsimp only [s] at h
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc X Y Y).symm _,
      Matrix.kronecker_assoc', Matrix.one_kronecker_one] at h
    exact h
  have hw : (L ⊗ₖ (1 : Matrix Z Z ℂ)) * Wᴴ = Wᴴ * (L ⊗ₖ (1 : Matrix (Y × Y) (Y × Y) ℂ)) := by
    unfold W
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw, Matrix.mul_assoc Wᴴ, hs]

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

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- Left multiplication by the central projection fixes the chart domain operator. -/
theorem chartDomainProj_left {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (i j : Cs.X centreSortJ) :
    (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L
        (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L ℂ)) *
        chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j =
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j := by
  have he : leftMulR (frobRegAlg R) e * leftMulR (frobRegAlg R) e = leftMulR (frobRegAlg R) e := by
    rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hc.2.1]
  exact chartDomain_left_factor _ he (zeroAlgU M xfer roots conj keep positive d hpc)
    (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i)
    (afterBundle R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)
      (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j))

/-- Every vector in the domain of the chart lies in the left cut. -/
theorem chartDomain_left {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (i j : Cs.X centreSortJ) (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (ha : a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j) :
    (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L
        (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L ℂ)) *ᵥ a = a := by
  obtain ⟨x, rfl⟩ := ha
  have h := congrArg (fun T => T *ᵥ x) (chartDomainProj_left M xfer roots conj keep positive d lxfer hpc R hc i j)
  rw [← Matrix.mulVec_mulVec] at h
  exact h

end SymPlGH.Paper.Section15Steps

