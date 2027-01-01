module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# Agreement of the two actions on a word of chart bundles

A central projection acts equally from both sides on the empty word.
If this equality holds on one chart bundle, it persists after adding
that bundle in front of any word on which it holds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem chart_nil_kron {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) :
    H ⊗ₖ (1 : Matrix Unit Unit ℂ) = passNilᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ H) * passNil := by
  ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  simp [passNil, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

private theorem chart_word_kron_assoc {K Y T : Type} [DecidableEq Y] [DecidableEq T]
    (H : Matrix K K ℂ) :
    H ⊗ₖ (1 : Matrix (Y × T) (Y × T) ℂ) =
      ((H ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  ext ⟨a,y,t⟩ ⟨b,z,u⟩
  by_cases hy : y = z <;> by_cases ht : t = u <;>
    simp [Matrix.kroneckerMap_apply, hy, ht]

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => zeroWord M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WR" => wordRight M xfer roots conj keep positive d lxfer hpc R

/-- Agreement on one chart bundle gives agreement on all its tensor powers. -/
theorem chart_string_he {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (n : ℕ) :
    leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Wd) n) ((Wd) n) ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R n) e := by
  have hLR : leftMulR (frobRegAlg R) e = rightMulR (frobRegAlg R) e := hc.1
  induction n with
  | zero =>
    change leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix Unit Unit ℂ) = WR [] e
    rw [wordRight, numberedRightAct_eq_conj, liftWordCarrier_nil_pass, hLR]
    exact chart_nil_kron _
  | succ n ih =>
    let E := (1 : Matrix ((Wd) n) ((Wd) n) ℂ)
    have hcarry : passOver (R.carrierPass (U₀)) (leftMulR (frobRegAlg R) e ⊗ₖ E) =
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ)) ⊗ₖ E := by
      rw [← carriedPast_eq_passOver M xfer roots conj keep positive d lxfer hpc R (U₀), hLR,
        carriedPast_rightMulR_kron, ← he, ← hLR]
    change leftMulR (frobRegAlg R) e ⊗ₖ E = WR (ZW n) e at ih
    change leftMulR (frobRegAlg R) e ⊗ₖ
        (1 : Matrix ((Z₀).L × (Wd) n) ((Z₀).L × (Wd) n) ℂ) = WR (Z₀ :: ZW n) e
    rw [wordRight_cons, ← ih, liftWordProd_single_left, hcarry]
    exact chart_word_kron_assoc _

end SymPlGH.Paper.Section15Steps
