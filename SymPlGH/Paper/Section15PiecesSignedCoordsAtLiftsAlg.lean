module

public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd
public import SymPlGH.Paper.Section15StepsSymmetryCalculusCat
public import SymPlGH.Paper.Section15Lemma1570Printed

/-!
# The algebra of the numberings of the lifts as the algebra of a calculus of words

The proof of Lemma 15.72 (*the calculus of the lifts*), read in the calculus of words of Lemma 15.44(iii): the algebra
`𝒩` of the numberings of the family (`frobRegAlg R`) satisfies the laws of the algebra of the numberings of a calculus
(`liftNAlg`), and the right multiplications carried across a carrier by the passage of `𝒩` are a right action of `𝒩`
(`isRAct_carrierRAct`). A map of left modules carried past a carrier is the sum of the carried right actions of the
basis elements, tensored with its coefficients (`carriedPast_eq_sum_coeff`): the balanced tensor of the calculus of
words is the product over `𝒩` of the lifts.

Paper: Lemma 15.44(iii); the proof of Lemma 15.72 (*the calculus of the lifts*); Lemmas 15.67 and 15.75.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The laws of the algebra of the numberings -/

section Alg

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily σ} {C : F.Coords}
  {k : ℕ} (R : C.FrameResolution k)

theorem lb_eq_leftMulR (x : Fin k) : Lb (frobRegAlg R).mul x = leftMulR (frobRegAlg R) (Pi.single x 1) := by
  ext i j
  simp [Lb, leftMulR, Pi.single_apply]

theorem rb_eq_rightMulR (n : Fin k) : Rb (frobRegAlg R).mul n = rightMulR (frobRegAlg R) (Pi.single n 1) := by
  ext i j
  simp [Rb, rightMulR, Pi.single_apply]

theorem leftMulR_eq_sum_lb (z : Fin k → ℂ) : leftMulR (frobRegAlg R) z = ∑ x, z x • Lb (frobRegAlg R).mul x := by
  ext i j
  simp [leftMulR, Lb, Matrix.sum_apply, mul_comm]

theorem rightMulR_eq_sum_rb (z : Fin k → ℂ) : rightMulR (frobRegAlg R) z = ∑ n, z n • Rb (frobRegAlg R).mul n := by
  ext i j
  simp [rightMulR, Rb, Matrix.sum_apply, mul_comm]

/-- The adjoint of a right multiplication of `𝒩` is the right multiplication by `z^♯`. -/
theorem rightMulR_conjTranspose_rightStar (z : Fin k → ℂ) :
    (rightMulR (frobRegAlg R) z)ᴴ = rightMulR (frobRegAlg R) (rightStar (frobRegAlg R) z) :=
  rightMulR_conjTranspose_star (frobRegAlg R) (frobMatrix_entry (C.compMul R.ι) R.frobenius.frobenius)
    (frobRegAlg_mul_unit R) z

/-- **The laws of the algebra of the numberings** for the algebra `𝒩` of the numberings of the family. -/
def liftNAlg : NAlg (frobRegAlg R).mul (frobRegAlg R).unit where
  assoc x' x n j := frobRegAlg_assoc R x' x n j
  runit y' a := by
    rw [← frobRegAlg_mul_unit R y' a]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  lunit j i := by
    rw [← (frobRegAlg R).unit_mul j i]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  sR n j := rightStar (frobRegAlg R) (Pi.single n 1) j
  sL x j := regAlgStar (frobRegAlg R) (Pi.single x 1) j
  adjR n := by rw [rb_eq_rightMulR, rightMulR_conjTranspose_rightStar, rightMulR_eq_sum_rb]
  adjL x := by rw [lb_eq_leftMulR, frobRegAlg_leftMulR_adj, leftMulR_eq_sum_lb]

theorem rightMulR_unit_eq_one : rightMulR (frobRegAlg R) (frobRegAlg R).unit = 1 := by
  ext i a
  simp only [rightMulR, Matrix.of_apply, Matrix.one_apply]
  rw [← frobRegAlg_mul_unit R i a]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ### The carried right actions -/

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem numberedRightAct_eq_carrierConj' (V : F.Carrier Y) (w : Fin k → ℂ) :
    SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) w =
      (R.carrierPass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * R.carrierPass V := by
  have hP := frobRefPass_productLaw R V
  have hU := frobRefPass_unit R V
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  rw [← SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU w]
  rfl

/-- **The right action of the basis element `δ_n` of `𝒩`** on `𝒩 ⊗ Y`, through the passage of `𝒩` through a
carrier. -/
def carrierRAct (V : F.Carrier Y) (n : Fin k) : Matrix (Fin k × Y) (Fin k × Y) ℂ :=
  SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) (Pi.single n 1)

/-- The right action is linear: `ρ(w) = ∑_n w_n ρ(δ_n)`. -/
theorem numberedRightAct_eq_sum_carrierRAct (V : F.Carrier Y) (w : Fin k → ℂ) :
    SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) w = ∑ n, w n • carrierRAct R V n := by
  simp only [carrierRAct, numberedRightAct_eq_carrierConj']
  rw [rightMulR_eq_sum_rb (R := R) w]
  simp only [SymPlGH.Evaluation.Odd.Record.kronecker_sum', Matrix.kronecker_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, rb_eq_rightMulR]

theorem numberedRightAct_mul_numberedRightAct (V : F.Carrier Y) (w w' : Fin k → ℂ) :
    SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) w *
        SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) w' =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) (regAlgProd (frobRegAlg R) w' w) := by
  simp only [numberedRightAct_eq_carrierConj']
  have hc := (R.carrierPass_unitary V).2
  calc (R.carrierPass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * R.carrierPass V *
        ((R.carrierPass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w') * R.carrierPass V)
      = (R.carrierPass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) *
          (R.carrierPass V * (R.carrierPass V)ᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w') *
            R.carrierPass V := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hc, Matrix.mul_one, Matrix.mul_assoc ((R.carrierPass V)ᴴ), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          ← rightMulR_regAlgProd (frobRegAlg R) (frobRegAlg_assoc R)]

/-- **The carried right multiplications are a right action of `𝒩`** in the sense of the calculus of words. -/
theorem isRAct_carrierRAct (V : F.Carrier Y) : IsRAct (liftNAlg R) (carrierRAct R V) where
  mul j n := by
    rw [carrierRAct, carrierRAct, numberedRightAct_mul_numberedRightAct, numberedRightAct_eq_sum_carrierRAct]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp [regAlgProd, Pi.single_apply, liftNAlg]
  left x n := by
    have hP := frobRefPass_productLaw R V
    have hU := frobRefPass_unit R V
    have hL := passLeft_of_passMul (frobRegAlg R) _ hP
    rw [lb_eq_leftMulR, carrierRAct, ← SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R)
      (frobRegAlg_mul_unit R) _ hL hU]
    exact (leftMul_comm_rightAct (frobRegAlg R) (frobRegAlg_assoc R) _ hL _ _).symm
  unit := by
    change ∑ n, (frobRegAlg R).unit n • carrierRAct R V n = 1
    rw [← numberedRightAct_eq_sum_carrierRAct, numberedRightAct_eq_carrierConj', rightMulR_unit_eq_one,
      Matrix.one_kronecker_one, Matrix.mul_one, (R.carrierPass_unitary V).1]
  adj n := by
    change _ = ∑ j, rightStar (frobRegAlg R) (Pi.single n 1) j • carrierRAct R V j
    rw [← numberedRightAct_eq_sum_carrierRAct, carrierRAct, numberedRightAct_eq_carrierConj',
      numberedRightAct_eq_carrierConj', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      rightMulR_conjTranspose_rightStar, Matrix.mul_assoc]

end Alg

/-! ### Maps of left modules carried past a carrier of the lifts -/

section Carry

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **A map of left modules carried past a carrier** is `∑_n ρ(δ_n) ⊗ coeff_n g`: the carried map of the calculus of
words. -/
theorem carriedPast_eq_sum_coeff {Y T T' : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
    [Fintype T'] [DecidableEq T'] (V : (Fp).Carrier Y) (g : Matrix (Fin k × T') (Fin k × T) ℂ)
    (hg : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T' T' ℂ)) * g) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V g =
      ∑ n, carrierRAct R V n ⊗ₖ nCoeff (frobRegAlg R).unit n g := by
  rw [carriedPast_of_leftLinear M xfer roots conj keep positive d lxfer hpc R V g hg]
  simp only [numberedRightAct_eq_sum_carrierRAct]
  ext ⟨⟨a, y⟩, t'⟩ ⟨⟨b, y'⟩, t⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    nCoeff, Matrix.of_apply, sliceBlock, Matrix.mulVec, dotProduct]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_mul, ite_and]
  rw [Finset.sum_eq_single t', Finset.sum_eq_single t]
  · simp only [ite_true]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- `1_B ⊗_𝒩 h` for a map `h` of left modules is `h` carried by the right action of the lift of `B`. -/
theorem liftWordProd_single_left_eq_nCarry (B : LiftObj M xfer roots conj keep positive d hpc)
    {W W' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (h : Matrix (liftL M xfer roots conj keep positive d hpc k W') (liftL M xfer roots conj keep positive d hpc k W) ℂ)
    (hh : ∀ z, h * wordLeft M xfer roots conj keep positive d lxfer hpc R W z =
      wordLeft M xfer roots conj keep positive d lxfer hpc R W' z * h) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (liftL M xfer roots conj keep positive d hpc k [B]) (liftL M xfer roots conj keep positive d hpc k [B]) ℂ) h =
      nCarry (frobRegAlg R).unit
        (carrierRAct R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) h := by
  rw [liftWordProd_single_left, ← carriedPast_eq_passOver,
    carriedPast_eq_sum_coeff M xfer roots conj keep positive d lxfer hpc R _ h hh]
  rfl

/-- The right action of `𝒩` on the lifts of the empty word is the right multiplication. -/
theorem wordRight_nil_eq (w : Fin k → ℂ) :
    wordRight M xfer roots conj keep positive d lxfer hpc R [] w =
      rightMulR (frobRegAlg R) w ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc []) (wordL M xfer roots conj keep positive d hpc []) ℂ) := by
  unfold wordRight
  rw [numberedRightAct_eq_carrierConj', liftWordCarrier_nil_pass M xfer roots conj keep positive d lxfer hpc R]
  have hc : Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 := rfl
  ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, passNil, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton]
  simp [apply_ite star, Finset.sum_ite_eq, Finset.sum_ite_eq', hc]

/-- **The right action of `𝒩` on the lifts of a one-letter word** is the right action on the lift of the letter. -/
theorem wordRight_single_eq (B : LiftObj M xfer roots conj keep positive d hpc) (w : Fin k → ℂ) :
    wordRight M xfer roots conj keep positive d lxfer hpc R [B] w =
      (liftRight M xfer roots conj keep positive d lxfer hpc R B w ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  rw [wordRight_cons, liftWordProd_single_left, wordRight_nil_eq, ← carriedPast_eq_passOver,
    carriedPast_rightMulR_kron]
  rfl

end Carry

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
