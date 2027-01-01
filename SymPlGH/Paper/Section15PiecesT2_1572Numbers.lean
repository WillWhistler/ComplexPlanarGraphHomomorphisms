module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs

/-!
# Lemma 15.75 (T2c): the transport keeps the numbers, at the family of Lemma 15.67(a)

For a string of pieces from the cut `e` to the cut `ẽ`, with the chain of the cuts reached, and an element `z` of `𝒩`
with `z e = λ e`, the multiplication by `z` on a lift is transported to `λ ẽ`: `tp_{T₁}(L_z ⊗ 1) = λ (L_ẽ ⊗ 1)`.

* `numRightString_smul`, `besideStr_scalar`: the right action of a multiple of the unit is that multiple of the
  identity.
* `strRule_liftLeft_number`: the transport rule for `L_z ⊗ 1` holds at `e` with the scalar entries `λ`.
* `tpString_liftLeft_number`: **the transport keeps the numbers**.

Paper: Lemma 15.75 (T2c); the proof, (iv).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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

theorem afterDoubled_smul' {T : Type} [Fintype T] [DecidableEq T] (c : ℂ) (X : Matrix (Fin k × T) (Fin k × T) ℂ) :
    afterDoubled M xfer roots conj keep positive d lxfer hpc R (c • X) =
      c • afterDoubled M xfer roots conj keep positive d lxfer hpc R X := by
  unfold afterDoubled
  rw [Matrix.kronecker_smul]
  rw [show ∀ A : Matrix _ _ ℂ, (c • A).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
    c • A.submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) from fun _ => rfl, Matrix.mul_smul, Matrix.smul_mul]

theorem numRightString_smul (c : ℂ) (z : Fin k → ℂ) : ∀ N : ℕ,
    numRightString M xfer roots conj keep positive d lxfer hpc R N (c • z) =
      c • numRightString M xfer roots conj keep positive d lxfer hpc R N z
  | 0 => by
    simp only [numRightString]
    rw [show rightMulR (frobRegAlg R) (c • z) = c • rightMulR (frobRegAlg R) z by
      ext i a; simp [rightMulR, Finset.mul_sum, mul_left_comm], Matrix.smul_kronecker]
  | N + 1 => by
    simp only [numRightString]
    rw [numRightString_smul c z N, afterDoubled_smul']
    rfl

/-- The scalar entries `λ` on the diagonal. -/
def scalarEntries {Λ : Type} (u : Λ → ℂ) (X : Type) [DecidableEq X] (c : ℂ) : X → X → (Λ → ℂ) :=
  fun x' x => if x' = x then c • u else 0

/-- **The right action of a multiple of the unit is that multiple of the identity.** -/
theorem besideStr_scalar {X : Type} [Fintype X] [DecidableEq X] (N : ℕ) (c : ℂ) :
    besideStr M xfer roots conj keep positive d lxfer hpc R N (scalarEntries (frobRegAlg R).unit X c) = c • 1 := by
  have hz : numRightString M xfer roots conj keep positive d lxfer hpc R N 0 = 0 := by
    have h := numRightString_smul M xfer roots conj keep positive d lxfer hpc R 0 (frobRegAlg R).unit N
    rwa [zero_smul, zero_smul] at h
  have hn : ∀ x' x : X, numRightString M xfer roots conj keep positive d lxfer hpc R N (scalarEntries (frobRegAlg R).unit X c x' x) =
      if x' = x then c • 1 else 0 := by
    intro x' x
    unfold scalarEntries
    split_ifs
    · rw [numRightString_smul, numRightString_unit]
    · exact hz
  unfold besideStr
  simp only [hn]
  rw [Finset.sum_congr rfl fun x' _ => Fintype.sum_eq_single x' (fun x h => by
    rw [if_neg (fun e => h e.symm), Matrix.zero_kronecker])]
  simp only [if_true]
  ext ⟨a, x'⟩ ⟨b, x⟩
  rw [Matrix.sum_apply, Fintype.sum_eq_single x' (fun y h => by
    simp [Matrix.kroneckerMap_apply, Matrix.single_apply]; intro h1; exact absurd h1 h)]
  by_cases h : x' = x
  · subst h; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
  · simp [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, h, Prod.ext_iff]

/-- **The transport rule for a number**: for `z e = λ e`, the rule for `L_z ⊗ 1` holds at `e` with the scalar entries
`λ`. -/
theorem strRule_liftLeft_number (B : LiftObj M xfer roots conj keep positive d hpc) (xs : List (Cs.X pieceSort))
    {z e : Fin k → ℂ} {c : ℂ} (hz : regAlgProd (frobRegAlg R) z e = c • e) :
    StrRule M xfer roots conj keep positive d lxfer hpc R B B xs (liftLeft M xfer roots conj keep positive d lxfer hpc R B z)
      (scalarEntries (frobRegAlg R).unit B.L c) e := by
  unfold StrRule
  rw [besideStr_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  congr 1
  unfold liftLeft
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hz]
  rw [show leftMulR (frobRegAlg R) (c • e) = c • leftMulR (frobRegAlg R) e by
    ext i a; simp [leftMulR, Finset.mul_sum, mul_left_comm], Matrix.smul_kronecker, Matrix.smul_kronecker,
    Matrix.mul_smul]

/-- **(T2c), the numbers** (Lemma 15.75; the proof, (iv)): along a string with the chain of the cuts reached from `e`
to the central `ẽ`, for `z e = λ e`, the transport of `L_z ⊗ 1` is `λ (L_ẽ ⊗ 1)`. -/
theorem tpString_liftLeft_number (B : LiftObj M xfer roots conj keep positive d hpc) (xs : List (Cs.X pieceSort))
    {z e f : Fin k → ℂ} {c : ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hf : RegAlgCentral (frobRegAlg R) f) (hch : CutChain M xfer roots conj keep positive d lxfer hpc R xs e f)
    (hz : regAlgProd (frobRegAlg R) z e = c • e) :
    tpString M xfer roots conj keep positive d lxfer hpc R B B xs e f
        (liftLeft M xfer roots conj keep positive d lxfer hpc R B z) =
      c • liftLeft M xfer roots conj keep positive d lxfer hpc R B f := by
  have hS := strRule_liftLeft_number M xfer roots conj keep positive d lxfer hpc R B xs hz
  have hex : ∃ n, StrRule M xfer roots conj keep positive d lxfer hpc R B B xs
      (liftLeft M xfer roots conj keep positive d lxfer hpc R B z) n e := ⟨_, hS⟩
  have huniq := strRule_unique M xfer roots conj keep positive d lxfer hpc R xs _ _ _ he hch hex.choose_spec hS
  unfold tpString
  rw [dif_pos hex]
  have e1 : (fun x' x => regAlgProd (frobRegAlg R) (hex.choose x' x) f) = fun x' x =>
      regAlgProd (frobRegAlg R) (scalarEntries (frobRegAlg R).unit B.L c x' x) f := funext fun x' => funext fun x => huniq x' x
  rw [e1]
  have hu : ∀ c' : ℂ, regAlgProd (frobRegAlg R) (c' • (frobRegAlg R).unit) f = c' • f := by
    intro c'
    funext i
    simp only [regAlgProd, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hum := fun b => (frobRegAlg R).unit_mul i b
    calc ∑ b, ∑ a, (frobRegAlg R).mul i (a, b) * (c' * (frobRegAlg R).unit a) * f b
        = ∑ b, c' * f b * ∑ a, (frobRegAlg R).unit a * (frobRegAlg R).mul i (a, b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = c' * f i := by simp [hum]
  have h0 : regAlgProd (frobRegAlg R) 0 f = 0 := by
    have := hu 0
    rwa [zero_smul, zero_smul] at this
  have hR : ∀ c' : ℂ, rightMulR (frobRegAlg R) (c' • f) = c' • leftMulR (frobRegAlg R) f := by
    intro c'
    rw [hf]
    ext i a; simp [rightMulR, Finset.mul_sum, mul_left_comm]
  ext ⟨a, x'⟩ ⟨b, x⟩
  simp only [rightMulMat, liftLeft, scalarEntries, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single x' (fun y h => Finset.sum_eq_zero fun z _ => by simp [h])]
  rw [Fintype.sum_eq_single x (fun y h => by simp [h])]
  simp only [and_self, if_true, mul_one]
  by_cases h : x' = x
  · subst h
    simp only [if_true, hu, hR, Matrix.smul_apply, smul_eq_mul, mul_one]
  · simp only [if_neg h, h0, mul_zero]
    have : rightMulR (frobRegAlg R) 0 = 0 := by ext i a; simp [rightMulR]
    rw [this, Matrix.zero_apply]

end SymPlGH.Paper.Section15Steps
