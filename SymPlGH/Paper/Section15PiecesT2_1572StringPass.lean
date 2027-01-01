module

public import SymPlGH.Paper.Section15PiecesT2_1572PieceLift
public import SymPlGH.Paper.Section15PiecesT2_1572Calc

/-!
# Lemma 15.75 (T2a): the passage of a lift through a string of pieces, letter by letter

For a lift `X^♮ = 𝒩 ⊗ X̲` and a string `T = Y T′` of pieces, the passage `R_{X,T} : X^♮ ⊗_𝒩 T → T ⊗_𝒩 X^♮` is made
letter by letter (the proof of Lemma 15.75, *properties*; (L1)): `R_{X,T} = (1_Y ⊗_𝒩 R_{X,T′}) (R_{X,Y} ⊗ 1_{T′})`.

* `stringLiftPass B xs`: **the passage of the lift of `B` through the string of the labels `xs`**, on
  `𝒩 ⊗ X̲ ⊗ (Vᵛ V)^N → 𝒩 ⊗ (Vᵛ V)^N ⊗ X̲`.
* `carriedPast_rightMulMat`: **a map of left modules of `𝒩 ⊗ X̲` carried past a carrier** is `∑ ρ(n_{x'x}) ⊗ E_{x'x}`:
  the operator `1_Y ⊗_𝒩 n` of the proof (the transport through one piece, read beside the next letters).
* `besideR_eq_cut_mul_carriedPast`: `1 ⊗ n` on the cut piece is the cut of `1_Y ⊗_𝒩 n`.

Paper: Lemma 15.75 (T2a); the proof, *properties*; Lemma 15.73 (T0a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- The source `(𝒩 ⊗ X̲) ⊗ (Vᵛ V)^{N+1}` split as `((𝒩 ⊗ X̲) ⊗ Vᵛ V) ⊗ (Vᵛ V)^N`. -/
def liftStringSrcSplit (L : Type) (n : ℕ) :
    (Fin k × L) × strType q (doubledWord (n + 1)) ≃ ((Fin k × L) × strType q [false, true]) × strType q (doubledWord n) :=
  (Equiv.prodCongr (Equiv.refl _) (strAppendEquiv [false, true] (doubledWord n))).trans (Equiv.prodAssoc _ _ _).symm

/-- The target `(𝒩 ⊗ (Vᵛ V)^{N+1}) ⊗ X̲` split as `(𝒩 ⊗ Vᵛ V) ⊗ ((Vᵛ V)^N ⊗ X̲)`. -/
def liftStringTgtSplit (L : Type) (n : ℕ) :
    (Fin k × strType q (doubledWord (n + 1))) × L ≃ (Fin k × strType q [false, true]) × (strType q (doubledWord n) × L) :=
  (Equiv.prodCongr (doubledSplit n) (Equiv.refl L)).trans (Equiv.prodAssoc _ _ _)

/-- **The passage of the lift of `X` through a string of pieces** (Lemma 15.75; (L1)), letter by letter:
`R_{X,YT′} = (1_Y ⊗_𝒩 R_{X,T′})(R_{X,Y} ⊗ 1_{T′})`, the passage through the empty string being the identity. -/
def stringLiftPass (B : LiftObj M xfer roots conj keep positive d hpc) : (xs : List (Cs.X pieceSort)) →
    Matrix ((Fin k × strType q (doubledWord xs.length)) × B.L) ((Fin k × B.L) × strType q (doubledWord xs.length)) ℂ
  | [] => Matrix.of fun p r => if p.1.1 = r.1.1 ∧ p.2 = r.1.2 then 1 else 0
  | x :: xs =>
    (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        ((stringLiftPass B xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
      ((piecePass M xfer roots conj keep positive d lxfer hpc R B x ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm id)).submatrix
      (liftStringTgtSplit (k := k) B.L xs.length) (liftStringSrcSplit (k := k) B.L xs.length)

/-- **A map of left modules carried past a carrier** (the transport through one piece, read beside the next letters):
`1_Y ⊗_𝒩 n = ∑ ρ_Y(n_{x'x}) ⊗ E_{x'x}` for `n = ∑ R_{n_{x'x}} ⊗ E_{x'x}`. -/
theorem carriedPast_rightMulMat {Y X X' : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X] [Fintype X']
    [DecidableEq X'] (V : (Fp).Carrier Y) (n : X' → X → (Fin k → ℂ)) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R V (rightMulMat (frobRegAlg R) n) =
      ∑ x', ∑ x, SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) (n x' x) ⊗ₖ Matrix.single x' x (1 : ℂ) := by
  unfold rightMulMat
  rw [carriedPast_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [carriedPast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [carriedPast_rightMulR_kron]

/-- **`1 ⊗ n` on the cut piece is the cut of `1_Y ⊗_𝒩 n`**: `besideR (numRight) (eG) n = (eG ⊗ 1)(1_{Vᵛ V} ⊗_𝒩 n)`. -/
theorem besideR_eq_cut_mul_carriedPast {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (Q : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (hQ : ∀ z, Q * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * Q)
    (n : X' → X → (Fin k → ℂ)) :
    besideR (rightActLin M xfer roots conj keep positive d lxfer hpc R) Q n =
      (Q ⊗ₖ (1 : Matrix X' X' ℂ)) *
        carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (rightMulMat (frobRegAlg R) n) := by
  rw [carriedPast_rightMulMat, Matrix.mul_sum]
  unfold besideR
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  change (numRight M xfer roots conj keep positive d lxfer hpc R (n x' x) * Q) ⊗ₖ _ = _
  rw [← hQ]
  rfl

end SymPlGH.Paper.Section15Steps
