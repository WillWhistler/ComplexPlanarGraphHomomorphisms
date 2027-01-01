module

public import SymPlGH.Paper.Section15PiecesT2_1572StringRule
public import SymPlGH.Paper.Section15PiecesT2_1572PieceLift

/-!
# Lemma 15.75 (T2a): the transport along a string of pieces at the family of Lemma 15.67(a)

* `eq_rightMulMat_of_leftLinear`: a map of left modules of `𝒩 ⊗ X̲` is the right multiplication by its entries.
* `strRule_nil`: the transport along the empty string.
* `onePieceRule_of_transportRel`: the rule through one piece of `lemma_15_75_T2a_onePiece`, read without the cuts:
  `R_{X′,Y}(g ⊗ 1)(e ⊗ 1) = (1_Y ⊗_𝒩 n) R_{X,Y}(e ⊗ 1)`.
* `CutChain`: the cuts reached letter by letter along a string; `strRule_exists`: **the transport along a string**,
  letter by letter, for a class of maps closed under the transport through one piece.

Paper: Lemma 15.75 (T2a); the proof, *properties*.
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

/-- A matrix whose reindexing by two equivalences vanishes vanishes. -/
theorem eq_zero_of_submatrix_equiv {m n m' n' : Type} {X : Matrix m n ℂ} (e₁ : m' ≃ m) (e₂ : n' ≃ n)
    (h : X.submatrix e₁ e₂ = 0) : X = 0 := by
  ext i j
  have := congrFun (congrFun h (e₁.symm i)) (e₂.symm j)
  simpa using this

/-- `(A reindexed on the rows)(B reindexed on the columns) = AB reindexed`. -/
theorem submatrix_rows_mul_cols {I J K' L' M' : Type} [Fintype K'] (A : Matrix J K' ℂ) (Bm : Matrix K' L' ℂ)
    (r : I → J) (c : M' → L') : A.submatrix r id * Bm.submatrix id c = (A * Bm).submatrix r c := by
  ext i j; simp [Matrix.mul_apply]

/-- The reindexing `(Λ ⊗ X) ⊗ 1 → (Λ ⊗ 1) ⊗ X` of the empty string is unitary. -/
theorem nilReindex_iso {q k : ℕ} (X : Type) [Fintype X] [DecidableEq X] :
    (Matrix.of fun (p : (Fin k × strType q []) × X) (r : (Fin k × X) × strType q []) =>
        if p.1.1 = r.1.1 ∧ p.2 = r.1.2 then (1 : ℂ) else 0)ᴴ *
      (Matrix.of fun (p : (Fin k × strType q []) × X) (r : (Fin k × X) × strType q []) =>
        if p.1.1 = r.1.1 ∧ p.2 = r.1.2 then (1 : ℂ) else 0) = 1 := by
  ext ⟨⟨i, b⟩, ⟨⟩⟩ ⟨⟨j, b'⟩, ⟨⟩⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_and, eq_comm]

/-- **A map of left modules of `𝒩 ⊗ X̲` is the right multiplication by its entries.** -/
theorem eq_rightMulMat_of_leftLinear {Λ X X' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype X] [DecidableEq X]
    [Fintype X'] [DecidableEq X'] (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0) (g : Matrix (Λ × X') (Λ × X) ℂ)
    (hg : ∀ z, g * (leftMulR A z ⊗ₖ (1 : Matrix X X ℂ)) = (leftMulR A z ⊗ₖ (1 : Matrix X' X' ℂ)) * g) :
    g = rightMulMat A (fun x' x => sliceBlock g x' x *ᵥ A.unit) := by
  conv_lhs => rw [eq_sum_blocks g]
  unfold rightMulMat
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine eq_rightMulR_of_comm_leftMulR A hmu _ fun z => ?_
  rw [← sliceBlock_mul_kron, hg, sliceBlock_kron_mul]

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

/-- **The transport along the empty string** is the map itself: for `g = ∑ R_{n_{x'x}} ⊗ E_{x'x}`, the rule holds with
the entries `n`. -/
theorem strRule_nil (B B' : LiftObj M xfer roots conj keep positive d hpc) (n : B'.L → B.L → (Fin k → ℂ))
    (e : Fin k → ℂ) :
    StrRule M xfer roots conj keep positive d lxfer hpc R B B' [] (rightMulMat (frobRegAlg R) n) n e := by
  unfold StrRule
  congr 1
  ext ⟨⟨i, u⟩, b'⟩ ⟨⟨j, b⟩, u'⟩
  simp only [stringLiftPass, besideStr, rightMulMat, numRightString, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, List.length_nil]
  simp [ite_and, Matrix.single_apply, Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **The rule through one piece, read without the cuts** (from `lemma_15_75_T2a_onePiece`): for a map `g` of
bimodules and its transport `n` through the cut piece `eG`,
`R_{X′,Y}(g ⊗ 1)(L_e ⊗ 1 ⊗ 1) = (1_{Vᵛ V} ⊗_𝒩 n) R_{X,Y}(L_e ⊗ 1 ⊗ 1)`. -/
theorem onePieceRule_of_transportRel (x : Cs.X pieceSort) {B B' : LiftObj M xfer roots conj keep positive d hpc}
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) (n : B'.L → B.L → (Fin k → ℂ)) {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hgl : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * g)
    (hgr : ∀ w, g * liftRight M xfer roots conj keep positive d lxfer hpc R B w =
      liftRight M xfer roots conj keep positive d lxfer hpc R B' w * g)
    (hT : TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
      (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)
      (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e)
      (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) n) :
    piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
        (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (rightMulMat (frobRegAlg R) n) * piecePass M xfer roots conj keep positive d lxfer hpc R B x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x with hG
  set P := piecePass M xfer roots conj keep positive d lxfer hpc R B x
  set P' := piecePass M xfer roots conj keep positive d lxfer hpc R B' x
  set Le := (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)
  set Le' := (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)
  set Q := leftCut M xfer roots conj keep positive d lxfer hpc R e G
  have hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z * G =
      G * numLeft M xfer roots conj keep positive d lxfer hpc R z := fun z =>
    numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G := fun z =>
    pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hQr : ∀ z, Q * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * Q := fun z =>
    leftCut_comm_numRight M xfer roots conj keep positive d lxfer hpc R hGr z
  -- the cut passages are the passages after the cut of the source
  have hcut : ∀ (Bx : LiftObj M xfer roots conj keep positive d hpc),
      cutPiecePass M xfer roots conj keep positive d lxfer hpc R Bx x e =
        piecePass M xfer roots conj keep positive d lxfer hpc R Bx x *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix Bx.L Bx.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) := by
    intro Bx
    have i1 : piecePass M xfer roots conj keep positive d lxfer hpc R Bx x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix Bx.L Bx.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
        (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix Bx.L Bx.L ℂ)) *
          piecePass M xfer roots conj keep positive d lxfer hpc R Bx x :=
      piecePass_intertwine_left M xfer roots conj keep positive d lxfer hpc R Bx x e
    have r1 : (G ⊗ₖ (1 : Matrix Bx.L Bx.L ℂ)) * piecePass M xfer roots conj keep positive d lxfer hpc R Bx x =
        piecePass M xfer roots conj keep positive d lxfer hpc R Bx x :=
      (piecePass_ranges M xfer roots conj keep positive d lxfer hpc R Bx x).1
    unfold cutPiecePass
    rw [i1, show leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      numLeft M xfer roots conj keep positive d lxfer hpc R e * G from rfl, ← kronOne_mul_kronOne, Matrix.mul_assoc, r1]
  have hLeh : Leᴴ = Le := by
    simp only [Le, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, he.2.2]
  have hLei : Le * Le = Le := by
    simp only [Le, kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he.2.1]
  have hPi : Pᴴ * P = liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x :=
    (piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B x).1
  have hLeP : Le * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x =
      liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x * Le :=
    (liftPieceProj_leftAct_comm M xfer roots conj keep positive d lxfer hpc R B x e).symm
  have hgLe : Le' * (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * Le := by
    simp only [Le, Le', kronOne_mul_kronOne, hgl]
  have hgPi : (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
      liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x =
      liftPieceProj M xfer roots conj keep positive d lxfer hpc R B' x *
        (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) :=
    kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ g hgr G
      (fun z => (hGl z).symm)
  have hr' : P' * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B' x = P' :=
    (piecePass_ranges M xfer roots conj keep positive d lxfer hpc R B' x).2
  have hQ1 : (Q ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (P * Le) = P * Le := by
    rw [← hcut B]; unfold cutPiecePass
    rw [← Matrix.mul_assoc, kronOne_mul_kronOne,
      leftCut_idem M xfer roots conj keep positive d lxfer hpc R (pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x) hGl he]
  have hT' := hT
  unfold TransportRel at hT'
  rw [hcut B, hcut B', Matrix.conjTranspose_mul, hLeh, Matrix.mul_assoc Le, ← Matrix.mul_assoc Pᴴ, hPi, ← Matrix.mul_assoc Le,
    hLeP, Matrix.mul_assoc _ Le Le, hLei,
    besideR_eq_cut_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R Q hQr n] at hT'
  have hcomm := kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ Q hQr (rightMulMat (frobRegAlg R) n)
    (rightMulMat_leftLinear M xfer roots conj keep positive d lxfer hpc R n)
  have step1 : P' * Le' * (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * (liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x * Le) = P' * (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * Le := by
    calc P' * Le' * (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * (liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x * Le) = P' * (Le' * (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ))) * (liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x * Le) := by simp only [Matrix.mul_assoc]
      _ = P' * (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * (Le * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x) * Le := by rw [hgLe]; simp only [Matrix.mul_assoc]
      _ = P' * ((g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x) * (Le * Le) := by rw [hLeP]; simp only [Matrix.mul_assoc]
      _ = P' * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B' x * (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * Le := by rw [hgPi, hLei]; simp only [Matrix.mul_assoc]
      _ = P' * (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * Le := by rw [hr']
  have step2 : (Q ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (rightMulMat (frobRegAlg R) n) * P * Le = carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (rightMulMat (frobRegAlg R) n) * P * Le := by
    rw [hcomm, Matrix.mul_assoc, Matrix.mul_assoc, hQ1, ← Matrix.mul_assoc]
  rw [← step1, hT', ← Matrix.mul_assoc, step2]

/-- **The passage of a lift through a string commutes with the left action**, on the reassociated coordinates. -/
theorem stringLiftPass_leftLinear_assoc (B : LiftObj M xfer roots conj keep positive d hpc) (xs : List (Cs.X pieceSort))
    (z : Fin k → ℂ) :
    (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length) × B.L) (strType q (doubledWord xs.length) × B.L) ℂ)) *
        (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  rw [← Matrix.one_kronecker_one (m := B.L), ← Matrix.one_kronecker_one (m := strType q (doubledWord xs.length)),
    ← kron_assoc_symm_submatrix, ← kron_assoc_symm_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    stringLiftPass_leftLinear]

/-- **The cuts reached letter by letter along a string** (Lemma 15.74 (T1)): from the cut `e`, each letter `x`
carries it to a central projection `e′` below the right end projection of `x`, with `eG_x = G_x e′`; the last one is
`f`. -/
def CutChain : List (Cs.X pieceSort) → (Fin k → ℂ) → (Fin k → ℂ) → Prop
  | [], e, f => f = e
  | x :: xs, e, f => ∃ e', IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' ∧
      regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e' ∧
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ∧
      CutChain xs e' f

/-- **The transport along a string exists** (Lemma 15.75 (T2a), letter by letter): for a class `𝒦` of maps of left
modules from `X^♮` to `X′^♮` closed under the transport through one piece (every `g ∈ 𝒦` has, through every piece
at every cut `e` reaching `e′`, a transport `n₁` with `rightMulMat n₁ ∈ 𝒦`), every `g ∈ 𝒦` has a transport along every
string at every cut with a chain of reached cuts. -/
theorem strRule_exists {B B' : LiftObj M xfer roots conj keep positive d hpc}
    (Cls : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ → Prop)
    (hleft : ∀ g, Cls g → ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * g)
    (hone : ∀ (x : Cs.X pieceSort) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) (e e' : Fin k → ℂ), Cls g →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' →
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x) →
      ∃ n1 : B'.L → B.L → (Fin k → ℂ),
        piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
            (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
            ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
          carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
              (rightMulMat (frobRegAlg R) n1) * piecePass M xfer roots conj keep positive d lxfer hpc R B x *
            ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ∧
        Cls (rightMulMat (frobRegAlg R) n1)) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ), Cls g →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      CutChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      ∃ n : B'.L → B.L → (Fin k → ℂ), StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e
  | [], e, f, g, hg, he, _ => by
    refine ⟨fun x' x => sliceBlock g x' x *ᵥ (frobRegAlg R).unit, ?_⟩
    have hgeq := eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R) g (hleft g hg)
    have h0 := strRule_nil M xfer roots conj keep positive d lxfer hpc R B B'
      (fun x' x => sliceBlock g x' x *ᵥ (frobRegAlg R).unit) e
    rwa [← hgeq] at h0
  | x :: xs, e, f, g, hg, he, hch => by
    obtain ⟨e', he', -, hc, hch'⟩ := hch
    obtain ⟨n1, h1, hC1⟩ := hone x g e e' hg he he' hc
    obtain ⟨n2, h2⟩ := strRule_exists Cls hleft hone xs e' f _ hC1 he' hch'
    exact ⟨n2, strRule_cons M xfer roots conj keep positive d lxfer hpc R x xs g n1 n2 hc he'.1 h1 h2
      (stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B xs)
      (stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B' xs)
      (besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length n2)⟩

/-- The blocks of `∑ R_{n_{x'x}} ⊗ E_{x'x}` are the right multiplications. -/
theorem sliceBlock_rightMulMat {Λ X X' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype X] [DecidableEq X] [Fintype X']
    [DecidableEq X'] (A : RegAlgebra Λ ℂ) (n : X' → X → (Λ → ℂ)) (x' : X') (x : X) :
    sliceBlock (rightMulMat A n) x' x = rightMulR A (n x' x) := by
  ext v w
  simp only [rightMulMat, sliceBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x' (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- Carrying past a carrier respects adjoints. -/
theorem carriedPast_conjTranspose {Y T T' : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T] [Fintype T']
    [DecidableEq T'] (V : (Fp).Carrier Y) (h : Matrix (Fin k × T') (Fin k × T) ℂ) :
    (carriedPast M xfer roots conj keep positive d lxfer hpc R V h)ᴴ =
      carriedPast M xfer roots conj keep positive d lxfer hpc R V hᴴ := by
  unfold carriedPast
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one, Matrix.conjTranspose_submatrix, Matrix.mul_assoc]

/-- The adjoint of a map of left modules is a map of left modules. -/
theorem leftLinear_conjTranspose {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (h : Matrix (Fin k × T') (Fin k × T) ℂ)
    (hh : ∀ z, h * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) = (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T' T' ℂ)) * h)
    (z : Fin k → ℂ) :
    hᴴ * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T' T' ℂ)) = (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) * hᴴ := by
  have hz : ∀ (W : Type) [Fintype W] [DecidableEq W], (leftMulR (frobRegAlg R) (regAlgStar (frobRegAlg R) z) ⊗ₖ
      (1 : Matrix W W ℂ))ᴴ = leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix W W ℂ) := by
    intro W _ _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj,
      regAlgStar_star_dual (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R)]
  have e := congrArg Matrix.conjTranspose (hh (regAlgStar (frobRegAlg R) z))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hz, hz] at e
  exact e.symm

/-- The passage of a lift through the empty string is unitary. -/
theorem stringLiftPass_nil_iso (B : LiftObj M xfer roots conj keep positive d hpc) :
    (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B [])ᴴ *
      stringLiftPass M xfer roots conj keep positive d lxfer hpc R B [] = 1 :=
  nilReindex_iso (k := k) (q := q) B.L

/-- **Faithfulness along a string** (Lemma 15.75 (T2a), *the only map*, letter by letter): if `1_T ⊗_𝒩 m` vanishes on
`R_{X,T}(e X^♮ ⊗ T)`, then `m f = 0` at the cut `f` reached at the end of the string. -/
theorem strRule_vanish {B B' : LiftObj M xfer roots conj keep positive d hpc} :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) (m : B'.L → B.L → (Fin k → ℂ)),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      CutChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      besideStr M xfer roots conj keep positive d lxfer hpc R xs.length m *
          stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) = 0 →
      ∀ x' x, regAlgProd (frobRegAlg R) (m x' x) f = 0
  | [], e, f, m, he, hf, h0 => by
    have hf' : f = e := hf
    subst hf'
    have hn := strRule_nil M xfer roots conj keep positive d lxfer hpc R B B' m f
    unfold StrRule at hn
    rw [h0] at hn
    have h1 : (rightMulMat (frobRegAlg R) m ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) *
        ((leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) = 0 := by
      have := congrArg (fun X => (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B' [])ᴴ * X) hn
      simp only [Matrix.mul_zero] at this
      rw [← this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, stringLiftPass_nil_iso, Matrix.one_mul]
    rw [kronOne_mul_kronOne] at h1
    have h2 : rightMulMat (frobRegAlg R) m * (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B.L B.L ℂ)) = 0 := by
      ext a b
      have := congrFun (congrFun h1 (a, ())) (b, ())
      simpa [Matrix.kroneckerMap_apply] using this
    intro x' x
    have h3 : rightMulR (frobRegAlg R) (m x' x) * leftMulR (frobRegAlg R) f = 0 := by
      rw [← sliceBlock_rightMulMat (frobRegAlg R) m x' x, ← sliceBlock_mul_kron, h2]
      ext; rfl
    have h4 := congrArg (· *ᵥ (frobRegAlg R).unit) h3
    simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec,
      StepsBimoduleMaps.leftMulR_mulVec_unit _ (frobRegAlg_mul_unit R)] at h4
    rw [← regAlgProd_comm_of_central he.1, regAlgProd_eq_rightMulR]
    exact h4
  | x :: xs, e, f, m, he, hch, h0 => by
    obtain ⟨e', he', hsp, hc, hch'⟩ := hch
    set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x with hG
    set P := piecePass M xfer roots conj keep positive d lxfer hpc R B x
    set K := (stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodAssoc _ _ _).symm with hK
    set Bs := (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length m).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hBs
    have hGr : ∀ w, G * SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w =
        SymPlGH.Paper.numberedRightAct (frobRegAlg R)
          (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w * G := fun w =>
      pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w
    have hGi : G * G = G := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
    -- the split form of the hypothesis
    have eL : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord (x :: xs).length)) (strType q (doubledWord (x :: xs).length)) ℂ) =
        (((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
          (liftStringSrcSplit (k := k) B.L xs.length) (liftStringSrcSplit (k := k) B.L xs.length) :=
      kron_one_string_split xs.length _
    have eBs : besideStr M xfer roots conj keep positive d lxfer hpc R (x :: xs).length m =
        (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) Bs).submatrix (liftStringTgtSplit (k := k) B'.L xs.length) (liftStringTgtSplit (k := k) B.L xs.length) :=
      besideStr_succ M xfer roots conj keep positive d lxfer hpc R xs.length m
    rw [eBs, eL, stringLiftPass.eq_2] at h0
    erw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at h0
    have h0s := eq_zero_of_submatrix_equiv _ _ h0
    -- the passage through the first letter after the cut
    have hP : P * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
        (G ⊗ₖ (1 : Matrix B.L B.L ℂ)) * ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ
          (1 : Matrix B.L B.L ℂ)) * P) := by
      have i1 : P * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
          (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P :=
        piecePass_intertwine_left M xfer roots conj keep positive d lxfer hpc R B x e
      have r1 : (G ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P = P :=
        (piecePass_ranges M xfer roots conj keep positive d lxfer hpc R B x).1
      rw [i1]
      conv_lhs => rw [← r1, ← Matrix.mul_assoc, kronOne_mul_kronOne]
      have hcc : numLeft M xfer roots conj keep positive d lxfer hpc R e * G =
          G * numRight M xfer roots conj keep positive d lxfer hpc R e' := hc
      rw [hcc, ← kronOne_mul_kronOne, Matrix.mul_assoc]
    have hG1 : ((G ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm = G ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ) := by
      rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one]
    have hR1 : ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
        carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) := by
      rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one, he'.1, carriedPast_rightMulR_kron]
      rfl
    have eB : ∀ (X : Matrix ((Fin k × strType q [false, true]) × B.L) ((Fin k × strType q [false, true]) × B.L) ℂ)
        (Y : Matrix ((Fin k × strType q [false, true]) × B.L) ((Fin k × B.L) × strType q [false, true]) ℂ),
        ((X * Y) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id =
          (X ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
            (Y ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
      intro X Y; rw [Matrix.submatrix_mul_equiv, kronOne_mul_kronOne]
    have hKl := stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B xs
    have hBl := besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length m
    have hLe2 : ∀ z, (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) =
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) := by
      intro z
      rw [kronOne_mul_kronOne, kronOne_mul_kronOne,
        leftMulR_comm_of_central (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) he'.1]
    set h := Bs * K * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) with hh
    have hhl : ∀ z, h * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) =
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * h := by
      intro z
      calc h * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) = Bs * (K * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ))) * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) := by
            rw [hh, Matrix.mul_assoc, hLe2]; simp only [Matrix.mul_assoc]
        _ = Bs * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.L) (strType q (doubledWord xs.length) × B.L) ℂ)) * K * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) := by rw [hKl]; simp only [Matrix.mul_assoc, hK, hBs]
        _ = (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * h := by rw [hBl, hh]; simp only [Matrix.mul_assoc, hK, hBs]
    -- `(G ⊗ 1)(1 ⊗_𝒩 h) = 0`
    have hY : (G ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h *
        (P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id = 0 := by
      have t := h0s
      rw [Matrix.mul_assoc, Matrix.mul_assoc, submatrixRows_mul, kronOne_mul_kronOne, hP, eB, eB, hG1, hR1] at t
      rw [← Matrix.mul_assoc (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K), ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr _ hKl,
        ← Matrix.mul_assoc (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) Bs), ← Matrix.mul_assoc (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) Bs),
        ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr _ hBl] at t
      rw [hh, carriedPast_mul, carriedPast_mul]
      simp only [Matrix.mul_assoc] at t ⊢
      exact t
    have hPa : (P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id)ᴴ =
        G ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ) := by
      have hU : P * Pᴴ = G ⊗ₖ (1 : Matrix B.L B.L ℂ) :=
        (piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B x).2
      rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        submatrix_rows_mul_cols, kronOne_mul_kronOne, hU, hG1]
    have hZ : (G ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h = 0 := by
      have t := congrArg (· * ((P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id)ᴴ) hY
      simp only [Matrix.zero_mul] at t
      rw [Matrix.mul_assoc, hPa, Matrix.mul_assoc,
        ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr h hhl, ← Matrix.mul_assoc,
        kronOne_mul_kronOne, hGi] at t
      exact t
    have hhH : ∀ z, (h * hᴴ) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) =
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * (h * hᴴ) := by
      intro z
      rw [Matrix.mul_assoc, leftLinear_conjTranspose M xfer roots conj keep positive d lxfer hpc R h hhl z,
        ← Matrix.mul_assoc, hhl, Matrix.mul_assoc]
    have hZ2 : (G ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (h * hᴴ) = 0 := by
      rw [carriedPast_mul, ← Matrix.mul_assoc, hZ, Matrix.zero_mul]
    have hF := pieceTensor_faithful_of (R := R) G
      (fun z => pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z)
      (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R G) (h * hᴴ) hhH hZ2
    have hX : (leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R G) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * h = 0 := by
      set S := leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R G) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)
      have hz : (S * h)ᴴᴴ * (S * h)ᴴ = 0 := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h,
          ← Matrix.mul_assoc S, hF, Matrix.zero_mul]
      exact Matrix.conjTranspose_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)
    have hh2 : h = (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * h := by
      have hidem : (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) *
          (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) =
          leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ) := by
        rw [kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he'.2.1]
      symm
      calc (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * h = (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) * Bs * K * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) := by rw [hh]; simp only [Matrix.mul_assoc]
        _ = Bs * ((leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.L) (strType q (doubledWord xs.length) × B.L) ℂ)) * K) * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) := by rw [← hBl]; simp only [Matrix.mul_assoc, hK, hBs]
        _ = Bs * K * ((leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ)) * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.L × strType q (doubledWord xs.length)) (B.L × strType q (doubledWord xs.length)) ℂ))) := by rw [← hKl]; simp only [Matrix.mul_assoc, hK, hBs]
        _ = h := by rw [hidem, hh]
    have hzero : h = 0 := by
      have hs : leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ) =
          (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) *
            (leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R G) ⊗ₖ
              (1 : Matrix (strType q (doubledWord xs.length) × B'.L) (strType q (doubledWord xs.length) × B'.L) ℂ)) := by
        rw [kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hsp]
      rw [hh2, hs, Matrix.mul_assoc, hX, Matrix.mul_zero]
    have hfin : besideStr M xfer roots conj keep positive d lxfer hpc R xs.length m *
        stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs *
        ((leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) = 0 := by
      apply eq_zero_of_submatrix_equiv (Equiv.prodAssoc (Fin k) (strType q (doubledWord xs.length)) B'.L).symm (Equiv.prodAssoc (Fin k) B.L (strType q (doubledWord xs.length))).symm
      rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) B.L (strType q (doubledWord xs.length))).symm,
        ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) (strType q (doubledWord xs.length)) B.L).symm, kron_assoc_symm_submatrix,
        Matrix.one_kronecker_one]
      exact hzero
    exact strRule_vanish xs e' f m he' hch' hfin

theorem besideStr_sub {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (N : ℕ)
    (n n' : X' → X → (Fin k → ℂ)) :
    besideStr M xfer roots conj keep positive d lxfer hpc R N (n - n') =
      besideStr M xfer roots conj keep positive d lxfer hpc R N n - besideStr M xfer roots conj keep positive d lxfer hpc R N n' := by
  unfold besideStr
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, numRightString_sub, kronecker_sub_left']

/-- **The transport along a string is unique** at the cut reached (Lemma 15.75 (T2a), *the only map*): two solutions
`n`, `n′` of the rule along a string at the cut `e`, with the cuts reached ending at `f`, agree below `f`. -/
theorem strRule_unique {B B' : LiftObj M xfer roots conj keep positive d hpc} (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) (n n' : B'.L → B.L → (Fin k → ℂ))
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : CutChain M xfer roots conj keep positive d lxfer hpc R xs e f)
    (h1 : StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e)
    (h2 : StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n' e) :
    ∀ x' x, regAlgProd (frobRegAlg R) (n x' x) f = regAlgProd (frobRegAlg R) (n' x' x) f := by
  have h0 : besideStr M xfer roots conj keep positive d lxfer hpc R xs.length (n - n') *
      stringLiftPass M xfer roots conj keep positive d lxfer hpc R B xs *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.L B.L ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) = 0 := by
    unfold StrRule at h1 h2
    rw [besideStr_sub, Matrix.sub_mul, Matrix.sub_mul, ← h1, ← h2, sub_self]
  intro x' x
  have := strRule_vanish M xfer roots conj keep positive d lxfer hpc R xs e f (n - n') he hch h0 x' x
  have hl : ∀ a b : Fin k → ℂ, regAlgProd (frobRegAlg R) (a - b) f =
      regAlgProd (frobRegAlg R) a f - regAlgProd (frobRegAlg R) b f := by
    intro a b; funext i; simp only [regAlgProd, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Pi.sub_apply, Pi.sub_apply, hl, sub_eq_zero] at this
  exact this

end SymPlGH.Paper.Section15Steps
