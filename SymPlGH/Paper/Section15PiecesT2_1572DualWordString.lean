module

public import SymPlGH.Paper.Section15PiecesT2_1572DualWordPass

/-!
# Lemma 15.75 (T2a): the passage of a lift along a string of pieces, and the transport rule, for every lift given by
its passage through the doubled wire

The letter-by-letter passage `R_{X,T}` and the transport rule along a string for a `PassDatum` (the lift of a bundle,
of a word of bundles), with the rule for `x :: xs` from the rule through `x` and along `xs`, the empty string, the
faithfulness and the uniqueness along a string.

* `datumStringPass`, `DatumStrRule`, `datumStringPass_leftLinear`, `datumStringPass_leftLinear_assoc`;
* `datumStrRule_cons`, `datumStrRule_nil`, `datumStrRule_exists`, `datumStrRule_vanish`, `datumStrRule_unique`.

Paper: Lemma 15.75 (T2a); the proof, *properties*; Lemma 15.73 (T0a), (T0b).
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The passage of the lift of `X` through a string of pieces** (Lemma 15.75; (L1)), letter by letter:
`R_{X,YT′} = (1_Y ⊗_𝒩 R_{X,T′})(R_{X,Y} ⊗ 1_{T′})`, the passage through the empty string being the identity. -/
def datumStringPass (B : PassDatum M xfer roots conj keep positive d lxfer hpc R) : (xs : List (Cs.X pieceSort)) →
    Matrix ((Fin k × strType q (doubledWord xs.length)) × B.Y) ((Fin k × B.Y) × strType q (doubledWord xs.length)) ℂ
  | [] => Matrix.of fun p r => if p.1.1 = r.1.1 ∧ p.2 = r.1.2 then 1 else 0
  | x :: xs =>
    (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        ((datumStringPass B xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
      ((datumPiecePass B x ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm id)).submatrix
      (liftStringTgtSplit (k := k) B.Y xs.length) (liftStringSrcSplit (k := k) B.Y xs.length)

/-- **The transport rule along a string** (Lemma 15.75 (T2a)): `R_{X′,T} (g ⊗ 1) = (1_T ⊗ n) R_{X,T}` on `e X^♮ ⊗_𝒩 T`. -/
def DatumStrRule (B B' : PassDatum M xfer roots conj keep positive d lxfer hpc R) (xs : List (Cs.X pieceSort))
    (g : Matrix (Fin k × B'.Y) (Fin k × B.Y) ℂ) (n : B'.Y → B.Y → (Fin k → ℂ)) (e : Fin k → ℂ) : Prop :=
  datumStringPass M xfer roots conj keep positive d lxfer hpc R B' xs *
      (g ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
    besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n *
      datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ))

/-- **The passage of a lift through a string commutes with the left action** (Lemma 15.73 (T0a), letter by letter). -/
theorem datumStringPass_leftLinear (B : PassDatum M xfer roots conj keep positive d lxfer hpc R) :
    ∀ (xs : List (Cs.X pieceSort)) (z : Fin k → ℂ),
      datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs *
          ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
        ((leftMulR (frobRegAlg R) z ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) ⊗ₖ
          (1 : Matrix B.Y B.Y ℂ)) * datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs
  | [], z => by
    ext ⟨⟨i, u⟩, b⟩ ⟨⟨j, b'⟩, u'⟩
    simp only [datumStringPass, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
  | x :: xs, z => by
    have ih := datumStringPass_leftLinear B xs
    have hKl : ∀ z', (datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        (leftMulR (frobRegAlg R) z' ⊗ₖ
          (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) =
        (leftMulR (frobRegAlg R) z' ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length) × B.Y) (strType q (doubledWord xs.length) × B.Y) ℂ)) *
        (datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
      intro z'
      rw [← Matrix.one_kronecker_one (m := B.Y), ← Matrix.one_kronecker_one (m := strType q (doubledWord xs.length)),
        ← kron_assoc_symm_submatrix, ← kron_assoc_symm_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        ih z']
    have i1 : datumPiecePass B x *
        ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
        ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
          (1 : Matrix B.Y B.Y ℂ)) * datumPiecePass B x :=
      datumPiecePass_intertwine_left B x z
    have e1 : (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord (x :: xs).length)) (strType q (doubledWord (x :: xs).length)) ℂ) =
        (((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
          (liftStringSrcSplit (k := k) B.Y xs.length) (liftStringSrcSplit (k := k) B.Y xs.length) :=
      kron_one_string_split xs.length _
    have e2 : (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord (x :: xs).length)) (strType q (doubledWord (x :: xs).length)) ℂ)) ⊗ₖ (1 : Matrix B.Y B.Y ℂ) =
        ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length) × B.Y) (strType q (doubledWord xs.length) × B.Y) ℂ)).submatrix
          (liftStringTgtSplit (k := k) B.Y xs.length) (liftStringTgtSplit (k := k) B.Y xs.length) :=
      kron_one_tgtSplit xs.length _
    rw [e1, e2, datumStringPass.eq_2]
    erw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    congr 1
    rw [Matrix.mul_assoc, submatrixRows_mul, kronOne_mul_kronOne, i1, ← kronOne_mul_kronOne,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm, kron_assoc_symm_submatrix, Matrix.one_kronecker_one,
      ← Matrix.mul_assoc, carriedPast_leftLinear M xfer roots conj keep positive d lxfer hpc R _ _ hKl z, Matrix.mul_assoc]

/-- **The passage of a lift through a string commutes with the left action**, on the reassociated coordinates. -/
theorem datumStringPass_leftLinear_assoc (B : PassDatum M xfer roots conj keep positive d lxfer hpc R) (xs : List (Cs.X pieceSort))
    (z : Fin k → ℂ) :
    (datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length) × B.Y) (strType q (doubledWord xs.length) × B.Y) ℂ)) *
        (datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
  rw [← Matrix.one_kronecker_one (m := B.Y), ← Matrix.one_kronecker_one (m := strType q (doubledWord xs.length)),
    ← kron_assoc_symm_submatrix, ← kron_assoc_symm_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    datumStringPass_leftLinear]

section ConsSplit

variable (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort)) {B B' : PassDatum M xfer roots conj keep positive d lxfer hpc R}

/-- **The transport rule along `x :: xs`, read on the split coordinates** (Lemma 15.75 (T2a), letter by letter): from
the rule through the first letter at the cut `e` (with the transport `n₁`), `eG = Gẽ`, and the rule along the rest at
the cut `ẽ` for the transport `n₁` (with the transport `n₂`), the rule along the whole string holds for `n₂`. -/
theorem datumStrRule_cons_split (g : Matrix (Fin k × B'.Y) (Fin k × B.Y) ℂ) (n1 n2 : B'.Y → B.Y → (Fin k → ℂ))
    {e e' : Fin k → ℂ}
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (he' : RegAlgCentral (frobRegAlg R) e')
    (h1 : datumPiecePass B' x *
        (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (rightMulMat (frobRegAlg R) n1) * datumPiecePass B x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)))
    (h2 : DatumStrRule M xfer roots conj keep positive d lxfer hpc R B B' xs (rightMulMat (frobRegAlg R) n1) n2 e')
    (hK : ∀ z, (datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.Y) (strType q (doubledWord xs.length) × B.Y) ℂ)) *
        (datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)
    (hK' : ∀ z, (datumStringPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (B'.Y × strType q (doubledWord xs.length)) (B'.Y × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) *
        (datumStringPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)
    (hBes : ∀ z, (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.Y) (strType q (doubledWord xs.length) × B.Y) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) :
    carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) ((datumStringPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
        (datumPiecePass B' x ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
        (((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) ((besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
        carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) ((datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
        (datumPiecePass B x ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        (((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x with hG
  set P := datumPiecePass B x with hPdef
  set P' := datumPiecePass B' x with hP'def
  set K := (datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hKdef
  set K' := (datumStringPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hK'def
  set Bs := (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm with hBsdef
  set N1 := (rightMulMat (frobRegAlg R) n1 ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
    (Equiv.prodAssoc _ _ _).symm with hN1
  -- the passage through the first letter, after the cut `e`
  have hP : P * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      (G ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) * ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) * P) := by
    have i1 : P * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
        (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) * P :=
      datumPiecePass_intertwine_left B x e
    have r1 : (G ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) * P = P :=
      (datumPiecePass_ranges B x).1
    rw [i1]
    conv_lhs => rw [← r1, ← Matrix.mul_assoc, kronOne_mul_kronOne]
    have hc : numLeft M xfer roots conj keep positive d lxfer hpc R e * G = G * numRight M xfer roots conj keep positive d lxfer hpc R e' := hcut
    rw [hc, ← kronOne_mul_kronOne, Matrix.mul_assoc]
  have eA : ∀ {Bx By : PassDatum M xfer roots conj keep positive d lxfer hpc R}
      (Pm : Matrix ((Fin k × strType q [false, true]) × Bx.Y) ((Fin k × By.Y) × strType q [false, true]) ℂ) (Y : Matrix ((Fin k × By.Y) × strType q [false, true]) ((Fin k × B.Y) × strType q [false, true]) ℂ),
      (Pm ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id * (Y ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
        ((Pm * Y) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
    intro Bx By Pm Y; rw [submatrixRows_mul, kronOne_mul_kronOne]
  have eB : ∀ {Bx By : PassDatum M xfer roots conj keep positive d lxfer hpc R}
      (X : Matrix ((Fin k × strType q [false, true]) × Bx.Y) ((Fin k × strType q [false, true]) × By.Y) ℂ) (Y : Matrix ((Fin k × strType q [false, true]) × By.Y) ((Fin k × B.Y) × strType q [false, true]) ℂ),
      ((X * Y) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id =
        (X ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          (Y ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
    intro Bx By X Y
    rw [Matrix.submatrix_mul_equiv, kronOne_mul_kronOne]
  have hC_N1 : (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (rightMulMat (frobRegAlg R) n1) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm = carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) N1 :=
    (carriedPast_kron_assoc M xfer roots conj keep positive d lxfer hpc R _ _ _).symm
  have hG1 : ((G ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodAssoc _ _ _).symm = G ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ) := by
    rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one]
  have hR1 : ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ
      (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) := by
    rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one, he', carriedPast_rightMulR_kron]
    rfl
  have hGr : ∀ w, G * SymPlGH.Paper.numberedRightAct (frobRegAlg R)
      (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) w * G := fun w =>
    pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w
  have hLe : ∀ (Bx : PassDatum M xfer roots conj keep positive d lxfer hpc R) (z : Fin k → ℂ),
      ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix Bx.Y Bx.Y ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (Bx.Y × strType q (doubledWord xs.length)) (Bx.Y × strType q (doubledWord xs.length)) ℂ) := fun Bx z => by
    rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one]
  have hNl : ∀ z, N1 * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B'.Y × strType q (doubledWord xs.length)) (B'.Y × strType q (doubledWord xs.length)) ℂ)) * N1 := by
    intro z
    rw [← hLe B z, ← hLe B' z, hN1, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, kronOne_mul_kronOne,
      kronOne_mul_kronOne, rightMulMat_leftLinear]
  have hKN : ∀ z, (K' * N1) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * (K' * N1) := by
    intro z
    rw [Matrix.mul_assoc, hNl, ← Matrix.mul_assoc, hK' z, Matrix.mul_assoc]
  have h2' : K' * N1 * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) =
      Bs * K * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) := by
    have := congrArg (fun Mx => Mx.submatrix (Equiv.prodAssoc (Fin k) (strType q (doubledWord xs.length)) B'.Y).symm
      (Equiv.prodAssoc (Fin k) B.Y (strType q (doubledWord xs.length))).symm) h2
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) B.Y (strType q (doubledWord xs.length))).symm,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) B'.Y (strType q (doubledWord xs.length))).symm,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) B.Y (strType q (doubledWord xs.length))).symm,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) (strType q (doubledWord xs.length)) B.Y).symm, hLe B e'] at this
    exact this
  calc carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K' * (P' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
        (((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ))
      = carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K' * ((P' * (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ))) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, kronOne_mul_kronOne, eA, Matrix.mul_assoc]
    _ = carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K' * (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) N1 * ((G ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) *
          (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) *
            (P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id))) := by
        rw [h1, Matrix.mul_assoc, hP, eB, eB, eB, hC_N1, hG1, hR1]
    _ = (G ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) *
          carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (K' * N1 * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ))) *
          (P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
        rw [carriedPast_mul, carriedPast_mul, ← Matrix.mul_assoc (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K'), ← carriedPast_mul,
          ← Matrix.mul_assoc, ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr _ hKN]
        simp only [Matrix.mul_assoc]
    _ = (G ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) Bs * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K *
          carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) *
          (P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
        rw [h2', carriedPast_mul, carriedPast_mul]
        simp only [Matrix.mul_assoc]
    _ = carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) Bs * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) K * (((G ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) * ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ
          (1 : Matrix B.Y B.Y ℂ)) * P)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
        rw [kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr _ hBes,
          Matrix.mul_assoc (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) Bs), kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr _ hK, eB, eB, hG1, hR1]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hP, ← eA]
        simp only [Matrix.mul_assoc]

/-- **The transport rule along `x :: xs`** (Lemma 15.75 (T2a), letter by letter): from the rule through the first
letter at the cut `e` (the transport `n₁`), `eG = Gẽ`, and the rule along `xs` at the cut `ẽ` for the transport `n₁`
(the transport `n₂`), the rule along `x :: xs` holds at `e` with the transport `n₂`. -/
theorem datumStrRule_cons (g : Matrix (Fin k × B'.Y) (Fin k × B.Y) ℂ) (n1 n2 : B'.Y → B.Y → (Fin k → ℂ))
    {e e' : Fin k → ℂ}
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (he' : RegAlgCentral (frobRegAlg R) e')
    (h1 : datumPiecePass B' x *
        (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (rightMulMat (frobRegAlg R) n1) * datumPiecePass B x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)))
    (h2 : DatumStrRule M xfer roots conj keep positive d lxfer hpc R B B' xs (rightMulMat (frobRegAlg R) n1) n2 e')
    (hK : ∀ z, (datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.Y) (strType q (doubledWord xs.length) × B.Y) ℂ)) *
        (datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm) (hK' : ∀ z, (datumStringPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (B'.Y × strType q (doubledWord xs.length)) (B'.Y × strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) *
        (datumStringPass M xfer roots conj keep positive d lxfer hpc R B' xs).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm) (hBes : ∀ z, (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.Y) (strType q (doubledWord xs.length) × B.Y) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * (besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) :
    DatumStrRule M xfer roots conj keep positive d lxfer hpc R B B' (x :: xs) g n2 e := by
  unfold DatumStrRule
  have e1 : g ⊗ₖ (1 : Matrix (strType q (doubledWord (x :: xs).length)) (strType q (doubledWord (x :: xs).length)) ℂ) =
      ((g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
        (liftStringSrcSplit (k := k) B'.Y xs.length) (liftStringSrcSplit (k := k) B.Y xs.length) :=
    kron_one_string_split xs.length g
  have e2 : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord (x :: xs).length)) (strType q (doubledWord (x :: xs).length)) ℂ) =
      (((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
        (liftStringSrcSplit (k := k) B.Y xs.length) (liftStringSrcSplit (k := k) B.Y xs.length) :=
    kron_one_string_split xs.length _
  have e3 : besideStr M xfer roots conj keep positive d lxfer hpc R (x :: xs).length n2 =
      (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
        ((besideStr M xfer roots conj keep positive d lxfer hpc R xs.length n2).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)).submatrix
        (liftStringTgtSplit (k := k) B'.Y xs.length) (liftStringTgtSplit (k := k) B.Y xs.length) :=
    besideStr_succ M xfer roots conj keep positive d lxfer hpc R xs.length n2
  rw [e1, e2, e3]
  rw [datumStringPass.eq_2, datumStringPass.eq_2]
  erw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  simp only [Matrix.mul_assoc]
  have := datumStrRule_cons_split M xfer roots conj keep positive d lxfer hpc R x xs g n1 n2 hcut he' h1 h2 hK hK' hBes
  simp only [Matrix.mul_assoc] at this
  exact this

end ConsSplit

/-- **The transport along the empty string** is the map itself: for `g = ∑ R_{n_{x'x}} ⊗ E_{x'x}`, the rule holds with
the entries `n`. -/
theorem datumStrRule_nil (B B' : PassDatum M xfer roots conj keep positive d lxfer hpc R) (n : B'.Y → B.Y → (Fin k → ℂ))
    (e : Fin k → ℂ) :
    DatumStrRule M xfer roots conj keep positive d lxfer hpc R B B' [] (rightMulMat (frobRegAlg R) n) n e := by
  unfold DatumStrRule
  congr 1
  ext ⟨⟨i, u⟩, b'⟩ ⟨⟨j, b⟩, u'⟩
  simp only [datumStringPass, besideStr, rightMulMat, numRightString, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, List.length_nil]
  simp [ite_and, Matrix.single_apply, Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **The transport along a string exists** (Lemma 15.75 (T2a), letter by letter): for a class `𝒦` of maps of left
modules from `X^♮` to `X′^♮` closed under the transport through one piece (every `g ∈ 𝒦` has, through every piece
at every cut `e` reaching `e′`, a transport `n₁` with `rightMulMat n₁ ∈ 𝒦`), every `g ∈ 𝒦` has a transport along every
string at every cut with a chain of reached cuts. -/
theorem datumStrRule_exists {B B' : PassDatum M xfer roots conj keep positive d lxfer hpc R}
    (Cls : Matrix (Fin k × B'.Y) (Fin k × B.Y) ℂ → Prop)
    (hleft : ∀ g, Cls g → ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix B'.Y B'.Y ℂ)) * g)
    (hone : ∀ (x : Cs.X pieceSort) (g : Matrix (Fin k × B'.Y) (Fin k × B.Y) ℂ) (e e' : Fin k → ℂ), Cls g →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' →
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x) →
      ∃ n1 : B'.Y → B.Y → (Fin k → ℂ),
        datumPiecePass B' x *
            (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
            ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
          carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
              (rightMulMat (frobRegAlg R) n1) * datumPiecePass B x *
            ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ∧
        Cls (rightMulMat (frobRegAlg R) n1)) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) (g : Matrix (Fin k × B'.Y) (Fin k × B.Y) ℂ), Cls g →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      CutChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      ∃ n : B'.Y → B.Y → (Fin k → ℂ), DatumStrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e
  | [], e, f, g, hg, he, _ => by
    refine ⟨fun x' x => sliceBlock g x' x *ᵥ (frobRegAlg R).unit, ?_⟩
    have hgeq := eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R) g (hleft g hg)
    have h0 := datumStrRule_nil M xfer roots conj keep positive d lxfer hpc R B B'
      (fun x' x => sliceBlock g x' x *ᵥ (frobRegAlg R).unit) e
    rwa [← hgeq] at h0
  | x :: xs, e, f, g, hg, he, hch => by
    obtain ⟨e', he', -, hc, hch'⟩ := hch
    obtain ⟨n1, h1, hC1⟩ := hone x g e e' hg he he' hc
    obtain ⟨n2, h2⟩ := datumStrRule_exists Cls hleft hone xs e' f _ hC1 he' hch'
    exact ⟨n2, datumStrRule_cons M xfer roots conj keep positive d lxfer hpc R x xs g n1 n2 hc he'.1 h1 h2
      (datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B xs)
      (datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B' xs)
      (besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length n2)⟩

/-- The passage of a lift through the empty string is unitary. -/
theorem datumStringPass_nil_iso (B : PassDatum M xfer roots conj keep positive d lxfer hpc R) :
    (datumStringPass M xfer roots conj keep positive d lxfer hpc R B [])ᴴ *
      datumStringPass M xfer roots conj keep positive d lxfer hpc R B [] = 1 :=
  nilReindex_iso (k := k) (q := q) B.Y

/-- **Faithfulness along a string** (Lemma 15.75 (T2a), *the only map*, letter by letter): if `1_T ⊗_𝒩 m` vanishes on
`R_{X,T}(e X^♮ ⊗ T)`, then `m f = 0` at the cut `f` reached at the end of the string. -/
theorem datumStrRule_vanish {B B' : PassDatum M xfer roots conj keep positive d lxfer hpc R} :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) (m : B'.Y → B.Y → (Fin k → ℂ)),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      CutChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      besideStr M xfer roots conj keep positive d lxfer hpc R xs.length m *
          datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs *
          ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ
            (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) = 0 →
      ∀ x' x, regAlgProd (frobRegAlg R) (m x' x) f = 0
  | [], e, f, m, he, hf, h0 => by
    have hf' : f = e := hf
    subst hf'
    have hn := datumStrRule_nil M xfer roots conj keep positive d lxfer hpc R B B' m f
    unfold DatumStrRule at hn
    rw [h0] at hn
    have h1 : (rightMulMat (frobRegAlg R) m ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) *
        ((leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) = 0 := by
      have := congrArg (fun X => (datumStringPass M xfer roots conj keep positive d lxfer hpc R B' [])ᴴ * X) hn
      simp only [Matrix.mul_zero] at this
      rw [← this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, datumStringPass_nil_iso, Matrix.one_mul]
    rw [kronOne_mul_kronOne] at h1
    have h2 : rightMulMat (frobRegAlg R) m * (leftMulR (frobRegAlg R) f ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) = 0 := by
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
    set P := datumPiecePass B x
    set K := (datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs).submatrix (Equiv.prodAssoc _ _ _).symm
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
    have eL : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord (x :: xs).length)) (strType q (doubledWord (x :: xs).length)) ℂ) =
        (((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
          (liftStringSrcSplit (k := k) B.Y xs.length) (liftStringSrcSplit (k := k) B.Y xs.length) :=
      kron_one_string_split xs.length _
    have eBs : besideStr M xfer roots conj keep positive d lxfer hpc R (x :: xs).length m =
        (carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) Bs).submatrix (liftStringTgtSplit (k := k) B'.Y xs.length) (liftStringTgtSplit (k := k) B.Y xs.length) :=
      besideStr_succ M xfer roots conj keep positive d lxfer hpc R xs.length m
    rw [eBs, eL, datumStringPass.eq_2] at h0
    erw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at h0
    have h0s := eq_zero_of_submatrix_equiv _ _ h0
    -- the passage through the first letter after the cut
    have hP : P * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
        (G ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) * ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ
          (1 : Matrix B.Y B.Y ℂ)) * P) := by
      have i1 : P * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
          (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) * P :=
        datumPiecePass_intertwine_left B x e
      have r1 : (G ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) * P = P :=
        (datumPiecePass_ranges B x).1
      rw [i1]
      conv_lhs => rw [← r1, ← Matrix.mul_assoc, kronOne_mul_kronOne]
      have hcc : numLeft M xfer roots conj keep positive d lxfer hpc R e * G =
          G * numRight M xfer roots conj keep positive d lxfer hpc R e' := hc
      rw [hcc, ← kronOne_mul_kronOne, Matrix.mul_assoc]
    have hG1 : ((G ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm = G ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ) := by
      rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one]
    have hR1 : ((numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
        carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) := by
      rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one, he'.1, carriedPast_rightMulR_kron]
      rfl
    have eB : ∀ (X : Matrix ((Fin k × strType q [false, true]) × B.Y) ((Fin k × strType q [false, true]) × B.Y) ℂ)
        (Y : Matrix ((Fin k × strType q [false, true]) × B.Y) ((Fin k × B.Y) × strType q [false, true]) ℂ),
        ((X * Y) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id =
          (X ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
            (Y ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id := by
      intro X Y; rw [Matrix.submatrix_mul_equiv, kronOne_mul_kronOne]
    have hKl := datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B xs
    have hBl := besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length m
    have hLe2 : ∀ z, (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) =
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) := by
      intro z
      rw [kronOne_mul_kronOne, kronOne_mul_kronOne,
        leftMulR_comm_of_central (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) he'.1]
    set h := Bs * K * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) with hh
    have hhl : ∀ z, h * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) =
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * h := by
      intro z
      calc h * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) = Bs * (K * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ))) * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) := by
            rw [hh, Matrix.mul_assoc, hLe2]; simp only [Matrix.mul_assoc]
        _ = Bs * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.Y) (strType q (doubledWord xs.length) × B.Y) ℂ)) * K * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) := by rw [hKl]; simp only [Matrix.mul_assoc, hK, hBs]
        _ = (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * h := by rw [hBl, hh]; simp only [Matrix.mul_assoc, hK, hBs]
    -- `(G ⊗ 1)(1 ⊗_𝒩 h) = 0`
    have hY : (G ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h *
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
        G ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ) := by
      have hU : P * Pᴴ = G ⊗ₖ (1 : Matrix B.Y B.Y ℂ) :=
        (datumPiecePass_unitary B x).2
      rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        submatrix_rows_mul_cols, kronOne_mul_kronOne, hU, hG1]
    have hZ : (G ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) h = 0 := by
      have t := congrArg (· * ((P ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id)ᴴ) hY
      simp only [Matrix.zero_mul] at t
      rw [Matrix.mul_assoc, hPa, Matrix.mul_assoc,
        ← kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ G hGr h hhl, ← Matrix.mul_assoc,
        kronOne_mul_kronOne, hGi] at t
      exact t
    have hhH : ∀ z, (h * hᴴ) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) =
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * (h * hᴴ) := by
      intro z
      rw [Matrix.mul_assoc, leftLinear_conjTranspose M xfer roots conj keep positive d lxfer hpc R h hhl z,
        ← Matrix.mul_assoc, hhl, Matrix.mul_assoc]
    have hZ2 : (G ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc) (h * hᴴ) = 0 := by
      rw [carriedPast_mul, ← Matrix.mul_assoc, hZ, Matrix.zero_mul]
    have hF := pieceTensor_faithful_of (R := R) G
      (fun z => pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z)
      (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R G) (h * hᴴ) hhH hZ2
    have hX : (leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R G) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * h = 0 := by
      set S := leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R G) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)
      have hz : (S * h)ᴴᴴ * (S * h)ᴴ = 0 := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h,
          ← Matrix.mul_assoc S, hF, Matrix.zero_mul]
      exact Matrix.conjTranspose_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)
    have hh2 : h = (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * h := by
      have hidem : (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) *
          (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) =
          leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ) := by
        rw [kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he'.2.1]
      symm
      calc (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * h = (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) * Bs * K * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) := by rw [hh]; simp only [Matrix.mul_assoc]
        _ = Bs * ((leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B.Y) (strType q (doubledWord xs.length) × B.Y) ℂ)) * K) * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) := by rw [← hBl]; simp only [Matrix.mul_assoc, hK, hBs]
        _ = Bs * K * ((leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ)) * (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (B.Y × strType q (doubledWord xs.length)) (B.Y × strType q (doubledWord xs.length)) ℂ))) := by rw [← hKl]; simp only [Matrix.mul_assoc, hK, hBs]
        _ = h := by rw [hidem, hh]
    have hzero : h = 0 := by
      have hs : leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ) =
          (leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) *
            (leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R G) ⊗ₖ
              (1 : Matrix (strType q (doubledWord xs.length) × B'.Y) (strType q (doubledWord xs.length) × B'.Y) ℂ)) := by
        rw [kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hsp]
      rw [hh2, hs, Matrix.mul_assoc, hX, Matrix.mul_zero]
    have hfin : besideStr M xfer roots conj keep positive d lxfer hpc R xs.length m *
        datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs *
        ((leftMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) = 0 := by
      apply eq_zero_of_submatrix_equiv (Equiv.prodAssoc (Fin k) (strType q (doubledWord xs.length)) B'.Y).symm (Equiv.prodAssoc (Fin k) B.Y (strType q (doubledWord xs.length))).symm
      rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) B.Y (strType q (doubledWord xs.length))).symm,
        ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) (strType q (doubledWord xs.length)) B.Y).symm, kron_assoc_symm_submatrix,
        Matrix.one_kronecker_one]
      exact hzero
    exact datumStrRule_vanish xs e' f m he' hch' hfin

/-- **The transport along a string is unique** at the cut reached (Lemma 15.75 (T2a), *the only map*): two solutions
`n`, `n′` of the rule along a string at the cut `e`, with the cuts reached ending at `f`, agree below `f`. -/
theorem datumStrRule_unique {B B' : PassDatum M xfer roots conj keep positive d lxfer hpc R} (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (g : Matrix (Fin k × B'.Y) (Fin k × B.Y) ℂ) (n n' : B'.Y → B.Y → (Fin k → ℂ))
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : CutChain M xfer roots conj keep positive d lxfer hpc R xs e f)
    (h1 : DatumStrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e)
    (h2 : DatumStrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n' e) :
    ∀ x' x, regAlgProd (frobRegAlg R) (n x' x) f = regAlgProd (frobRegAlg R) (n' x' x) f := by
  have h0 : besideStr M xfer roots conj keep positive d lxfer hpc R xs.length (n - n') *
      datumStringPass M xfer roots conj keep positive d lxfer hpc R B xs *
      ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix B.Y B.Y ℂ)) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) = 0 := by
    unfold DatumStrRule at h1 h2
    rw [besideStr_sub, Matrix.sub_mul, Matrix.sub_mul, ← h1, ← h2, sub_self]
  intro x' x
  have := datumStrRule_vanish M xfer roots conj keep positive d lxfer hpc R xs e f (n - n') he hch h0 x' x
  have hl : ∀ a b : Fin k → ℂ, regAlgProd (frobRegAlg R) (a - b) f =
      regAlgProd (frobRegAlg R) a f - regAlgProd (frobRegAlg R) b f := by
    intro a b; funext i; simp only [regAlgProd, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Pi.sub_apply, Pi.sub_apply, hl, sub_eq_zero] at this
  exact this

end SymPlGH.Paper.Section15Steps
