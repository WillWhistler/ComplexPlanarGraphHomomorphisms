module

public import SymPlGH.Paper.Section15PiecesT2_1572Piece
public import SymPlGH.Paper.Section15PiecesPassages1572

/-!
# Lemma 15.75 (T2a) through one piece, at the passage of a lift through a piece

For a piece `Y` (the range of `G = Θ_x`), a cut `e` with `eG = Gẽ`, and lifts `X^♮ = 𝒩 ⊗ X̲`, `X′^♮`, the passage of the
lift through the cut piece is `R^e_{X,Y} = (eG ⊗ 1) R_{X,Y}` (`cutPiecePass`), a partial isometry onto `eY ⊗_𝒩 X^♮`.

* `cutPiecePass_mul_conjTranspose`: `R^e (R^e)^* = eG ⊗ 1`.
* `lemma_15_75_T2a_onePiece`: **(T2a) through one piece** (15.tpt-rule): for a map `g` from `X^♮` to `X′^♮` such that
  `Ψ = R^e_{X′,Y} (g ⊗ 1) (R^e_{X,Y})^*` commutes with the operators of the cut piece, there is a map `n` of left modules
  with `R^e_{X′,Y} (g ⊗ 1) = (1 ⊗ n) R^e_{X,Y}` on the cut, and it is unique below `ẽ`.

Paper: Lemma 15.75 (T2a); the proof, *the transport through one piece*; Lemma 15.73 (T0a).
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

/-- **The passage of a lift through a cut piece**: `R^e_{X,Y} = (eG ⊗ 1) R_{X,Y}`, from `X^♮ ⊗_𝒩 Y` onto
`eY ⊗_𝒩 X^♮`. -/
def cutPiecePass (B : LiftObj M xfer roots conj keep positive d hpc) (x : Cs.X pieceSort) (e : Fin k → ℂ) :
    Matrix ((Fin k × strType q [false, true]) × B.L) ((Fin k × B.L) × strType q [false, true]) ℂ :=
  (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ⊗ₖ
    (1 : Matrix B.L B.L ℂ)) * piecePass M xfer roots conj keep positive d lxfer hpc R B x

variable {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- A partial isometry onto `G ⊗ 1`, cut by a projection `Q ≤ G`, is a partial isometry onto `Q ⊗ 1`. -/
theorem kron_cut_partialIso {V X Z : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype Z]
    {Q G : Matrix V V ℂ} {Pm : Matrix (V × X) Z ℂ} (hQh : Qᴴ = Q) (hQi : Q * Q = Q) (hQG : Q * G = Q)
    (hP : Pm * Pmᴴ = G ⊗ₖ (1 : Matrix X X ℂ)) :
    ((Q ⊗ₖ (1 : Matrix X X ℂ)) * Pm) * ((Q ⊗ₖ (1 : Matrix X X ℂ)) * Pm)ᴴ = Q ⊗ₖ (1 : Matrix X X ℂ) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hQh, Matrix.conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc Pm, hP, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    ← Matrix.mul_assoc, hQG, hQi]

include he in
/-- **The passage through a cut piece is a partial isometry onto the cut**: `R^e (R^e)^* = eG ⊗ 1`. -/
theorem cutPiecePass_mul_conjTranspose (B : LiftObj M xfer roots conj keep positive d hpc) (x : Cs.X pieceSort) :
    cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e *
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ⊗ₖ
        (1 : Matrix B.L B.L ℂ) := by
  have hGh := pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x
  have hGi := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  have hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z * pieceProj M xfer roots conj keep positive d lxfer hpc R x =
      pieceProj M xfer roots conj keep positive d lxfer hpc R x * numLeft M xfer roots conj keep positive d lxfer hpc R z := fun z =>
    numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hQG : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) *
      pieceProj M xfer roots conj keep positive d lxfer hpc R x =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := by
    unfold leftCut; rw [Matrix.mul_assoc, hGi]
  have hU : piecePass M xfer roots conj keep positive d lxfer hpc R B x * (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ =
      pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix B.L B.L ℂ) :=
    (piecePass_unitary M xfer roots conj keep positive d lxfer hpc R B x).2
  exact kron_cut_partialIso (leftCut_herm M xfer roots conj keep positive d lxfer hpc R hGh hGl he)
    (leftCut_idem M xfer roots conj keep positive d lxfer hpc R hGi hGl he) hQG hU

include he in
/-- **(T2a) through one piece** (Lemma 15.75, the proof, (15.tpt-rule)): let `eG = Gẽ` with `ẽ` below the right end
projection `sp` of the piece, and let `g` from `X^♮` to `X′^♮` be such that `Ψ = R^e_{X′,Y} (g ⊗ 1) (R^e_{X,Y})^*`
commutes with every operator of the cut piece (`a ⊗ 1`, `a ∈ 𝒜(eY)`). Then there is a map `n` of left modules with
`R^e_{X′,Y} (g ⊗ 1) = (1 ⊗ n) R^e_{X,Y}` on the cut `(R^e_{X,Y})^* R^e_{X,Y}`, and every other such map agrees with it
below `ẽ`. -/
theorem lemma_15_75_T2a_onePiece (x : Cs.X pieceSort) {B B' : LiftObj M xfer roots conj keep positive d hpc}
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    {e' : Fin k → ℂ} (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' sp = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (hΨ : ∀ a, a ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) →
      cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e *
          (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
          (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ * (a ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
        (a ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e *
          (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
          (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ)) :
    ∃ n : B'.L → B.L → (Fin k → ℂ),
      TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e)
        (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) n ∧
      ∀ n' : B'.L → B.L → (Fin k → ℂ),
        TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
          (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
          (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)
          (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e)
          (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) n' →
        ∀ x' x₀, regAlgProd (frobRegAlg R) (n' x' x₀) e' = regAlgProd (frobRegAlg R) (n x' x₀) e' := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  have hGh := pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x
  have hGi := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  have hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z * G =
      G * numLeft M xfer roots conj keep positive d lxfer hpc R z := fun z =>
    numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G := fun z =>
    pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z
  have h := rightActLaws_leftCut M xfer roots conj keep positive d lxfer hpc R hGh hGi hGl hGr he
  have hRX := cutPiecePass_mul_conjTranspose M xfer roots conj keep positive d lxfer hpc R he B x
  have hRX' := cutPiecePass_mul_conjTranspose M xfer roots conj keep positive d lxfer hpc R he B' x
  have hfix' := (conjTranspose_mul_cut_fix h.Qstar h.Qidem hRX').1
  have hfix := (conjTranspose_mul_cut_fix h.Qstar h.Qidem hRX).2
  obtain ⟨n, hn⟩ := eq_besideR_of_comm h
    (Ψ := cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e *
      (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
      (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ)
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hfix'])
    (by rw [Matrix.mul_assoc, hfix])
    (fun a ha hca => hΨ a ⟨by rw [← ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.Qidem],
      by rw [← ha, Matrix.mul_assoc, h.Qidem], fun z => hca z⟩)
  have hT : TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
      (leftCut M xfer roots conj keep positive d lxfer hpc R e G)
      (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)
      (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e)
      (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) n := by
    unfold TransportRel
    rw [← hn, ← Matrix.mul_assoc]
  refine ⟨n, hT, fun n' hT' x' x₀ => ?_⟩
  exact transport_onePiece_unique M xfer roots conj keep positive d lxfer hpc R hGh hGi hGl hGr he hRX hsp he' he'sp hee
    hT' hT x' x₀

end SymPlGH.Paper.Section15Steps
