module

public import SymPlGH.Paper.Section15PiecesT2_1572TpLift
public import SymPlGH.Paper.Section15PiecesT2_1572Along

/-!
# Lemma 15.75 (T2a): the transport through one piece read from the closure

At the family of Lemma 15.67(a), for a map `g` of the lifts, a cut `e` with `eG = Gẽ`, `ẽ` below the right end
projection `sp`, the chart of the cut piece onto its algebra and the closure of the piece from the left `d L_{sp}`:

* `isLiftMap_smul`: nonzero multiples of maps of the lifts are maps of the lifts;
* `cutPsi_eq_numRight_mul`: `Ψ` cut by `e` is `(R_ẽ ⊗ 1) Ψ` on the doubled wire;
* `onePiece_transportRel_of_transport`: **the rule through one piece has the solution `d⁻¹ tp_Y(g)`**.

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece*, (15.tpt), (15.tpt-rule).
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

variable {B B' : LiftObj M xfer roots conj keep positive d hpc}

theorem sliceBlock_sum_single {V X X' : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype X']
    [DecidableEq X'] (Ab : X' → X → Matrix V V ℂ) (y : X') (x : X) :
    sliceBlock (∑ y', ∑ x', Ab y' x' ⊗ₖ Matrix.single y' x' (1 : ℂ)) y x = Ab y x := by
  ext v w
  simp only [sliceBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem tpRightMulR_smul (a : ℂ) (z : Fin k → ℂ) :
    rightMulR (frobRegAlg R) (a • z) = a • rightMulR (frobRegAlg R) z := by
  ext i j
  simp only [rightMulR, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tpRightMulMat_smul {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (a : ℂ)
    (n : X' → X → (Fin k → ℂ)) :
    rightMulMat (frobRegAlg R) (fun y x => a • n y x) = a • rightMulMat (frobRegAlg R) n := by
  unfold rightMulMat
  simp only [tpRightMulR_smul, Matrix.smul_kronecker, Finset.smul_sum]

/-- **Nonzero multiples of maps of the lifts are maps of the lifts.** -/
theorem isLiftMap_smul {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) {a : ℂ} (ha : a ≠ 0) :
    IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (a • g) := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨?_, fun z => ?_, fun z => ?_, fun Z => ?_⟩
  · rcases h1 with h | h
    · left; rw [h, smul_zero]
    · right; exact liftNumberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R h ha
  · rw [Matrix.smul_mul, Matrix.mul_smul, h2]
  · rw [Matrix.smul_mul, Matrix.mul_smul, h3]
  · have e1 : (a • g) ⊗ₖ (1 : Matrix Z.L Z.L ℂ) = a • (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) := Matrix.smul_kronecker _ _ _
    have e2 : carriedPast M xfer roots conj keep positive d lxfer hpc R
        (bundleJointCarrier lxfer Wc Z) (a • g) =
        a • carriedPast M xfer roots conj keep positive d lxfer hpc R (bundleJointCarrier lxfer Wc Z) g := by
      unfold carriedPast
      rw [Matrix.kronecker_smul]
      ext p r
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2, Matrix.mul_smul, h4, Matrix.smul_mul]

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" x:max => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- `Ψ` cut by `e` is `(R_ẽ ⊗ 1) Ψ` on the doubled wire, for `eG = Gẽ`. -/
theorem cutPsi_eq_numRight_mul (x : Cs.X pieceSort) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hgl : ∀ z, g * liftLeft M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B' z * g)
    {e e' : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (GG x)) :
    cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ =
      (numRight M xfer roots conj keep positive d lxfer hpc R e' ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
        piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g := by
  set NL := numLeft M xfer roots conj keep positive d lxfer hpc R e
  set NR := numRight M xfer roots conj keep positive d lxfer hpc R e'
  have kk : ∀ (T : Type) [Fintype T] [DecidableEq T] (F₁ F₂ : Matrix (Fin k × DW) (Fin k × DW) ℂ),
      (F₁ ⊗ₖ (1 : Matrix T T ℂ)) * (F₂ ⊗ₖ (1 : Matrix T T ℂ)) = (F₁ * F₂) ⊗ₖ (1 : Matrix T T ℂ) := by
    intro T _ _ F₁ F₂
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hcp : ∀ Bx : LiftObj M xfer roots conj keep positive d hpc,
      cutPiecePass M xfer roots conj keep positive d lxfer hpc R Bx x e =
        (NL ⊗ₖ (1 : Matrix Bx.L Bx.L ℂ)) * piecePass M xfer roots conj keep positive d lxfer hpc R Bx x := by
    intro Bx
    rw [cutPiecePass_eq_leftCut_mul, show leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x) =
      NL * GG x from rfl, ← kk, Matrix.mul_assoc]
    congr 1
    unfold piecePass
    rw [liftDoubledPass_mul_liftPieceProj]
    rfl
  have hNLh : (NL ⊗ₖ (1 : Matrix B.L B.L ℂ))ᴴ = NL ⊗ₖ (1 : Matrix B.L B.L ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      numLeft_conjTranspose_of M xfer roots conj keep positive d lxfer hpc R he]
  have hNLi : NL * NL = NL := by
    simp only [NL, numLeft]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he.2.1]
  have hG : (GG x ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g =
      piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g := by
    unfold piecePsi
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show (GG x ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) = pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B' x from rfl,
      (piecePass_ranges M xfer roots conj keep positive d lxfer hpc R B' x).1]
  have hc := piecePsi_comm_numLeft M xfer roots conj keep positive d lxfer hpc R x g hgl e
  rw [hcp B', hcp B, Matrix.conjTranspose_mul, hNLh]
  calc NL ⊗ₖ (1 : Matrix B'.L B'.L ℂ) * piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
        (g ⊗ₖ (1 : Matrix DW DW ℂ)) * ((piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ *
          (NL ⊗ₖ (1 : Matrix B.L B.L ℂ)))
      = (NL ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * (piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g *
          (NL ⊗ₖ (1 : Matrix B.L B.L ℂ))) := by unfold piecePsi; simp only [Matrix.mul_assoc]
    _ = ((NL * NL) ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g := by
        rw [← hc, ← Matrix.mul_assoc, kk]
    _ = ((NL * GG x) ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g := by
        rw [hNLi, ← kk, Matrix.mul_assoc, hG]
    _ = ((NR * GG x) ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g := by
        rw [show NL * GG x = leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x) from rfl, hee]
        unfold rightCut
        rw [pieceProj_numRight_comm]
    _ = _ := by rw [← kk, Matrix.mul_assoc, hG]

theorem kron_one_assoc_submatrix {S N X : Type} [Fintype S] [DecidableEq S] [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] (A : Matrix N N ℂ) :
    ((1 : Matrix S S ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix X X ℂ) =
      ((1 : Matrix S S ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix X X ℂ))).submatrix (Equiv.prodAssoc S N X) (Equiv.prodAssoc S N X) := by
  ext ⟨⟨s, n⟩, x⟩ ⟨⟨s', n'⟩, x'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply]
  ring

/-- The closure of `(R_ẽ ⊗ 1) Ψ` is `(R_ẽ ⊗ 1)` after the closure of `Ψ`. -/
theorem closeLeftBeside_numRight_mul {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (w : Fin k → ℂ) (Ξ : Matrix ((Fin k × DW) × X') ((Fin k × DW) × X) ℂ) :
    closeLeftBeside (R.carrierPass V₀) ((numRight M xfer roots conj keep positive d lxfer hpc R w ⊗ₖ
        (1 : Matrix X' X' ℂ)) * Ξ) =
      (rightMulR (frobRegAlg R) w ⊗ₖ (1 : Matrix X' X' ℂ)) * closeLeftBeside (R.carrierPass V₀) Ξ := by
  have h := closeLeftBeside_after_mul (R.carrierPass V₀) (R.carrierPass_unitary V₀).2 Ξ
    (rightMulR (frobRegAlg R) w ⊗ₖ (1 : Matrix X' X' ℂ))
  rw [← h, numRight_eq_passConj, ← kron_one_assoc_submatrix]
  congr 1
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **The rule through one piece has a solution read from the transport**: with the closure of the piece from the
left `d L_{sp}`, `d ≠ 0`, the multiple `d⁻¹ tp_Y(g)` of the transport is the right multiplication by a solution of the
rule through the piece, cut by `e`; it is a map of the lifts when the transport is one. -/
theorem onePiece_transportRel_of_transport (x : Cs.X pieceSort) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    {e e' : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (GG x))
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e (GG x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e (GG x) a = T)
    {dd : ℂ} (hdd : dd ≠ 0)
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass V₀ * GG x * (R.carrierPass V₀)ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)))
    (hT : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (pieceTransport M xfer roots conj keep positive d lxfer hpc R B B' x g)) :
    ∃ n : B'.L → B.L → (Fin k → ℂ),
      TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x))
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e)
        (g ⊗ₖ (1 : Matrix DW DW ℂ)) n ∧
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (rightMulMat (frobRegAlg R) n) := by
  set sp := rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)
  have hsp := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)
  obtain ⟨n, hn, hcl⟩ := lemma_15_75_T2a_onePiece_closure M xfer roots conj keep positive d lxfer hpc hper R x g hg he
    hsp he' he'sp hee hon hdd hL
  set T := pieceTransport M xfer roots conj keep positive d lxfer hpc R B B' x g
  have hgeq := eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R) T hT.2.1
  set m : B'.L → B.L → (Fin k → ℂ) := fun y x₀ => sliceBlock T y x₀ *ᵥ (frobRegAlg R).unit
  rw [cutPsi_eq_numRight_mul M xfer roots conj keep positive d lxfer hpc R x g hg.2.1 he hee,
    closeLeftBeside_numRight_mul] at hcl
  change dd⁻¹ • ((rightMulR (frobRegAlg R) e' ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * T) = _ at hcl
  have hblk : ∀ y x₀, dd⁻¹ • (rightMulR (frobRegAlg R) e' * rightMulR (frobRegAlg R) (m y x₀)) =
      rightMulR (frobRegAlg R) (n y x₀) * leftMulR (frobRegAlg R) sp * rightMulR (frobRegAlg R) e' := by
    intro y x₀
    have h := congrArg (fun Ψ => sliceBlock Ψ y x₀) hcl
    simp only at h
    rw [sliceBlock_sum_single] at h
    rw [← h]
    ext v w
    rw [hgeq]
    simp only [sliceBlock, Matrix.of_apply, Matrix.smul_apply]
    congr 1
    have h2 := sliceBlock_kron_mul (rightMulR (frobRegAlg R) e') (rightMulMat (frobRegAlg R) m) y x₀
    unfold rightMulMat at h2
    rw [sliceBlock_sum_single] at h2
    exact (congrFun (congrFun h2 v) w).symm
  have hA := frobRegAlg_assoc R
  have hR : ∀ y x₀, rightMulR (frobRegAlg R) (dd⁻¹ • m y x₀) * rightMulR (frobRegAlg R) e' =
      rightMulR (frobRegAlg R) (n y x₀) * rightMulR (frobRegAlg R) e' := by
    intro y x₀
    have hc : rightMulR (frobRegAlg R) (m y x₀) * rightMulR (frobRegAlg R) e' =
        rightMulR (frobRegAlg R) e' * rightMulR (frobRegAlg R) (m y x₀) := by
      rw [← he'.1, StepsBimoduleMaps.leftMulR_mul_rightMulR _ hA]
    rw [tpRightMulR_smul, Matrix.smul_mul, hc, hblk, hsp.1.1, Matrix.mul_assoc,
      ← rightMulR_regAlgProd _ hA, he'sp]
  have key : ∀ a, numRight M xfer roots conj keep positive d lxfer hpc R a *
      leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x) =
      GG x * (R.carrierPass V₀)ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ (rightMulR (frobRegAlg R) a *
        rightMulR (frobRegAlg R) e')) * R.carrierPass V₀ := by
    intro a
    rw [hee]
    unfold rightCut
    rw [← Matrix.mul_assoc, ← pieceProj_numRight_comm, Matrix.mul_assoc, ← numRight_prod, numRight_eq_passConj,
      rightMulR_regAlgProd _ hA]
    simp only [Matrix.mul_assoc]
  refine ⟨fun y x₀ => dd⁻¹ • m y x₀, ?_, ?_⟩
  · unfold TransportRel at hn ⊢
    rw [hn]
    congr 1
    unfold besideR
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x₀ _ => ?_
    congr 1
    change numRight M xfer roots conj keep positive d lxfer hpc R (n y x₀) *
        leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x) =
      numRight M xfer roots conj keep positive d lxfer hpc R (dd⁻¹ • m y x₀) *
        leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x)
    rw [key, key, hR]
  · rw [tpRightMulMat_smul, ← hgeq]
    exact isLiftMap_smul M xfer roots conj keep positive d lxfer hpc hper R hT (inv_ne_zero hdd)

end SymPlGH.Paper.Section15Steps
