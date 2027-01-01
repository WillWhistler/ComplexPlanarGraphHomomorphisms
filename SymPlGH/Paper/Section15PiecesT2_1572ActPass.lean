module

public import SymPlGH.Paper.Section15PiecesT2_1572ActPassCore
public import SymPlGH.Paper.Section15PiecesT2_1572PieceLift
public import SymPlGH.Paper.Section15ChartActionNatural
public import SymPlGH.Paper.Section15PiecesChartNatural
public import SymPlGH.Paper.Section15PiecesNumberedCount
public import SymPlGH.Paper.Section15PiecesPartialTraces1572

/-!
# (15.actpass) for the passage of a lift through a piece, and Lemma 15.75 (T2a) through one piece

At the family of Lemma 15.67(a), with the lift `𝖠₀^♮` of `𝖠₀ = 𝔄 ⊗ 𝔄` acting on the doubled wire by the slices
`B_l` of `chartAction` (Lemma 15.71):

* `liftDoubledPass_actPass`: **(15.actpass)** for the passage `R_{X,Vᵛ V}` of a lift through the doubled wire:
  `R (1 ⊗ B_l) = Σ_{l'} (B_{l'} ⊗ 1) R (c_{l' l} ⊗ 1)`, `c_{l' l}` the blocks of the passage `c_{X,𝖠₀}` of the two lifts;
* `cutPiecePass_eq_leftCut_mul`: the passage through the cut piece is `(eG ⊗ 1) R_{X,Vᵛ V}`;
* `passConj`: `Φ = R_{X′,Vᵛ V} (g ⊗ 1) R_{X,Vᵛ V}^*` for a map `g` of the lifts; `passConj_comm_numLeft`,
  `passConj_comm_pieceLiftProj`, `passConj_comm_passedSlice`, `passConj_comm_liftChart`: **`Φ` commutes with the left
  action of `𝒩`, with the piece, and with the action of every element of `𝒩 ⊗ 𝖠₀^♮`** (the proof of Lemma 15.75:
  by (15.actpass) read from the right and the passage of `g` through the lift of `𝖠₀`);
* `cutPiecePass_conj_comm_cutPieceAlgebra`: **`Ψ = R^e_{X′,Y} (g ⊗ 1) (R^e_{X,Y})^*` commutes with every operator of
  the cut piece**, the chart being onto (15.chartonto);
* `lemma_15_75_T2a_onePiece_printed`: **(T2a) through one piece** for every map of the lifts, with
  `lemma_15_75_T2a_onePiece_of_counts` reading (15.chartonto) from the counts of Steps 6 and 8;
* `lemma_15_75_T2a_onePiece_closure`: **(15.tpt)**: the transport, cut by `ẽ`, is `Ψ` closed over the piece from the
  left (`closeLeftBeside`) and divided by `d`.

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece*; (15.actpass), (15.chartonto); Lemma 15.73
(T0c); Lemma 15.71.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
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
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### (15.actpass) for the passage through the doubled wire -/

/-- The block `c_{l' l}` of the passage of a lift through the lift of `𝖠₀`, an operator on the bundle. -/
def crossBlock (B : LiftObj M xfer roots conj keep positive d hpc) (l' l : (ZA).L) : Matrix B.L B.L ℂ :=
  Matrix.of fun b c => bundleCross M xfer roots conj keep positive d B (ZA) (l', b) (c, l)

include lxfer in
/-- **(15.actpass) for the passage of a lift through the doubled wire**: the passage `R = R_{X,Vᵛ V}` of the lift of
`X` commutes with the action of the lift of `𝖠₀` (Lemma 15.73 (T0c)): for every slice `B_l`,
`R (1 ⊗ B_l) = Σ_{l'} (B_{l'} ⊗ 1) R (c_{l' l} ⊗ 1)`, with `c_{l' l}` the blocks of the passage `c_{X,𝖠₀}` of the
two lifts. -/
theorem liftDoubledPass_actPass (B : LiftObj M xfer roots conj keep positive d hpc) (l : (ZA).L) :
    liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B *
        ((1 : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) ⊗ₖ chartSlices M xfer roots conj keep positive d hpc l) =
      ∑ l', (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ chartSlices M xfer roots conj keep positive d hpc l') ⊗ₖ
          (1 : Matrix B.L B.L ℂ)) * liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ crossBlock M xfer roots conj keep positive d hpc B l' l) ⊗ₖ
          (1 : Matrix DW DW ℂ)) := by
  exact liftStrand_actPass _ _ _ (chartAction_natural M xfer roots conj keep positive d hpc lxfer B) l

/-! ### The passage of a map of the lifts through the doubled wire -/

/-- The passage through the cut piece is the cut of the passage through the doubled wire: `R^e_{X,Y} = (eG ⊗ 1) R`. -/
theorem cutPiecePass_eq_leftCut_mul (B : LiftObj M xfer roots conj keep positive d hpc) (x : Cs.X pieceSort)
    (e : Fin k → ℂ) :
    cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e =
      (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ⊗ₖ
        (1 : Matrix B.L B.L ℂ)) * liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B := by
  unfold cutPiecePass piecePass
  rw [liftDoubledPass_mul_liftPieceProj, pieceLiftProj, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  congr 2
  unfold leftCut
  rw [Matrix.mul_assoc, pieceProj_idem]

/-- **The passage of a map `g` of the lifts through the doubled wire**: `Φ = R_{X′,Vᵛ V} (g ⊗ 1) R_{X,Vᵛ V}^*`. -/
def passConj (B B' : LiftObj M xfer roots conj keep positive d hpc) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) :
    Matrix ((Fin k × DW) × B'.L) ((Fin k × DW) × B.L) ℂ :=
  liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B' * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
    (liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B)ᴴ

/-- **`Φ` commutes with the left action of `𝒩`.** -/
theorem passConj_comm_numLeft {B B' : LiftObj M xfer roots conj keep positive d hpc}
    {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hg : ∀ z, g * liftLeft M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeft M xfer roots conj keep positive d lxfer hpc R B' z * g) (z : Fin k → ℂ) :
    passConj M xfer roots conj keep positive d hpc B B' g *
        (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
        passConj M xfer roots conj keep positive d hpc B B' g := by
  have hQ' := liftDoubledPass_leftAct M xfer roots conj keep positive d lxfer hpc R B' z
  have hQi := conjTranspose_intertwine_of_unitary _ (liftDoubledPass_unitary M xfer roots conj keep positive d hpc B)
    _ _ (liftDoubledPass_leftAct M xfer roots conj keep positive d lxfer hpc R B z)
  have hgl : (g ⊗ₖ (1 : Matrix DW DW ℂ)) * liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z =
      liftLeftAct M xfer roots conj keep positive d lxfer hpc R B' z * (g ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    unfold liftLeftAct
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact congrArg (· ⊗ₖ (1 : Matrix DW DW ℂ)) (hg z)
  unfold passConj
  rw [Matrix.mul_assoc, hQi, ← Matrix.mul_assoc, Matrix.mul_assoc (liftDoubledPass M xfer roots conj keep positive d hpc
    (k := k) B'), hgl, ← Matrix.mul_assoc, hQ']
  simp only [Matrix.mul_assoc]

/-- **`Φ` commutes with the piece**: `Φ (G ⊗ 1) = (G ⊗ 1) Φ`, from the passage of the lift through the piece
((15.relrule)) and `g` commuting with the right action of `𝒩`. -/
theorem passConj_comm_pieceLiftProj {B B' : LiftObj M xfer roots conj keep positive d hpc}
    {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hg : ∀ z, g * liftRight M xfer roots conj keep positive d lxfer hpc R B z =
      liftRight M xfer roots conj keep positive d lxfer hpc R B' z * g) (x : Cs.X pieceSort) :
    passConj M xfer roots conj keep positive d hpc B B' g * pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x =
      pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B' x * passConj M xfer roots conj keep positive d hpc B B' g := by
  have hQ' := liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R B' x
  have hQi := conjTranspose_intertwine_of_unitary _ (liftDoubledPass_unitary M xfer roots conj keep positive d hpc B)
    _ _ (liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x)
  have hright : ∀ (B₀ : LiftObj M xfer roots conj keep positive d hpc) (z : Fin k → ℂ),
      liftRight M xfer roots conj keep positive d lxfer hpc R B₀ z =
        (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B₀))ᴴ *
          ((1 : Matrix B₀.L B₀.L ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) *
          R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B₀) := by
    intro B₀ z
    have hP := frobRefPass_productLaw R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B₀)
    have hU := frobRefPass_unit R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B₀)
    have hL := passLeft_of_passMul (frobRegAlg R) _ hP
    have e := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
      _ hL hU z
    rw [liftRight, ← e]
    rfl
  have hcore : (g ⊗ₖ (1 : Matrix DW DW ℂ)) * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x =
      liftPieceProj M xfer roots conj keep positive d lxfer hpc R B' x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    refine kron_one_comm_afterLift _ _ (R.carrierPass_unitary _) (R.carrierPass_unitary _) (rightMulR (frobRegAlg R)) g
      (fun z => by rw [← hright, ← hright]; exact hg z) _ fun Mt hMt => ?_
    rw [eq_leftMulR_of_comm_rightMulR hMt]
    exact numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x _
  unfold passConj
  rw [Matrix.mul_assoc, hQi, ← Matrix.mul_assoc, Matrix.mul_assoc (liftDoubledPass M xfer roots conj keep positive d hpc
    (k := k) B'), hcore, ← Matrix.mul_assoc, hQ']
  simp only [Matrix.mul_assoc]

/-- **`Φ` commutes with the action of `η ⊗ l` of `𝖠₀^♮`** (Lemma 15.75, the proof, the display): for a map `g` of the
lifts passed by the lift of `𝖠₀`, `Φ (T_l ⊗ 1) = (T_l ⊗ 1) Φ`, `T_l` the slice `B_l` passed through the numbering. -/
theorem passConj_comm_passedSlice {B B' : LiftObj M xfer roots conj keep positive d hpc}
    {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hg : liftPass M xfer roots conj keep positive d hpc (k := k) B' (ZA) * (g ⊗ₖ (1 : Matrix (ZA).L (ZA).L ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R
        (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (ZA)) g *
        liftPass M xfer roots conj keep positive d hpc (k := k) B (ZA))
    (l : (ZA).L) :
    passConj M xfer roots conj keep positive d hpc B B' g *
        (passedSlice (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc l) ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (passedSlice (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc l) ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
        passConj M xfer roots conj keep positive d hpc B B' g := by
  have hnat := carrierPass_chart_natural R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (ZA))
    (chartSlices M xfer roots conj keep positive d hpc)
    (chartAction_natural_jointLeg M xfer roots conj keep positive d hpc lxfer)
  have hT := conj_kron_one_eq_zSlice _ _ _ hnat (R.carrierPass_unitary _).1 (R.carrierPass_unitary _).2 l
  rw [passedSlice_apply]
  change passConj M xfer roots conj keep positive d hpc B B' g *
      (((R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ *
        (chartSlices M xfer roots conj keep positive d hpc l ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
    (((R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ *
        (chartSlices M xfer roots conj keep positive d hpc l ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
      passConj M xfer roots conj keep positive d hpc B B' g
  rw [hT]
  exact passConj_comm_zSlice _ _ _ _ _ _ g
    (chartAction_natural M xfer roots conj keep positive d hpc lxfer B)
    (chartAction_natural M xfer roots conj keep positive d hpc lxfer B')
    (bundlePassB_unitary M xfer roots conj keep positive d B [false, true]).1
    (bundlePassB_unitary M xfer roots conj keep positive d B [false, true]).2
    (Corner.bundleCross_unitary M xfer roots conj keep positive d B (ZA) lxfer).2
    (R.carrierPass_unitary _).2 hg l

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem kron_one_mul_kron {A₁ A₂ A₃ T : Type} [Fintype A₂] [Fintype T] [DecidableEq T]
    (X : Matrix A₁ A₂ ℂ) (Y : Matrix A₂ A₃ ℂ) :
    (X * Y) ⊗ₖ (1 : Matrix T T ℂ) = (X ⊗ₖ (1 : Matrix T T ℂ)) * (Y ⊗ₖ (1 : Matrix T T ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **`Φ` commutes with the action of every element of `𝒩 ⊗ 𝖠₀^♮`** on `𝒩 ⊗ Vᵛ V`, for a map `g` of the lifts
(the balanced action `liftChart` of the chart of a piece, Lemma 15.71). -/
theorem passConj_comm_liftChart {B B' : LiftObj M xfer roots conj keep positive d hpc}
    {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ} (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    (a : Fin k × (ZA).L → ℂ) :
    passConj M xfer roots conj keep positive d hpc B B' g *
        (liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc) a ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc) a ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
        passConj M xfer roots conj keep positive d hpc B B' g := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hsingle : ∀ p : Fin k × (ZA).L, passConj M xfer roots conj keep positive d hpc B B' g *
      (liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
        (chartSlices M xfer roots conj keep positive d hpc) (Pi.single p 1) ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
        (chartSlices M xfer roots conj keep positive d hpc) (Pi.single p 1) ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
        passConj M xfer roots conj keep positive d hpc B B' g := by
    rintro ⟨i, j⟩
    rw [liftChart_single (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU _ i j]
    change passConj M xfer roots conj keep positive d hpc B B' g *
        ((numLeft M xfer roots conj keep positive d lxfer hpc R (Pi.single i 1) *
          passedSlice (doubledPass M xfer roots conj keep positive d lxfer hpc R)
            (chartSlices M xfer roots conj keep positive d hpc j)) ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      ((numLeft M xfer roots conj keep positive d lxfer hpc R (Pi.single i 1) *
          passedSlice (doubledPass M xfer roots conj keep positive d lxfer hpc R)
            (chartSlices M xfer roots conj keep positive d hpc j)) ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
        passConj M xfer roots conj keep positive d hpc B B' g
    rw [kron_one_mul_kron, kron_one_mul_kron, ← Matrix.mul_assoc,
      passConj_comm_numLeft M xfer roots conj keep positive d lxfer hpc R hg.2.1, Matrix.mul_assoc,
      passConj_comm_passedSlice M xfer roots conj keep positive d lxfer hpc R (hg.2.2.2 _), ← Matrix.mul_assoc]
  have ha : a = ∑ p, a p • (Pi.single p 1 : Fin k × (ZA).L → ℂ) := by
    ext p
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ha, map_sum]
  simp only [map_smul, finsum_kron, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, hsingle]

/-! ### Lemma 15.75 (T2a) through one piece -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "EE" => leftCut M xfer roots conj keep positive d lxfer hpc R e
  (pieceProj M xfer roots conj keep positive d lxfer hpc R x)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ΦΦ" => passConj M xfer roots conj keep positive d hpc B B' g

/-- **`Ψ` commutes with the operators of the cut piece** (Lemma 15.75, the proof): for a map `g` of the lifts and a
central projection `e`, if the chart is onto the algebra of the cut piece (15.chartonto), then
`Ψ = R^e_{X′,Y} (g ⊗ 1) (R^e_{X,Y})^*` commutes with `a ⊗ 1` for every operator `a` of the cut piece `eY`. -/
theorem cutPiecePass_conj_comm_cutPieceAlgebra (x : Cs.X pieceSort) {B B' : LiftObj M xfer roots conj keep positive d hpc}
    {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ} (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T) :
    ∀ a, a ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) →
      cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e *
          (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
          (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ * (a ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
        (a ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e *
          (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
          (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ) := by
  intro T hT
  have hGh := pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x
  have hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z *
      pieceProj M xfer roots conj keep positive d lxfer hpc R x =
      pieceProj M xfer roots conj keep positive d lxfer hpc R x * numLeft M xfer roots conj keep positive d lxfer hpc R z :=
    fun z => numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hEh := leftCut_herm M xfer roots conj keep positive d lxfer hpc R hGh hGl he
  have hΨ : cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
      (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ =
      (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * ΦΦ * (EE ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
    rw [cutPiecePass_eq_leftCut_mul, cutPiecePass_eq_leftCut_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, hEh, Matrix.conjTranspose_one, passConj]
    simp only [Matrix.mul_assoc]
  have hΦE : ΦΦ * (EE ⊗ₖ (1 : Matrix B.L B.L ℂ)) = (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * ΦΦ := by
    have h1 := passConj_comm_numLeft M xfer roots conj keep positive d lxfer hpc R hg.2.1 e
    have h2 := passConj_comm_pieceLiftProj M xfer roots conj keep positive d lxfer hpc R hg.2.2.1 x
    unfold pieceLiftProj at h2
    calc ΦΦ * (EE ⊗ₖ (1 : Matrix B.L B.L ℂ))
        = ΦΦ * (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
            (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
          rw [leftCut, kron_one_mul_kron, Matrix.mul_assoc]
      _ = (numLeft M xfer roots conj keep positive d lxfer hpc R e ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
            (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * ΦΦ := by
          rw [h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]
      _ = (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * ΦΦ := by
          rw [leftCut, kron_one_mul_kron]
  obtain ⟨a', rfl⟩ := hon T hT
  obtain ⟨hET, hTE, -⟩ := hT
  have hX := passConj_comm_liftChart M xfer roots conj keep positive d lxfer hpc hper R hg a'
  set X := liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
    (chartSlices M xfer roots conj keep positive d hpc) a' with hXdef
  have hΦT : ΦΦ * (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a' ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a' ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * ΦΦ := by
    rw [pieceChartN_eq_liftChart, ← hXdef]
    simp only [kron_one_mul_kron]
    calc ΦΦ * ((EE ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (X ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (EE ⊗ₖ (1 : Matrix B.L B.L ℂ)))
        = ΦΦ * (EE ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (X ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
            (EE ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by simp only [Matrix.mul_assoc]
      _ = (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * (ΦΦ * (X ⊗ₖ (1 : Matrix B.L B.L ℂ))) *
            (EE ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by rw [hΦE]; simp only [Matrix.mul_assoc]
      _ = (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * (X ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
            (ΦΦ * (EE ⊗ₖ (1 : Matrix B.L B.L ℂ))) := by rw [hX]; simp only [Matrix.mul_assoc]
      _ = (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * (X ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) *
            (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * ΦΦ := by rw [hΦE]; simp only [Matrix.mul_assoc]
  rw [hΨ]
  set Tc := pieceChartN M xfer roots conj keep positive d lxfer hpc R e
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a' with hTc
  have h1 : (EE ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (Tc ⊗ₖ (1 : Matrix B.L B.L ℂ)) = Tc ⊗ₖ (1 : Matrix B.L B.L ℂ) := by
    rw [← kron_one_mul_kron, hET]
  have h2 : (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * (Tc ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) = Tc ⊗ₖ (1 : Matrix B'.L B'.L ℂ) := by
    rw [← kron_one_mul_kron, hET]
  have h3 : (Tc ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) = Tc ⊗ₖ (1 : Matrix B'.L B'.L ℂ) := by
    rw [← kron_one_mul_kron, hTE]
  calc (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * ΦΦ * (EE ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (Tc ⊗ₖ (1 : Matrix B.L B.L ℂ))
      = (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * (ΦΦ * (Tc ⊗ₖ (1 : Matrix B.L B.L ℂ))) := by
        rw [Matrix.mul_assoc _ (EE ⊗ₖ (1 : Matrix B.L B.L ℂ)), h1, Matrix.mul_assoc]
    _ = Tc ⊗ₖ (1 : Matrix B'.L B'.L ℂ) * ΦΦ := by
        rw [hΦT, ← Matrix.mul_assoc, h2]
    _ = (Tc ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * ((EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) * ΦΦ *
          (EE ⊗ₖ (1 : Matrix B.L B.L ℂ))) := by
        rw [Matrix.mul_assoc (EE ⊗ₖ (1 : Matrix B'.L B'.L ℂ)), hΦE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, h3]

/-- **Lemma 15.75 (T2a) through one piece** ((15.tpt-rule)): let `e` be a central projection with `eG = Gẽ`, `ẽ` below
the right end projection `sp` of the piece, and let the chart be onto the algebra of the cut piece (15.chartonto).
For every map `g` of the lifts from `X^♮` to `X′^♮` there is a map `n` of left modules with
`R^e_{X′,Y} (g ⊗ 1) = (1 ⊗ n) R^e_{X,Y}` on the cut, and every other such map agrees with it below `ẽ`. -/
theorem lemma_15_75_T2a_onePiece_printed (x : Cs.X pieceSort) {B B' : LiftObj M xfer roots conj keep positive d hpc}
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    {e' : Fin k → ℂ} (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' sp = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T) :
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
        ∀ x' x₀, regAlgProd (frobRegAlg R) (n' x' x₀) e' = regAlgProd (frobRegAlg R) (n x' x₀) e' :=
  lemma_15_75_T2a_onePiece M xfer roots conj keep positive d lxfer hpc R he x g hsp he' he'sp hee
    (cutPiecePass_conj_comm_cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc hper R x hg he hon)

/-- **The chart of a cut piece is onto its algebra** ((15.chartonto), Lemma 15.72(ii)), from the counts: the two
closures of the piece (Step 6) and an injective chart from a space of dimension `d² tr L_e` (Step 8). -/
theorem pieceChartN_onto_of_counts (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) {sp' sp : Fin k → ℂ}
    (hle : regAlgProd (frobRegAlg R) e sp' = e)
    (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    (dd : ℂ)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      dd • leftMulR (frobRegAlg R) sp')
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      dd • leftMulR (frobRegAlg R) sp)
    (hinj : Function.Injective (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (hd : (Module.finrank ℂ (Fin k × (ZA).L → ℂ) : ℂ) = dd ^ 2 * (leftMulR (frobRegAlg R) e).trace) :
    ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T := by
  intro T hT
  have hG : ∀ z, pieceProj M xfer roots conj keep positive d lxfer hpc R x *
      numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * pieceProj M xfer roots conj keep positive d lxfer hpc R x :=
    fun z => pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z
  obtain ⟨-, hon⟩ := numbered_cut_and_onto R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x) e
    (pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x)
    (pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x) hG he.2.1 he.2.2
    (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x e) sp' sp hle hsp.2.1 dd hR hL
    (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    hinj (fun a => pieceChartN_mem_cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R he x hG a) hd
  exact LinearMap.mem_range.mp ((hon T).mpr hT)

/-- **Lemma 15.75 (T2a) through one piece, from the counts of Steps 6 and 8**: `lemma_15_75_T2a_onePiece_printed`
with (15.chartonto) read from the two closures of the piece and an injective chart of the right dimension. -/
theorem lemma_15_75_T2a_onePiece_of_counts (x : Cs.X pieceSort) {B B' : LiftObj M xfer roots conj keep positive d hpc}
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {sp' sp : Fin k → ℂ} (hle : regAlgProd (frobRegAlg R) e sp' = e)
    (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    {e' : Fin k → ℂ} (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' sp = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (dd : ℂ)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      dd • leftMulR (frobRegAlg R) sp')
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      dd • leftMulR (frobRegAlg R) sp)
    (hinj : Function.Injective (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (hd : (Module.finrank ℂ (Fin k × (ZA).L → ℂ) : ℂ) = dd ^ 2 * (leftMulR (frobRegAlg R) e).trace) :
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
        ∀ x' x₀, regAlgProd (frobRegAlg R) (n' x' x₀) e' = regAlgProd (frobRegAlg R) (n x' x₀) e' :=
  lemma_15_75_T2a_onePiece_printed M xfer roots conj keep positive d lxfer hpc hper R x g hg he hsp he' he'sp hee
    (pieceChartN_onto_of_counts M xfer roots conj keep positive d lxfer hpc R x he hle hsp dd hR hL hinj hd)

/-- **The transport through one piece is the closure of `Ψ` over the piece from the left** ((15.tpt)): with the
closure of the piece from the left `d L_{sp}` (Step 6), the map `n` of (T2a) satisfies
`d⁻¹ cl_Y(Ψ) = Σ_{x', x} R_{n_{x' x}} L_{sp} R_{ẽ} ⊗ E_{x' x}`: the transport, cut by `ẽ`, is `Ψ` closed over `Y` from
the left and divided by `d`. -/
theorem lemma_15_75_T2a_onePiece_closure (x : Cs.X pieceSort) {B B' : LiftObj M xfer roots conj keep positive d hpc}
    (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {sp : Fin k → ℂ} (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    {e' : Fin k → ℂ} (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' sp = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = T)
    {dd : ℂ} (hdd : dd ≠ 0)
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      dd • leftMulR (frobRegAlg R) sp) :
    ∃ n : B'.L → B.L → (Fin k → ℂ),
      TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e)
        (g ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) n ∧
      dd⁻¹ • closeLeftBeside (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
          (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
            (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ) =
        ∑ y, ∑ x₀, (rightMulR (frobRegAlg R) (n y x₀) * leftMulR (frobRegAlg R) sp * rightMulR (frobRegAlg R) e') ⊗ₖ
          Matrix.single y x₀ (1 : ℂ) := by
  obtain ⟨n, hn, -⟩ := lemma_15_75_T2a_onePiece_printed M xfer roots conj keep positive d lxfer hpc hper R x g hg he hsp
    he' he'sp hee hon
  refine ⟨n, hn, ?_⟩
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set c := R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hGh := pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x
  have hGi := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  have hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z * G =
      G * numLeft M xfer roots conj keep positive d lxfer hpc R z := fun z =>
    numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hQh := leftCut_herm M xfer roots conj keep positive d lxfer hpc R hGh hGl he
  have hQi := leftCut_idem M xfer roots conj keep positive d lxfer hpc R hGi hGl he
  have hRX := cutPiecePass_mul_conjTranspose M xfer roots conj keep positive d lxfer hpc R he B x
  have hfix := (conjTranspose_mul_cut_fix hQh hQi hRX).2
  -- `Ψ = 1 ⊗ n` on the cut
  have hΨ : cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
      (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ =
      besideR (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e G) n := by
    calc _ = cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
          ((cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ *
            cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e) *
          (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ := by
          have hfix2 : (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ *
              cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e *
              (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ =
              (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)ᴴ := by
            rw [Matrix.mul_assoc, hRX, hfix]
          conv_rhs => rw [Matrix.mul_assoc, hfix2]
      _ = besideR (rightActLin M xfer roots conj keep positive d lxfer hpc R)
            (leftCut M xfer roots conj keep positive d lxfer hpc R e G) n *
          (leftCut M xfer roots conj keep positive d lxfer hpc R e G ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
          unfold TransportRel at hn
          rw [hn, Matrix.mul_assoc, hRX]
      _ = _ := by
          unfold besideR
          simp only [Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [hQi]
  rw [hΨ]
  unfold besideR
  rw [closeLeftBeside_blocks, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [← Matrix.smul_kronecker]
  congr 1
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hcon : ∀ z, c * numRight M xfer roots conj keep positive d lxfer hpc R z =
      ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) * c := by
    intro z
    rw [numRight_eq_passConj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.2, Matrix.one_mul]
  have hconH : ∀ z, numRight M xfer roots conj keep positive d lxfer hpc R z * cᴴ =
      cᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) := by
    intro z
    rw [numRight_eq_passConj, Matrix.mul_assoc, Matrix.mul_assoc, hc.2, Matrix.mul_one]
  change dd⁻¹ • SymPlGH.Evaluation.Odd.Codes.ptrL
      (c * (numRight M xfer roots conj keep positive d lxfer hpc R (n y x₀) *
        leftCut M xfer roots conj keep positive d lxfer hpc R e G) * cᴴ) = _
  rw [hee, rightCut]
  have e1 : c * (numRight M xfer roots conj keep positive d lxfer hpc R (n y x₀) *
      (G * numRight M xfer roots conj keep positive d lxfer hpc R e')) * cᴴ =
      ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) (n y x₀)) * (c * G * cᴴ) *
        ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) e') := by
    rw [← Matrix.mul_assoc, hcon, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hconH]
    simp only [Matrix.mul_assoc]
  rw [e1, codes_ptrL_mul_one_kron, codes_ptrL_one_kron_mul, hL, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hdd, one_smul]

end SymPlGH.Paper.Section15Steps
