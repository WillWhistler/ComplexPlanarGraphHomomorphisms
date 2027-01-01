module

public import SymPlGH.Paper.Section15PiecesChartSignedClosurePoints
public import SymPlGH.Paper.Section15PiecesChartDualCounit
public import SymPlGH.Paper.Section15PiecesChartSignedPoint
public import SymPlGH.Paper.Section15Lemma1572ClauseOne
public import SymPlGH.Paper.Section15PiecesChartPiece1572
public import SymPlGH.Paper.Section15PiecesChartLeft
public import SymPlGH.Paper.Section15PiecesChartRight
public import SymPlGH.Paper.Section15Lemma1572ClauseFourPrinted
public import SymPlGH.Paper.Section15Lemma1572Printed
public import SymPlGH.Paper.Section15Lemma1570Printed
public import SymPlGH.Paper.Section15PiecesProjRealisable
public import SymPlGH.Paper.Section15PiecesEndRealisable
public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15Lemma1572ClauseOneLeft
public import SymPlGH.Paper.Section15PiecesMirror
public import SymPlGH.Paper.Section15PiecesPtrLeftCell

/-!
# The closure of the chart of a point is a scalar on the cut (Lemma 15.72(ii))

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, at a central projection `e`, for a point `a` of the
calculus at `e` (its column `n ↦ n a` a map of the lifts from the unit, cut by `e`):

* `calcPoint_leftMul_eq_rightAct`: **on a point the two actions of `𝒩` agree**: `(L_z ⊗ 1) a` is `a` acted on by
  `z` from the right through the passage of `𝒩` through the lift of `𝖠₀`;
* `liftChart_calcPoint_comm_numLeft`: the balanced action of a point commutes with the left action of `𝒩` on the
  doubled wire;
* `pieceChartN_calcPoint_comm_numLeft`, `ptrR_pieceChartN_calcPoint_comm_leftMulR`: so do its chart on the cut piece and
  the closure of that chart from the right, on `𝒩`;
* `ptrR_pieceChartN_scalar_of_closedDiagrams`: **a closure of a chart commuting with the two actions of `𝒩` and with
  the passages of `𝒩` through the lifts is a scalar on a cut whose closed diagrams are scalars.**

Paper: Lemma 15.72(ii), the paragraph *closures are traces* (the closure of `ch(a)` is `τ(a) e` when `a` is a map of
the lifts from the unit); Lemma 15.72(iii) (the closed diagrams of the lifts are scalars on the cuts); Lemma 15.71.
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

/-- **A coefficient whose two actions agree on the basis** (in the entries): `(L_z ⊗ 1) a = ρ(z) a`, `ρ` the right
action through a passage `Q`. -/
theorem leftMul_mulVec_eq_numberedRightAct_of {Λ H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype H] [DecidableEq H]
    (A : RegAlgebra Λ ℂ) (Q : RefPassage Λ H ℂ) (a : Λ × H → ℂ) (z : Λ → ℂ)
    (hp : ∀ (n x : Λ) (t : H), ∑ i₁ : Λ, ∑ h : H, ∑ r : Λ, a (i₁, h) * Q.cinv (r, t) (h, n) * A.mul x (i₁, r) =
      ∑ β, A.mul x (n, β) * a (β, t)) :
    (leftMulR A z ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ a = SymPlGH.Paper.numberedRightAct A Q z *ᵥ a := by
  funext ⟨x, t⟩
  have hL : ((leftMulR A z ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ a) (x, t) = ∑ n, z n * ∑ β, A.mul x (n, β) * a (β, t) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, leftMulR, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hR : (SymPlGH.Paper.numberedRightAct A Q z *ᵥ a) (x, t) =
      ∑ n, z n * ∑ i₁ : Λ, ∑ h : H, ∑ r : Λ, a (i₁, h) * Q.cinv (r, t) (h, n) * A.mul x (i₁, r) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, SymPlGH.Paper.numberedRightAct, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR]
  exact Finset.sum_congr rfl fun n _ => by rw [hp n x t]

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "X₀" => liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R) B₀

include hper in
/-- **On a point the two actions of `𝒩` agree**: for `a` with its column a map of the calculus at `e`,
`(L_z ⊗ 1) a = ρ(z) a`, `ρ` the right action of `𝒩` on `𝒩 ⊗ 𝖠₀^♮` through the passage of `𝒩` through the lift. -/
theorem calcPoint_leftMul_eq_rightAct (a : Fin k × (Z₀).L → ℂ)
    (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) (z : Fin k → ℂ) :
    (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ)) *ᵥ a =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) z *ᵥ a :=
  leftMul_mulVec_eq_numberedRightAct_of _ _ a z
    (point_right_eq_left M xfer roots conj keep positive d lxfer hpc R (Z₀) a
      (fun w => cutLiftCalc_map_comm_wordRight M xfer roots conj keep positive d lxfer hpc R hper hpt w))

include hper in
/-- **The balanced action of a point commutes with the left action of `𝒩`** on the doubled wire. -/
theorem liftChart_calcPoint_comm_numLeft (a : Fin k × (Z₀).L → ℂ)
    (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) (z : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R z * X₀ a =
      X₀ a * numLeft M xfer roots conj keep positive d lxfer hpc R z := by
  have hP := frobRefPass_productLaw R (V₀)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  have hU := frobRefPass_unit R (V₀)
  have hnat := carrierPass_chart_natural R (V₀) (U₀) B₀
    (chartSlices_natural M xfer roots conj keep positive d lxfer hpc)
  unfold numLeft
  rw [← liftChart_left (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU B₀ z a,
    calcPoint_leftMul_eq_rightAct M xfer roots conj keep positive d lxfer hpc hper R a hpt z]
  exact liftChart_right (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU
    (frobRefPass R (U₀)) B₀ hnat z a

include hper in
/-- **The chart of a point on the cut piece commutes with the left action of `𝒩`.** -/
theorem pieceChartN_calcPoint_comm_numLeft (hcen : RegAlgCentral (frobRegAlg R) e) (x : Cs.X pieceSort)
    (a : Fin k × (Z₀).L → ℂ) (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a)
    (z : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R z *
        pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a =
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a *
        numLeft M xfer roots conj keep positive d lxfer hpc R z := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set Nz := numLeft M xfer roots conj keep positive d lxfer hpc R z
  have hQ : Nz * leftCut M xfer roots conj keep positive d lxfer hpc R e G =
      leftCut M xfer roots conj keep positive d lxfer hpc R e G * Nz := by
    unfold leftCut
    have he : Nz * numLeft M xfer roots conj keep positive d lxfer hpc R e =
        numLeft M xfer roots conj keep positive d lxfer hpc R e * Nz := by
      simp only [Nz, numLeft, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        leftMulR_comm_of_central (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) hcen]
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z,
      Matrix.mul_assoc]
  have hX := liftChart_calcPoint_comm_numLeft M xfer roots conj keep positive d lxfer hpc hper R a hpt z
  rw [pieceChartN_eq_liftChart, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.mul_assoc _ Nz, hX,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ Nz, hQ, ← Matrix.mul_assoc]

include hper in
/-- **The closure from the right of the chart of a point commutes with the left multiplications of `𝒩`.** -/
theorem ptrR_pieceChartN_calcPoint_comm_leftMulR (hcen : RegAlgCentral (frobRegAlg R) e) (x : Cs.X pieceSort)
    (a : Fin k × (Z₀).L → ℂ) (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a)
    (z : Fin k → ℂ) :
    Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) * leftMulR (frobRegAlg R) z =
      leftMulR (frobRegAlg R) z * Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) := by
  have h := pieceChartN_calcPoint_comm_numLeft M xfer roots conj keep positive d lxfer hpc hper R hcen x a hpt z
  unfold numLeft at h
  rw [← ptrR_kron_one_mul', ← ptrR_mul_kron_one', h]

/-- **A closure of a chart commuting with the two actions and the passages is a scalar on a cut** (Lemma 15.72(ii),
(iii)): if the closed diagrams of the lifts are scalars on `e`, the closure from the right of the chart of a cut
piece, when it commutes with the two multiplications of `𝒩` and with the passages of `𝒩` through the numbered bundles
of the parts of grade zero of the two-letter strings, is `c L_e`. -/
theorem ptrR_pieceChartN_scalar_of_closedDiagrams (hee : regAlgProd (frobRegAlg R) e e = e)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e)
    (G : Matrix (Fin k × DW) (Fin k × DW) ℂ) (a : Fin k × (Z₀).L → ℂ)
    (hTL : ∀ z, Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a) * leftMulR (frobRegAlg R) z =
      leftMulR (frobRegAlg R) z * Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a))
    (hTR : ∀ z, Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a) * rightMulR (frobRegAlg R) z =
      rightMulR (frobRegAlg R) z * Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a))
    (hTn : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
      MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
        (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
        (Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a))) :
    ∃ c : ℂ, Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a) =
      c • leftMulR (frobRegAlg R) e := by
  set T := Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a) with hT
  obtain ⟨c, hc⟩ := hdiag T hTL hTR hTn
  have hT' : T = leftMulR (frobRegAlg R) e * Codes.ptrR (G *
      liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R) B₀ a *
        leftCut M xfer roots conj keep positive d lxfer hpc R e G) := by
    rw [hT, pieceChartN_eq_liftChart, ← ptrR_kron_one_mul']
    conv_lhs => rw [leftCut, numLeft]
    simp only [Matrix.mul_assoc]
    rfl
  have hTe : leftMulR (frobRegAlg R) e * T = T := by
    conv_lhs => rw [hT', ← Matrix.mul_assoc, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hee]
    exact hT'.symm
  refine ⟨c, ?_⟩
  have h1 := (eq_leftMulR_of_comm (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) hTL hTR).1
  have h2 : T *ᵥ (frobRegAlg R).unit = regAlgProd (frobRegAlg R) e (T *ᵥ (frobRegAlg R).unit) := by
    rw [regAlgProd_eq_leftMulR, Matrix.mulVec_mulVec, hTe]
  rw [h1, h2, hc, leftMulR_smul']

/-- **The closure from the right of an operator commuting with the right action is right linear**: the partial trace
over the doubled wire of an operator on `𝒩 ⊗ Vᵛ V` commuting with the right action of `𝒩` through the passage commutes
with the right multiplications of `𝒩` (the passage carries the cups of the doubled wire across). -/
theorem ptrR_comm_rightMulR_of_numRight (X : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hX : ∀ v, X * numRight M xfer roots conj keep positive d lxfer hpc R v =
      numRight M xfer roots conj keep positive d lxfer hpc R v * X) (w : Fin k → ℂ) :
    Codes.ptrR X * rightMulR (frobRegAlg R) w = rightMulR (frobRegAlg R) w * Codes.ptrR X := by
  have hP : ∀ a, X * rightActM (Cs.compMul R.ι) (R.carrierPass (V₀))ᴴ (Pi.single a 1) =
      rightActM (Cs.compMul R.ι) (R.carrierPass (V₀))ᴴ (Pi.single a 1) * X := fun a => by
    rw [rightActM_single (Cs.compMul R.ι) (R.carrierPass_unitary (V₀)).1 (R.carrierPass_unitary (V₀)).2
      (fun y' v x' y'' y => R.carrierPass_mul (V₀) y' v x' y y'')]
    have hb : basisRightAct (Cs.compMul R.ι) (R.carrierPass (V₀)) a =
        numRight M xfer roots conj keep positive d lxfer hpc R (Pi.single a 1) := by
      rw [numRight_eq_carrierConj, ← rightMulM_eq_rightMulR, rightMulM_single]
      rfl
    rw [hb]
    exact hX _
  exact ptrOpen_comm_rightMulM (Cs.compMul R.ι) (R.carrierPass (V₀)) (R.carrierPass_unitary (V₀)).1
    (frameSwap_carrierPass_unitary R _ dwLegSwap (doubledCarrier_mateOf M xfer roots conj keep positive d lxfer hpc)) X hP w

/-- **The closure from the right of the chart of a cut piece commutes with the right multiplications of `𝒩`.** -/
theorem ptrR_pieceChartN_comm_rightMulR (x : Cs.X pieceSort) (a : Fin k × (Z₀).L → ℂ) (w : Fin k → ℂ) :
    Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) * rightMulR (frobRegAlg R) w =
      rightMulR (frobRegAlg R) w * Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) :=
  ptrR_comm_rightMulR_of_numRight M xfer roots conj keep positive d lxfer hpc R _
    (pieceChartN_rightLinear M xfer roots conj keep positive d lxfer hpc R e
      (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) a) w

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

/-- **The closure of the cut piece as a map of the lifts, read as the trace** (Lemma 15.72(ii), *closures are traces*;
the last conjunct of `CutPieceSignedReading`): at a central projection `e` whose closed diagrams are scalars, with the
signed image `J` of the domain, the unit of `A` read as `c J^* ω(u)` and a chart `Φ` in which the scalar closures of the
points are read as the traces `c tr Φ⁻¹`, if the closure of the chart of every point of the domain is passed by the lifts of the
parts of grade zero of the two-letter strings, there is a map `κ` of the lifts from `𝖠₀` to the unit, cut by `e` a map
of the calculus, equal on the points to the closure of their charts, whose reading through `J` is `c tr Φ⁻¹`. -/
theorem cutPieceClosure_exists_of_passages (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e)
    (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ)
    {A : SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra} (J : Matrix (K.S [Z₀]) (Fin A.N) ℂ) (h1 : Jᴴ * J = 1)
    (h2 : J * Jᴴ = K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix sZ sZ))
    {c : ℂ} (hu : A.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc)) s t))
    {p q' : ℕ} (Φ : PQChart A p q')
    (h6 : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c' : ℂ,
      Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e →
      c' = c * (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace)
    (hpass : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a →
      ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
      MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
        (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
        (Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a))) :
    ∃ κ : Matrix (liftL M xfer roots conj keep positive d hpc k []) (liftL M xfer roots conj keep positive d hpc k [Z₀]) ℂ,
      wordLeft M xfer roots conj keep positive d lxfer hpc R [] e * κ ∈ (Kc).maps [Z₀] [] ∧
      (∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
        IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a →
        ∀ (n n' : Fin k) (u u' : wordL M xfer roots conj keep positive d hpc []),
          (κ * chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a) (n, u) (n', u') =
            Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
              (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) n n') ∧
      ∀ y : Fin A.N → ℂ, ∑ t, ((K.ω [Z₀] [] (wordLeft M xfer roots conj keep positive d lxfer hpc R [] e * κ) * J) *ᵥ y) t =
        c * (Φ.Φ.symm y).trace :=
  chart_dual_closure M xfer roots conj keep positive d lxfer hpc hper R hc K x i j J h1 h2 hu Φ h6
    fun a ha hpt => ptrR_pieceChartN_scalar_of_closedDiagrams M xfer roots conj keep positive d lxfer hpc R hc.2.1 hdiag
      _ a (ptrR_pieceChartN_calcPoint_comm_leftMulR M xfer roots conj keep positive d lxfer hpc hper R hc.1 x a hpt)
      (ptrR_pieceChartN_comm_rightMulR M xfer roots conj keep positive d lxfer hpc R x a) (hpass a ha hpt)

end SymPlGH.Paper.Section15Steps
