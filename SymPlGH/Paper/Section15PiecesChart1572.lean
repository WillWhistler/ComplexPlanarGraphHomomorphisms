module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15BundlesLabelsActPlace
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlacesRight
public import SymPlGH.Evaluation.Odd.Record.LegsX.ExtendedReaders
public import SymPlGH.Even.Record.ResolvedReaders
public import SymPlGH.Paper.Section15PiecesBalancedChart
public import SymPlGH.Paper.Section15PiecesChartProduct
public import SymPlGH.Paper.Section15PiecesChartAdjoint

/-!
# The chart of a cut piece at the family of Lemma 15.67(a)

At the family of the label wires of the grades, the centre, `J` and `J′` with the coarse label wires, with one
numbering `𝒩` of the whole family adjoined, over `ℂ`: a piece `Y` is the range of the projection `G = Θ_x` of a numbered
label `x` of `J`, and `ch(a) = (eG) (Σ_{i,l} a_(i,l) (L_(e_i) ⊗ 1)(1 ⊗ act_l)) G` is the chart of the cut piece `eY`
(Lemma 15.71).

* `pieceAction_placeAction`: the action `υ_J` read on the string of legs `Vᵛ V` is a dagger action of the code of `J`;
* `pieceProj_idem`, `pieceProj_herm`, `numLeft_pieceProj_comm`: the projection of a piece is an orthogonal projection
  commuting with the left action of `𝒩`;
* `pieceChartLin`: **the chart as a linear map** from `𝒩 ⊗ 𝖠₀^♮` into the operators on `𝒩 ⊗ Vᵛ V`;
* `leftCut_mul_pieceChart`, `pieceChart_mul_leftCut`: **the chart takes values in the operators on the cut piece**,
  `(eG) ch(a) = ch(a) = ch(a) (eG)`;
* `chartMat`, `chartMat_gram_apply`: the matrix of a linear map into operators and its Gram for the trace inner
  product `tr(K^* K')`; `gram_proj_of_gram_sq`, `finrank_range_of_gram_proj`: a map whose Gram `Γ` has `Γ² = λ Γ`,
  `λ > 0`, becomes after the scale `λ^{-1/2}` a partial isometry, `ch^* ch` a projection, and the dimension of its range
  is the trace of `ch^* ch`.

Paper: Lemma 15.71 (Step 8, the product of the two actions; (15.chartgram)); Lemma 15.72.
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
open SymPlGH.Evaluation.Odd.Codes (placeSlice FrobCode)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### A dagger action read through a relabelling of the strand -/

section Reindex

variable {K : FrobCode} {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

theorem placeSlice_submatrix_equiv (ρ : Matrix Y (K.H × Y) ℂ) (f : Y' ≃ Y) (h : K.H) :
    placeSlice (ρ.submatrix f (Prod.map id f)) h = (placeSlice ρ h).submatrix f f := rfl

/-- **A dagger action read through a relabelling of the strand is a dagger action.** -/
theorem placeAction_submatrix_equiv {ρ : Matrix Y (K.H × Y) ℂ} (hρ : K.PlaceAction ρ) (f : Y' ≃ Y) :
    K.PlaceAction (ρ.submatrix f (Prod.map id f)) where
  mul h h' := by
    simp only [placeSlice_submatrix_equiv]
    rw [Matrix.submatrix_mul_equiv, hρ.mul]
    ext i j
    simp [Matrix.sum_apply]
  unit := by
    simp only [placeSlice_submatrix_equiv]
    have e : ∑ h, K.η h () • (placeSlice ρ h).submatrix f f = (∑ h, K.η h () • placeSlice ρ h).submatrix f f := by
      ext i j; simp [Matrix.sum_apply]
    rw [e, hρ.unit, Matrix.submatrix_one_equiv]
  dagger h := by
    simp only [placeSlice_submatrix_equiv]
    rw [Matrix.conjTranspose_submatrix, hρ.dagger]
    ext i j; simp [Matrix.sum_apply]

end Reindex

/-! ### The chart of a piece -/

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

/-- The relabelling of the string of legs `Vᵛ V` as `Fin q × Fin q`. -/
def doubledEquiv : strType q [false, true] ≃ Fin q × Fin q where
  toFun p := (p.1, p.2.1)
  invFun p := (p.1, (p.2, ()))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The action `υ_J` read on the string of legs `Vᵛ V` is a dagger action of the code of `J`** (Lemma 15.68). -/
theorem pieceAction_placeAction :
    ((Fp).code pieceSort).PlaceAction (pieceAction M xfer roots conj keep positive d lxfer hpc) :=
  placeAction_submatrix_equiv (bundlePairAct_placeAction M xfer roots conj keep positive d lxfer hpc true) doubledEquiv

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The projection of a piece is idempotent.** -/
theorem pieceProj_idem (x : Cs.X pieceSort) :
    pieceProj M xfer roots conj keep positive d lxfer hpc R x * pieceProj M xfer roots conj keep positive d lxfer hpc R x =
      pieceProj M xfer roots conj keep positive d lxfer hpc R x :=
  R.openedProj_mul_self (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc) x

/-- **The projection of a piece is self-adjoint.** -/
theorem pieceProj_herm (x : Cs.X pieceSort) :
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x)ᴴ = pieceProj M xfer roots conj keep positive d lxfer hpc R x :=
  R.openedProj_conjTranspose (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc) x

/-- **The projection of a piece commutes with the left action of `𝒩`.** -/
theorem numLeft_pieceProj_comm (x : Cs.X pieceSort) (z : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R z * pieceProj M xfer roots conj keep positive d lxfer hpc R x =
      pieceProj M xfer roots conj keep positive d lxfer hpc R x * numLeft M xfer roots conj keep positive d lxfer hpc R z :=
  by
  unfold numLeft pieceProj
  rw [R.openedProj_eq_placeReader (pieceAction_placeAction M xfer roots conj keep positive d lxfer hpc) x]
  exact SymPlGH.Evaluation.Odd.Record.leftComm_of_left _ _
    (fun p a b y => SymPlGH.Even.Record.actionReader_left _ R.toSlotFrame.mul_assoc _ _ p a b y) z

/-- The left action of `𝒩` commutes with the operators on the doubled wire. -/
theorem numLeft_kron_comm (z : Fin k → ℂ) (T : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R z * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T) * numLeft M xfer roots conj keep positive d lxfer hpc R z := by
  unfold numLeft
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- The left action of a central element commutes with the left action of `𝒩`. -/
theorem numLeft_comm_of_central {e : Fin k → ℂ} (he : RegAlgCentral (frobRegAlg R) e) (z : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R e * numLeft M xfer roots conj keep positive d lxfer hpc R z =
      numLeft M xfer roots conj keep positive d lxfer hpc R z * numLeft M xfer roots conj keep positive d lxfer hpc R e := by
  rw [← numLeft_prod, ← numLeft_prod, regAlgProd_comm_of_central he]

/-- The operator `Σ_{i,l} a_(i,l) (L_(e_i) ⊗ 1)(1 ⊗ act_l)` of the chart, before the cuts. -/
def chartCore (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  ∑ i, ∑ l, a (i, l) • (numLeft M xfer roots conj keep positive d lxfer hpc R (Pi.single i 1) *
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      SymPlGH.Evaluation.Odd.Codes.placeSlice (chartAction M xfer roots conj keep positive d hpc) l))

theorem pieceChart_eq_core (e : Fin k → ℂ)
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    pieceChart M xfer roots conj keep positive d lxfer hpc R e G a =
      leftCut M xfer roots conj keep positive d lxfer hpc R e G *
        chartCore M xfer roots conj keep positive d lxfer hpc R a * G := rfl

/-- The core of the chart commutes with the left action of a central element. -/
theorem numLeft_chartCore_comm {e : Fin k → ℂ} (he : RegAlgCentral (frobRegAlg R) e)
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R e * chartCore M xfer roots conj keep positive d lxfer hpc R a =
      chartCore M xfer roots conj keep positive d lxfer hpc R a * numLeft M xfer roots conj keep positive d lxfer hpc R e := by
  unfold chartCore
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, numLeft_comm_of_central M xfer roots conj keep positive d lxfer hpc R he, Matrix.mul_assoc,
    numLeft_kron_comm, ← Matrix.mul_assoc]

/-- The left action of a central projection is idempotent. -/
theorem numLeft_idem {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) :
    numLeft M xfer roots conj keep positive d lxfer hpc R e * numLeft M xfer roots conj keep positive d lxfer hpc R e =
      numLeft M xfer roots conj keep positive d lxfer hpc R e := by
  rw [← numLeft_prod, he.2.1]

/-- **The chart takes values in the operators of the cut piece, at its left**: `(eG) ch(a) = ch(a)`. -/
theorem leftCut_mul_pieceChart {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (x : Cs.X pieceSort) (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) *
        pieceChart M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a =
      pieceChart M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set E := numLeft M xfer roots conj keep positive d lxfer hpc R e
  set X := chartCore M xfer roots conj keep positive d lxfer hpc R a
  have hEG : E * G = G * E := numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x e
  have hEE : E * E = E := numLeft_idem M xfer roots conj keep positive d lxfer hpc R he
  have hGG : G * G = G := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  rw [pieceChart_eq_core]
  simp only [leftCut]
  change E * G * (E * G * X * G) = E * G * X * G
  calc E * G * (E * G * X * G) = E * (G * E) * G * X * G := by simp only [Matrix.mul_assoc]
    _ = E * G * X * G := by rw [← hEG, ← Matrix.mul_assoc E E G, hEE, Matrix.mul_assoc E G G, hGG]

/-- **The chart takes values in the operators of the cut piece, at its right**: `ch(a) (eG) = ch(a)`. -/
theorem pieceChart_mul_leftCut {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (x : Cs.X pieceSort) (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    pieceChart M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a *
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      pieceChart M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set E := numLeft M xfer roots conj keep positive d lxfer hpc R e
  set X := chartCore M xfer roots conj keep positive d lxfer hpc R a
  have hEG : E * G = G * E := numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x e
  have hEX : E * X = X * E := numLeft_chartCore_comm M xfer roots conj keep positive d lxfer hpc R he.1 a
  have hEE : E * E = E := numLeft_idem M xfer roots conj keep positive d lxfer hpc R he
  have hGG : G * G = G := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  rw [pieceChart_eq_core]
  simp only [leftCut]
  change E * G * X * G * (E * G) = E * G * X * G
  calc E * G * X * G * (E * G) = E * G * X * (G * E) * G := by simp only [Matrix.mul_assoc]
    _ = E * G * (X * E) * G * G := by rw [← hEG]; simp only [Matrix.mul_assoc]
    _ = E * G * (E * X) * G * G := by rw [hEX]
    _ = (E * (G * E)) * X * (G * G) := by simp only [Matrix.mul_assoc]
    _ = E * G * X * G := by rw [← hEG, ← Matrix.mul_assoc E E G, hEE, hGG]

/-- **The chart is linear.** -/
def pieceChartLin (e : Fin k → ℂ)
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    (Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) →ₗ[ℂ]
      Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ where
  toFun := pieceChart M xfer roots conj keep positive d lxfer hpc R e G
  map_add' a b := by
    simp only [pieceChart_eq_core, chartCore, Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.mul_add,
      Matrix.add_mul]
  map_smul' c a := by
    simp only [pieceChart_eq_core, chartCore, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]



/-! ### The chart on the numbered lift -/

/-- The passage of `𝒩` through the doubled wire. -/
abbrev doubledPass : SymPlGH.Evaluation.Odd.Record.RefPassage (Fin k) (strType q [false, true]) ℂ :=
  frobRefPass R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-- The right action of `𝒩` on `𝒩 ⊗ Vᵛ V` is the right action through the passage. -/
theorem numRight_eq_passRightAct (z : Fin k → ℂ) :
    numRight M xfer roots conj keep positive d lxfer hpc R z =
      SymPlGH.Evaluation.Odd.Record.passRightAct (frobRegAlg R)
        (doubledPass M xfer roots conj keep positive d lxfer hpc R) z := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hL := passLeft_of_passMul (frobRegAlg R) _ hP
  exact (SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU z).symm

/-- The slices of the action of the lift of `𝖠₀` on the doubled wire. -/
abbrev chartSlices :
    (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L →
      Matrix (strType q [false, true]) (strType q [false, true]) ℂ :=
  fun l => SymPlGH.Evaluation.Odd.Codes.placeSlice (chartAction M xfer roots conj keep positive d hpc) l

/-- The uncut sum of the slices is the core of the chart. -/
theorem chartSliceSum_eq_chartCore
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    chartSliceSum (frobRegAlg R) (chartSlices M xfer roots conj keep positive d hpc) a =
      chartCore M xfer roots conj keep positive d lxfer hpc R a := rfl

/-- **The chart of a cut piece on the numbered lift** (Lemma 15.71): an element `a` of `𝒩 ⊗ 𝖠₀^♮` acts on the
balanced product `𝖠₀^♮ ⊗_𝒩 Y` through its values on the vectors `η ⊗ y`, where it is the action of the lift with `𝒩`
acting from the left; the right-linear operator with these values is cut by `eG` on both sides. -/
def pieceChartN (e : Fin k → ℂ)
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) :
    (Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) →ₗ[ℂ]
      Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  balancedChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
    (chartSlices M xfer roots conj keep positive d hpc) (leftCut M xfer roots conj keep positive d lxfer hpc R e G)

theorem pieceChartN_apply (e : Fin k → ℂ)
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a =
      leftCut M xfer roots conj keep positive d lxfer hpc R e G *
        balancedCore (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartCore M xfer roots conj keep positive d lxfer hpc R a) *
        leftCut M xfer roots conj keep positive d lxfer hpc R e G := rfl

/-- The balanced operator of the chart commutes with the right action of `𝒩`. -/
theorem balancedCore_chartCore_comm_numRight
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) (z : Fin k → ℂ) :
    balancedCore (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
        (chartCore M xfer roots conj keep positive d lxfer hpc R a) *
      numRight M xfer roots conj keep positive d lxfer hpc R z =
    numRight M xfer roots conj keep positive d lxfer hpc R z *
      balancedCore (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
        (chartCore M xfer roots conj keep positive d lxfer hpc R a) := by
  rw [numRight_eq_passRightAct]
  exact balancedCore_rightLinear (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ _ z

/-- **The balanced operator of the chart agrees with the action of the lift on the vectors `η ⊗ y`.** -/
theorem balancedCore_chartCore_unitCols
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (row : Fin k × strType q [false, true]) (y : strType q [false, true]) :
    ∑ i, balancedCore (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
        (chartCore M xfer roots conj keep positive d lxfer hpc R a) row (i, y) * (frobRegAlg R).unit i =
      ∑ i, chartCore M xfer roots conj keep positive d lxfer hpc R a row (i, y) * (frobRegAlg R).unit i :=
  balancedCore_unitCols (frobRegAlg R) (frobRegAlg_mul_unit R) _
    (frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) _ row y

/-- **The balanced operator of the chart is the unique right-linear operator with these values on `η ⊗ y`.** -/
theorem balancedCore_chartCore_eq_of_unitCols
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (U : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (hU : ∀ z, U * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * U)
    (hcols : ∀ row y, ∑ i, chartCore M xfer roots conj keep positive d lxfer hpc R a row (i, y) *
      (frobRegAlg R).unit i = ∑ i, U row (i, y) * (frobRegAlg R).unit i) :
    balancedCore (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
      (chartCore M xfer roots conj keep positive d lxfer hpc R a) = U := by
  refine balancedCore_eq_of_unitCols (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
    (frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) _ U (fun z => ?_) hcols
  rw [← numRight_eq_passRightAct]
  exact hU z

/-- The left action of `𝒩` commutes with its right action on `𝒩 ⊗ Vᵛ V`. -/
theorem numLeft_comm_numRight (w z : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R w * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * numLeft M xfer roots conj keep positive d lxfer hpc R w := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  rw [numRight_eq_passRightAct]
  exact SymPlGH.Evaluation.Odd.Record.leftMul_comm_rightAct (frobRegAlg R) (frobRegAlg_assoc R) _
    (passLeft_of_passMul (frobRegAlg R) _ hP) w z

/-- The cut `eG` of a right-linear operator `G` is right linear. -/
theorem leftCut_rightLinear_of (e : Fin k → ℂ)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
    (hG : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G) (z : Fin k → ℂ) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * leftCut M xfer roots conj keep positive d lxfer hpc R e G := by
  simp only [leftCut]
  rw [Matrix.mul_assoc, hG, ← Matrix.mul_assoc, numLeft_comm_numRight, Matrix.mul_assoc]

/-- The cut of a piece by a central projection is idempotent. -/
theorem leftCut_pieceProj_idem {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (x : Cs.X pieceSort) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) *
        leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set E := numLeft M xfer roots conj keep positive d lxfer hpc R e
  have hEG : E * G = G * E := numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x e
  have hEE : E * E = E := numLeft_idem M xfer roots conj keep positive d lxfer hpc R he
  have hGG : G * G = G := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  change E * G * (E * G) = E * G
  calc E * G * (E * G) = E * (G * E) * G := by simp only [Matrix.mul_assoc]
    _ = E * G := by rw [← hEG, ← Matrix.mul_assoc E E G, hEE, Matrix.mul_assoc E G G, hGG]

/-- **The chart on the numbered lift is right linear, and fixed by the cut on both sides**, for a right-linear
projection `G` whose cut is idempotent. -/
theorem pieceChartN_cut_rightLinear (e : Fin k → ℂ)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
    (hid : leftCut M xfer roots conj keep positive d lxfer hpc R e G * leftCut M xfer roots conj keep positive d lxfer hpc R e G =
      leftCut M xfer roots conj keep positive d lxfer hpc R e G)
    (hG : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G)
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e G * pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a =
        pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a ∧
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a * leftCut M xfer roots conj keep positive d lxfer hpc R e G =
        pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a ∧
      ∀ z, pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a * numRight M xfer roots conj keep positive d lxfer hpc R z =
        numRight M xfer roots conj keep positive d lxfer hpc R z * pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a :=
  balancedChart_mem R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    (chartSlices M xfer roots conj keep positive d hpc) _ hid
    (leftCut_rightLinear_of M xfer roots conj keep positive d lxfer hpc R e hG) a

/-- **The chart on the numbered lift is right linear.** -/
theorem pieceChartN_rightLinear (e : Fin k → ℂ)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
    (hG : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G)
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) (z : Fin k → ℂ) :
    pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a := by
  set N := numRight M xfer roots conj keep positive d lxfer hpc R z
  set C := leftCut M xfer roots conj keep positive d lxfer hpc R e G
  set X := balancedCore (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
    (chartCore M xfer roots conj keep positive d lxfer hpc R a)
  have hCN : C * N = N * C := leftCut_rightLinear_of M xfer roots conj keep positive d lxfer hpc R e hG z
  have hXN : X * N = N * X := balancedCore_chartCore_comm_numRight M xfer roots conj keep positive d lxfer hpc R a z
  rw [pieceChartN_apply]
  change C * X * C * N = N * (C * X * C)
  rw [Matrix.mul_assoc, hCN, ← Matrix.mul_assoc, Matrix.mul_assoc C X N, hXN, ← Matrix.mul_assoc, hCN]
  simp only [Matrix.mul_assoc]

/-- **The chart on the numbered lift takes values in the algebra of the cut piece.** -/
theorem pieceChartN_mem_cutPieceAlgebra {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (x : Cs.X pieceSort)
    (hG : ∀ z, pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * pieceProj M xfer roots conj keep positive d lxfer hpc R x)
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a ∈
      cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) :=
  pieceChartN_cut_rightLinear M xfer roots conj keep positive d lxfer hpc R e
    (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R he x) hG a


/-! ### The action laws of the chart -/

/-- The chart on the numbered lift is the balanced action of the lift cut by `eG` on both sides. -/
theorem pieceChartN_eq_liftChart (e : Fin k → ℂ)
    (G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a =
      leftCut M xfer roots conj keep positive d lxfer hpc R e G *
        liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc) a *
        leftCut M xfer roots conj keep positive d lxfer hpc R e G := rfl

/-- **The cut commutes with the balanced action of the lift** when its passed form commutes with the slices, and it
commutes with the left action of `𝒩`. -/
theorem leftCut_comm_liftChart {e : Fin k → ℂ} (he : RegAlgCentral (frobRegAlg R) e)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
    (hgL : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z * G =
      G * numLeft M xfer roots conj keep positive d lxfer hpc R z)
    (hCB : ∀ l, passMatrix (doubledPass M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e G) *
        (chartSlices M xfer roots conj keep positive d hpc l ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      (chartSlices M xfer roots conj keep positive d hpc l ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        passMatrix (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (leftCut M xfer roots conj keep positive d lxfer hpc R e G))
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e G *
        liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc) a =
      liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
          (chartSlices M xfer roots conj keep positive d hpc) a *
        leftCut M xfer roots conj keep positive d lxfer hpc R e G := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  refine balancedCore_chartSliceSum_comm (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
    (passLeft_of_passMul (frobRegAlg R) _ hP)
    (frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) _ _ (fun z => ?_) hCB a
  change numLeft M xfer roots conj keep positive d lxfer hpc R z * leftCut M xfer roots conj keep positive d lxfer hpc R e G =
    leftCut M xfer roots conj keep positive d lxfer hpc R e G * numLeft M xfer roots conj keep positive d lxfer hpc R z
  simp only [leftCut]
  rw [← Matrix.mul_assoc, ← numLeft_comm_of_central M xfer roots conj keep positive d lxfer hpc R he z, Matrix.mul_assoc,
    hgL, Matrix.mul_assoc]

section Laws

variable {e : Fin k → ℂ}
  {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ}
  (hid : leftCut M xfer roots conj keep positive d lxfer hpc R e G * leftCut M xfer roots conj keep positive d lxfer hpc R e G =
    leftCut M xfer roots conj keep positive d lxfer hpc R e G)
  (hXC : ∀ a, leftCut M xfer roots conj keep positive d lxfer hpc R e G *
      liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
        (chartSlices M xfer roots conj keep positive d hpc) a =
    liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
        (chartSlices M xfer roots conj keep positive d hpc) a *
      leftCut M xfer roots conj keep positive d lxfer hpc R e G)
  (Q : SymPlGH.Evaluation.Odd.Record.RefPassage (Fin k) (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L ℂ)
  (hnat : SymPlGH.Even.Record.PassReaderNatural (doubledPass M xfer roots conj keep positive d lxfer hpc R).c Q.c
    (chartSlices M xfer roots conj keep positive d hpc))

include hid hXC hnat in
/-- **The chart respects products** (Lemma 15.71): for slices closed under a product `μ`,
`ch(a) ch(b) = ch(a b)` with the numbered product of the lift. -/
theorem pieceChartN_mul
    (μ : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L
      ((zeroAlgPairBundle M xfer roots conj keep positive d hpc).L × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L) ℂ)
    (hb : ∀ t l, chartSlices M xfer roots conj keep positive d hpc t * chartSlices M xfer roots conj keep positive d hpc l =
      ∑ j, μ j (t, l) • chartSlices M xfer roots conj keep positive d hpc j)
    (a b : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a * pieceChartN M xfer roots conj keep positive d lxfer hpc R e G b =
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e G (liftChartProduct (frobRegAlg R) Q μ a b) := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hm := liftChart_mul (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
    (passLeft_of_passMul (frobRegAlg R) _ hP)
    (frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) Q _ hnat μ hb a b
  rw [pieceChartN_eq_liftChart, pieceChartN_eq_liftChart, pieceChartN_eq_liftChart]
  set C := leftCut M xfer roots conj keep positive d lxfer hpc R e G
  set Xa := liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
    (chartSlices M xfer roots conj keep positive d hpc) a
  set Xb := liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
    (chartSlices M xfer roots conj keep positive d hpc) b
  rw [← hm]
  calc C * Xa * C * (C * Xb * C) = C * Xa * (C * C) * Xb * C := by simp only [Matrix.mul_assoc]
    _ = C * Xa * (C * Xb) * C := by rw [hid, Matrix.mul_assoc (C * Xa) C Xb]
    _ = C * Xa * (Xb * C) * C := by rw [hXC b]
    _ = C * (Xa * Xb) * (C * C) := by simp only [Matrix.mul_assoc]
    _ = C * (Xa * Xb) * C := by rw [hid]

include hid in
/-- **The chart respects the unit**: for a slice vector `u` with `Σ_j u_j B_j = 1`, `ch(η ⊗ u) = eG`. -/
theorem pieceChartN_unit (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (hu : ∑ j, u j • chartSlices M xfer roots conj keep positive d hpc j = 1) :
    pieceChartN M xfer roots conj keep positive d lxfer hpc R e G (chartPure (frobRegAlg R).unit u) =
      leftCut M xfer roots conj keep positive d lxfer hpc R e G := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  rw [pieceChartN_eq_liftChart, liftChart_unit (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
    (passLeft_of_passMul (frobRegAlg R) _ hP)
    (frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) _ u hu, Matrix.mul_one, hid]

include hXC hnat in
/-- **The chart respects adjoints**: for slices with `B_hᴴ = Σ_j S_(j,h) B_j` and a self-adjoint cut,
`ch(a)ᴴ = ch(a^†)` with the numbered adjoint of the lift. -/
theorem pieceChartN_star
    (hCh : (leftCut M xfer roots conj keep positive d lxfer hpc R e G)ᴴ = leftCut M xfer roots conj keep positive d lxfer hpc R e G)
    (S : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hs : ∀ h, (chartSlices M xfer roots conj keep positive d hpc h)ᴴ =
      ∑ j, S j h • chartSlices M xfer roots conj keep positive d hpc j)
    (a : Fin k × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ) :
    (pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a)ᴴ =
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e G (liftChartStar (frobRegAlg R) Q S a) := by
  have hP := frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hst := liftChart_star (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
    (passLeft_of_passMul (frobRegAlg R) _ hP)
    (frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) rfl Q _ hnat S hs
    (fun i => frobRegAlg_leftMulR_adj R _) a
  rw [pieceChartN_eq_liftChart, pieceChartN_eq_liftChart, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hCh, hst, Matrix.mul_assoc]

end Laws

end SymPlGH.Paper.Section15Steps
