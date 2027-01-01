module

public import SymPlGH.Paper.Section15PiecesChartSignedClosureScalar
public import SymPlGH.Paper.Section15PiecesChartGramIsLift
public import SymPlGH.Paper.Section15PiecesChartGramNaturality
public import SymPlGH.Paper.Section15PiecesChartSingleMap
public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnit

/-!
# The closure of the chart of a point is a closed diagram of the lifts (Lemma 15.72(ii))

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, at a central projection `e` whose two actions agree
on the lift of `𝖠₀`, for a point `a` of the calculus at `e` (its column `n ↦ n a` a map of the lifts from the unit):

* `liftChart_calcPoint_eq_act`: **the balanced action of a point is the action of the lift placed after its column**,
  `act_Y ∘ (col a ⊗ 1)`;
* `ptrR_pieceChartN_calcPoint_eq`: **the closure of the chart of a point is the closure by the cups of the piece**,
  `ptr(ch a) = u^* (L_e ⊗ 1) Γ col a`, with `Γ` the Gram of the chart (the closed action of the lift through the
  piece) and `u` the unit of `𝖠₀`: a composite of maps of the lifts, composed of `act_Y` and of the cup and the cap of
  the piece;
* `ptrR_pieceChartN_calcPoint_mem`: so the closure, read on the lift of the unit, is a map of the calculus at `e`;
* `ptrR_pieceChartN_calcPoint_scalar`: in signed coordinates at `e` it is a scalar on `e`;
* `cutPieceClosure_exists_of_alike`: **the last conjunct of `CutPieceSignedReading`**: the closure map `κ`.

Paper: Lemma 15.72(ii), the paragraph *closures are traces* (the closure by the cups of the piece is a map of the lifts
from `𝖠` to the unit, composed of `act_Y` and of the cup and the cap of the piece; the closure of `ch(a)` is `τ(a) e`
when `a` is a map of the lifts from the unit); Lemma 15.71 (Step 8, (15.chartgram)); Theorem 13.32.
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

section Generic

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]

/-- **The column of a coefficient**: the map `n ↦ n a` from `Λ` into `Λ ⊗ H`, `(L_{e_n} ⊗ 1) a` at `e_n`. -/
def coeffColumn (A : RegAlgebra Λ ℂ) (a : Λ × H → ℂ) : Matrix (Λ × H) Λ ℂ :=
  Matrix.of fun p n => ((leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ a) p

/-- **The column of a vector of `H` beside `Λ`**: `1_Λ ⊗ u`. -/
def besideColumn (u : H → ℂ) : Matrix (Λ × H) Λ ℂ :=
  Matrix.of fun p n => if p.1 = n then u p.2 else 0

/-- A map commuting with the left multiplications on the first factor is determined by its values on the unit
columns. -/
theorem eq_of_leftLinear_unitCols (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (X X' : Matrix (Λ × Y) (Λ × Y) ℂ)
    (hX : ∀ z, (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) * X = X * (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hX' : ∀ z, (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) * X' = X' * (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hu : ∀ r y, ∑ i, X r (i, y) * A.unit i = ∑ i, X' r (i, y) * A.unit i) : X = X' := by
  have key : ∀ W : Matrix (Λ × Y) (Λ × Y) ℂ,
      (∀ z, (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) * W = W * (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ))) →
      ∀ r n y, W r (n, y) = ∑ r', (leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ)) r r' *
        ∑ j, W r' (j, y) * A.unit j := by
    intro W hW r n y
    have hL : leftMulR A (Pi.single n 1) *ᵥ A.unit = Pi.single n 1 :=
      StepsBimoduleMaps.leftMulR_mulVec_unit A hmu _
    calc W r (n, y) = ∑ j, (W * (leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ))) r (j, y) * A.unit j := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
          rw [Finset.sum_comm]
          have h2 : ∀ i, ∑ j, W r (i, y) * leftMulR A (Pi.single n 1) i j * A.unit j =
              W r (i, y) * (leftMulR A (Pi.single n 1) *ᵥ A.unit) i := fun i => by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
          simp only [h2, hL, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
      _ = ∑ j, ((leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * W) r (j, y) * A.unit j := by rw [hW]
      _ = _ := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext r ⟨n, y⟩
  rw [key X hX, key X' hX']
  simp only [hu]

/-- The unbalanced action of a coefficient, read on the unit columns, is the action placed after its column. -/
theorem chartSliceSum_unitCols_eq (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0) (Bm : Matrix Y (H × Y) ℂ)
    (a : Λ × H → ℂ) (r : Λ × Y) (y : Y) :
    ∑ i, chartSliceSum A (Codes.placeSlice Bm) a r (i, y) * A.unit i =
      ∑ i, (chartActBeside Λ Bm * (coeffColumn A a ⊗ₖ (1 : Matrix Y Y ℂ))) r (i, y) * A.unit i := by
  have hL : ∀ x : Λ → ℂ, leftMulR A x *ᵥ A.unit = x := StepsBimoduleMaps.leftMulR_mulVec_unit A hmu
  have lhs : ∑ i, chartSliceSum A (Codes.placeSlice Bm) a r (i, y) * A.unit i =
      ∑ l, a (r.1, l) * Bm r.2 (l, y) := by
    change ∑ i, (∑ i', ∑ l, a (i', l) • ((leftMulR A (Pi.single i' 1) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((1 : Matrix Λ Λ ℂ) ⊗ₖ Codes.placeSlice Bm l))) r (i, y) * A.unit i = _
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.kroneckerMap_apply, Finset.sum_mul]
    calc _ = ∑ x1, ∑ i, a (x1, i) * Codes.placeSlice Bm i r.2 y * (leftMulR A (Pi.single x1 1) *ᵥ A.unit) r.1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp only [hL, Pi.single_apply, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rfl
  have rhs : ∑ i, (chartActBeside Λ Bm * (coeffColumn A a ⊗ₖ (1 : Matrix Y Y ℂ))) r (i, y) * A.unit i =
      ∑ l, a (r.1, l) * Bm r.2 (l, y) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, chartActBeside_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, coeffColumn, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    have hcol : ∀ p : Λ × H, ∑ x, ((leftMulR A (Pi.single x 1) ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ a) p * A.unit x = a p := by
      intro p
      have e1 : ∀ x, ((leftMulR A (Pi.single x 1) ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ a) p = ∑ b, A.mul p.1 (x, b) * a (b, p.2) := by
        intro x
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          leftMulR, Matrix.of_apply, Pi.single_apply]
      simp only [e1, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e2 : ∀ b, ∑ x, A.mul p.1 (x, b) * a (b, p.2) * A.unit x = a (b, p.2) * if p.1 = b then 1 else 0 := by
        intro b
        rw [← A.unit_mul p.1 b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [e2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    calc _ = ∑ x1, ∑ i, chartActBeside Λ Bm r ((x1, i), y) *
          ∑ x, ((leftMulR A (Pi.single x 1) ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ a) (x1, i) * A.unit x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x1, ∑ i, chartActBeside Λ Bm r ((x1, i), y) * a (x1, i) :=
          Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun i _ => by rw [hcol]
      _ = _ := by
          obtain ⟨r1, r2⟩ := r
          simp only [chartActBeside_apply, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact Finset.sum_congr rfl fun _ _ => by ring
  rw [lhs, rhs]

/-- The column of a coefficient commutes with the left multiplications. -/
theorem coeffColumn_leftLinear (A : RegAlgebra Λ ℂ) (hA : A.Assoc) (a : Λ × H → ℂ) (z : Λ → ℂ) :
    (leftMulR A z ⊗ₖ (1 : Matrix H H ℂ)) * coeffColumn A a = coeffColumn A a * leftMulR A z := by
  have hlin : ∀ c : Λ → ℂ, (leftMulR A c ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ a =
      fun p => ∑ m, c m * ((leftMulR A (Pi.single m 1) ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ a) p := by
    intro c
    funext p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      leftMulR, Matrix.of_apply, Pi.single_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_congr rfl fun _ _ => by ring
  ext p n
  have hcol : (fun m => leftMulR A z m n) = regAlgProd A z (Pi.single n 1) := by
    rw [regAlgProd_eq_leftMulR]
    funext m
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have r1 : (coeffColumn A a * leftMulR A z) p n =
      ((leftMulR A (regAlgProd A z (Pi.single n 1)) ⊗ₖ (1 : Matrix H H ℂ)) *ᵥ a) p := by
    rw [hlin, ← hcol, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [coeffColumn, Matrix.of_apply, mul_comm]
  rw [r1, leftMulR_regAlgProd A hA]
  rw [show (leftMulR A z * leftMulR A (Pi.single n 1)) ⊗ₖ (1 : Matrix H H ℂ) =
      (leftMulR A z ⊗ₖ (1 : Matrix H H ℂ)) * (leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix H H ℂ)) by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mulVec_mulVec, Matrix.mul_apply]
  rfl

/-- The action placed after the column of a coefficient commutes with the left multiplications. -/
theorem act_coeffColumn_leftLinear (A : RegAlgebra Λ ℂ) (hA : A.Assoc) (Bm : Matrix Y (H × Y) ℂ)
    (a : Λ × H → ℂ) (z : Λ → ℂ) :
    (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) * (chartActBeside Λ Bm * (coeffColumn A a ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (chartActBeside Λ Bm * (coeffColumn A a ⊗ₖ (1 : Matrix Y Y ℂ))) * (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [← Matrix.mul_assoc, chartActBeside_intertwine, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    coeffColumn_leftLinear A hA a z, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The partial trace of a sandwich**: `ptr((P ⊗ 1) W (Q ⊗ 1)) = P ptr(W) Q`. -/
theorem ptrR_kron_sandwich {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (P : Matrix X A ℂ) (W : Matrix (A × Y) (A × Y) ℂ) (Q : Matrix A X ℂ) :
    Codes.ptrR ((P ⊗ₖ (1 : Matrix Y Y ℂ)) * W * (Q ⊗ₖ (1 : Matrix Y Y ℂ))) = P * Codes.ptrR W * Q := by
  ext i j
  simp only [Codes.ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The unit acts as the identity**: for `Σ_l u_l B_l = 1`, the action placed after `1 ⊗ u` is the identity. -/
theorem act_besideColumn_unit (Bm : Matrix Y (H × Y) ℂ) (u : H → ℂ)
    (hu : ∑ l, u l • Codes.placeSlice Bm l = 1) :
    chartActBeside Λ Bm * (besideColumn u ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
  ext ⟨m, y'⟩ ⟨n, y⟩
  have e := congrFun (congrFun hu y') y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Codes.placeSlice, Matrix.submatrix_apply, id,
    Matrix.one_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, chartActBeside_apply, Matrix.kroneckerMap_apply, besideColumn,
    Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hmn : m = n
  · subst hmn
    simp only [true_and]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    rw [← e]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [hmn]

/-- The Gram of the action closed through an operator cut on the left by a map of the first factor. -/
theorem chartClosedGram_left {U : Type} [Fintype U] [DecidableEq U] (Bm : Matrix Y (H × Y) ℂ) (f : Matrix U U ℂ)
    (F : Matrix (U × Y) (U × Y) ℂ) :
    chartClosedGram Bm ((f ⊗ₖ (1 : Matrix Y Y ℂ)) * F) = (f ⊗ₖ (1 : Matrix H H ℂ)) * chartClosedGram Bm F := by
  have h := congrArg Matrix.conjTranspose (chartActBeside_intertwine Bm fᴴ (U := U) (U' := U))
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at h
  unfold chartClosedGram
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc, ptrR_kron_one_mul', Matrix.mul_assoc]

end Generic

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
local notation "Bact" => chartAction M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "fl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl₀ y ()

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "X₀" => liftChart (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R) B₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

include hper in
/-- **The balanced action of a point is the action of the lift placed after its column**:
`act(a) = act_Y ∘ (col a ⊗ 1)` for a point `a` of the calculus at `e`. -/
theorem liftChart_calcPoint_eq_act (a : Fin k × (Z₀).L → ℂ)
    (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) :
    X₀ a = chartActBeside (Fin k) Bact * (coeffColumn (frobRegAlg R) a ⊗ₖ (1 : Matrix DW DW ℂ)) := by
  refine eq_of_leftLinear_unitCols (frobRegAlg R) (frobRegAlg_mul_unit R) _ _ (fun z => ?_)
    (fun z => act_coeffColumn_leftLinear (frobRegAlg R) (frobRegAlg_assoc R) Bact a z) (fun r y => ?_)
  · exact liftChart_calcPoint_comm_numLeft M xfer roots conj keep positive d lxfer hpc hper R a hpt z
  · exact (balancedCore_chartCore_unitCols M xfer roots conj keep positive d lxfer hpc R a r y).trans
      (chartSliceSum_unitCols_eq (frobRegAlg R) (frobRegAlg_mul_unit R) Bact a r y)

include lxfer in
/-- The chosen lift of the unit acts on the doubled wire as the identity. -/
theorem act_besideColumn_chartUnit :
    chartActBeside (Fin k) Bact * (besideColumn (Λ := Fin k) (uF) ⊗ₖ (1 : Matrix DW DW ℂ)) = 1 :=
  act_besideColumn_unit Bact _ (chart_physical_slices_unit M xfer roots conj keep positive d lxfer hpc
    (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec)

include hper in
/-- **The closure of the chart of a point is the closure by the cups of the piece** (Lemma 15.72(ii)): for a central
projection `e` whose two actions agree on the lift of `𝖠₀`, `ptr(ch a) = u^* (L_e ⊗ 1) Γ col a`, `Γ` the Gram of the
chart of the piece and `u` the unit of `𝖠₀` beside `𝒩`. -/
theorem ptrR_pieceChartN_calcPoint_eq (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort) (a : Fin k × (Z₀).L → ℂ)
    (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) :
    Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) =
      (besideColumn (Λ := Fin k) (uF))ᴴ *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ)) *
          pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x) * coeffColumn (frobRegAlg R) a := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set Q := leftCut M xfer roots conj keep positive d lxfer hpc R e G with hQdef
  set L := chartActBeside (Fin k) Bact
  set bc := besideColumn (Λ := Fin k) (uF)
  have hQ : Q * X₀ a = X₀ a * Q := leftCut_comm_liftChart_printed M xfer roots conj keep positive d lxfer hpc R he x a
  have hQQ : Q * Q = Q := leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x
  have hU : (bc ⊗ₖ (1 : Matrix DW DW ℂ))ᴴ * Lᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, act_besideColumn_chartUnit M xfer roots conj keep positive d lxfer hpc (k := k),
      Matrix.conjTranspose_one]
  have h1 : pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a =
      (bcᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) * (Lᴴ * Q * L) * (coeffColumn (frobRegAlg R) a ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    have h1a : pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a =
        Q * (L * (coeffColumn (frobRegAlg R) a ⊗ₖ (1 : Matrix DW DW ℂ))) := by
      rw [pieceChartN_eq_liftChart, ← hQdef, Matrix.mul_assoc, ← hQ, ← Matrix.mul_assoc, hQQ,
        liftChart_calcPoint_eq_act M xfer roots conj keep positive d lxfer hpc hper R a hpt]
    rw [h1a]
    calc Q * (L * (coeffColumn (frobRegAlg R) a ⊗ₖ (1 : Matrix DW DW ℂ))) =
        ((bc ⊗ₖ (1 : Matrix DW DW ℂ))ᴴ * Lᴴ) * Q * (L * (coeffColumn (frobRegAlg R) a ⊗ₖ (1 : Matrix DW DW ℂ))) := by
          rw [hU, Matrix.one_mul]
      _ = _ := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          simp only [Matrix.mul_assoc]
  rw [h1, ptrR_kron_sandwich]
  change bcᴴ * chartClosedGram Bact Q * _ = _
  rw [hQdef, leftCut, numLeft, chartClosedGram_left]
  rfl

/-- The unit of `𝖠₀` beside `𝒩`, read on the one-letter word. -/
theorem zeroPairUnit_eq_besideColumn :
    (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc =
      (besideColumn (Λ := Fin k) (uF)).submatrix sZ (fun p => p.1) := by
  ext ⟨n, ⟨l, ⟨⟩⟩⟩ ⟨n', ⟨⟩⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply, besideColumn, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  rfl

/-- The column of a coefficient, read on the one-letter word. -/
theorem chartCoeffCol_eq_coeffColumn (a : Fin k × (Z₀).L → ℂ) :
    chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a =
      (coeffColumn (frobRegAlg R) a).submatrix sZ (fun p => p.1) := by
  ext ⟨i, ⟨h, ⟨⟩⟩⟩ ⟨j, u⟩
  have e1 := vecColB_apply M xfer roots conj keep positive d lxfer hpc R (Z₀) a i j h u
  change vecColB M xfer roots conj keep positive d lxfer hpc R (Z₀) a (i, (h, ())) (j, u) = _
  rw [e1]
  simp only [Matrix.submatrix_apply, coeffColumn, Matrix.of_apply]
  change _ = ((leftMulR (frobRegAlg R) (Pi.single j 1) ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ)) *ᵥ a) (i, h)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    leftMulR, Matrix.of_apply, Pi.single_apply]

/-- **A map of the calculus at `e` from the unit to the unit is a scalar on `e`**, in signed coordinates. -/
theorem cutLiftCalc_nil_scalar (K : CutSignedCoords (Kc)) {g : Matrix (LL k []) (LL k []) ℂ}
    (hg : g ∈ (Kc).maps [] []) :
    ∃ c : ℂ, g = c • wordLeft M xfer roots conj keep positive d lxfer hpc R [] e := by
  obtain ⟨t₀, ht₀⟩ := Fintype.card_eq_one_iff.mp (cutSignedCoords_card_nil M xfer roots conj keep positive d lxfer hpc hper R K)
  refine ⟨K.ω [] [] g t₀ t₀, ?_⟩
  have hm : g - K.ω [] [] g t₀ t₀ • wordLeft M xfer roots conj keep positive d lxfer hpc R [] e ∈ (Kc).maps [] [] :=
    Submodule.sub_mem _ hg (Submodule.smul_mem _ _ (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e []))
  refine sub_eq_zero.mp (K.faithful _ hm ?_)
  rw [map_sub, map_smul]
  change _ - _ • K.ω [] [] ((Kc).idm []) = 0
  rw [K.id]
  ext t t'
  rw [ht₀ t, ht₀ t']
  simp

include hper in
/-- **The closure of the chart of a point is a closed diagram of the lifts**: read on the lift of the unit, it is a map
of the calculus at `e`, the composite `(L_e u^*)(L_e Γ)(col a)` of maps of the calculus. -/
theorem ptrR_pieceChartN_calcPoint_mem (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (x : Cs.X pieceSort) (a : Fin k × (Z₀).L → ℂ)
    (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) :
    (Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a)).submatrix
        (fun p : LL k [] => p.1) (fun p : LL k [] => p.1) ∈ (Kc).maps [] [] := by
  set Gr := pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x
  set Mg := ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ)) * Gr).submatrix sZ sZ with hMg
  have hMgm : Mg ∈ (Kc).maps [Z₀] [Z₀] :=
    chartSingle_mem M xfer roots conj keep positive d lxfer hpc hper R (Z₀) (Z₀) Gr
      (pieceChartGram₀_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R x) e
  have hcol := chartCoeffCol_eq_coeffColumn M xfer roots conj keep positive d lxfer hpc R a
  have hcu : zeroPairCounit M xfer roots conj keep positive d hpc (k := k) =
      ((besideColumn (Λ := Fin k) (uF))ᴴ).submatrix (fun p : LL k [] => p.1) sZ := by
    rw [zeroPairCounit, zeroPairUnit_eq_besideColumn M xfer roots conj keep positive d hpc, Matrix.conjTranspose_submatrix]
  have hT : (Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a)).submatrix
        (fun p : LL k [] => p.1) (fun p : LL k [] => p.1) =
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [] e *
        zeroPairCounit M xfer roots conj keep positive d hpc (k := k)) * Mg *
        chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a := by
    rw [ptrR_pieceChartN_calcPoint_eq M xfer roots conj keep positive d lxfer hpc hper R hc he x a hpt,
      ← zeroPairCounit_comm_wordLeft M xfer roots conj keep positive d lxfer hpc R e, Matrix.mul_assoc _ _ Mg,
      cutLiftCalc_wordLeft_cut M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hMgm, hcu, hcol, hMg,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hT]
  exact cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hpt
    (cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hMgm
      (by
        have h := zeroPairCounit_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e 1
        rwa [one_smul] at h))

include hper in
/-- **The closure of the chart of a point is a scalar on the cut** (Lemma 15.72(ii): the closure of `ch(a)` is
`τ(a) e` when `a` is a map of the lifts from the unit), in signed coordinates at `e`. -/
theorem ptrR_pieceChartN_calcPoint_scalar (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (a : Fin k × (Z₀).L → ℂ)
    (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) :
    ∃ c : ℂ, Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c • leftMulR (frobRegAlg R) e := by
  obtain ⟨c, hcg⟩ := cutLiftCalc_nil_scalar M xfer roots conj keep positive d lxfer hpc hper R K
    (ptrR_pieceChartN_calcPoint_mem M xfer roots conj keep positive d lxfer hpc hper R hc he x a hpt)
  refine ⟨c, ?_⟩
  ext n n'
  have h := congrFun (congrFun hcg (n, ())) (n', ())
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, wordLeft, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
    mul_one] at h
  rw [h, Matrix.smul_apply]

/-- **The closure of the cut piece as a map of the lifts, read as the trace** (Lemma 15.72(ii), *closures are traces*;
the last conjunct of `CutPieceSignedReading`): at a central projection `e` whose two actions agree on the lift of
`𝖠₀`, with the signed image `J` of the domain, the unit of `A` read as `c J^* ω(u)` and a chart `Φ` in which the scalar
closures of the points are read as the traces `c tr Φ⁻¹`, there is a map `κ` of the lifts from `𝖠₀` to the unit, cut by `e` a map of
the calculus, equal on the points to the closure of their charts, whose reading through `J` is `c tr Φ⁻¹`. -/
theorem cutPieceClosure_exists_of_alike (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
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
      c' = c * (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace) :
    ∃ κ : Matrix (LL k []) (LL k [Z₀]) ℂ,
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
    fun a _ hpt => ptrR_pieceChartN_calcPoint_scalar M xfer roots conj keep positive d lxfer hpc hper R hc he K x a hpt

end SymPlGH.Paper.Section15Steps
