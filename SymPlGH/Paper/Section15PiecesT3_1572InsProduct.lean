module

public import SymPlGH.Paper.Section15PiecesT3_1572InsCoords
public import SymPlGH.Paper.Section15PiecesChartRight

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the uncut actions of `ι x` and `(1 ⊗ x′ ⊗ 1) x`

For a string `T = T₁ T_I T₂` of pieces and the unit `u` of `𝖠₀`, with `d` the coordinates of the word of `T₂`:

* `stringChartU_insUnit_split`: the uncut action of `ι x` is `∑_d X_d A_d`, `X_d` the uncut action of the part of `x`
  at `d` with the unit on `T_I T₂`, and `A_d` that of the coordinate `d` of `T₂` with the unit on `T₁ T_I`;
* `stringChartU_insVec_split`: the uncut action of `(1 ⊗ x′ ⊗ 1) x` is `∑_d X_d Z_d`, `Z_d` that of `x′` placed in the
  gap with the coordinate `d` on `T₂`.

Paper: Lemma 15.76, the proof.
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PBw" => passBlockDW M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "σw" => wsplit M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "W3" => wsplit3 M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => stringNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc u

set_option quotPrecheck false in
set_option hygiene false in
local notation "TV" => tailUnitVec M xfer roots conj keep positive d hpc u

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lk " n:max z:max => leftMulR (frobRegAlg R) z ⊗ₖ
  (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

variable (hB : ∑ l, u l • B₀ l = 1)

/-! ### The uncut action through the passed slices -/

/-- **The uncut action is the sum of the left multiplications by the coefficients times the passed slices.** -/
theorem stringChartU_eq_sum (n : ℕ) (v : LL k (zw n) → ℂ) :
    UC n v = ∑ i, Lk n (Pi.single i 1) * passedSlice (SP n) (∑ h, v (i, h) • Sl n h) := by
  rw [stringChartU_expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, Matrix.mul_smul]

/-- The uncut action of a vector with the unit of `𝒩` as coefficient is the passed slice of its slices. -/
theorem stringChartU_chartPure_unit (n : ℕ) (β : WL (zw n) → ℂ) :
    UC n (chartPure (frobRegAlg R).unit β) = passedSlice (SP n) (∑ h, β h • Sl n h) := by
  rw [stringChartU, liftChart_pure (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
    (passLeft_of_passMul _ _ (frobRefPass_productLaw R _)) (frobRefPass_unit R _), leftMulR_unit',
    Matrix.one_kronecker_one, Matrix.one_mul]

/-- The sum over the coordinates of the word of `T₁ T_I T₂`, in three groups. -/
theorem sum_wsplit3 {ι : Type} {β : Type} [AddCommMonoid β] (T₁ TI T₂ : List ι) (f : WL (zw (T₁ ++ (TI ++ T₂)).length) → β) :
    ∑ h, f h = ∑ a, ∑ c, ∑ dd, f (W3 T₁ TI T₂ ((a, c), dd)) := by
  rw [← (W3 T₁ TI T₂).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]

/-- The slices of a vector of `A` with the unit on the letters of `B`. -/
theorem slices_tailUnitVec {ι : Type} (A B : List ι) (z : LL k (zw A.length) → ℂ) (i : Fin k) :
    ∑ h, TV A B z (i, h) • Sl (A ++ B).length h =
      ∑ a, z (i, a) • ∑ b, Su B.length b • Sl (A ++ B).length ((σw A B).symm (a, b)) := by
  rw [← (σw A B).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [tailUnitVec, Equiv.apply_symm_apply, smul_smul]

/-- The part of a vector of the word of `T₁ T₂` at a coordinate `d` of `T₂`, as a vector of `T₁`. -/
def xPart {ι : Type} (T₁ T₂ : List ι) (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (dd : WL (zw T₂.length)) :
    LL k (zw T₁.length) → ℂ :=
  fun p => x (p.1, (σw T₁ T₂).symm (p.2, dd))

/-- The slices of a coordinate `d` of `T₂` with the unit on `T₁ T_I`. -/
def unitHeadSlice (u : (Z₀).L → ℂ) {ι : Type} (T₁ TI T₂ : List ι) (dd : WL (zw T₂.length)) :
    Matrix ((Tn) (T₁ ++ (TI ++ T₂)).length) ((Tn) (T₁ ++ (TI ++ T₂)).length) ℂ :=
  ∑ a, ∑ c, (Su T₁.length a * Su TI.length c) • Sl (T₁ ++ (TI ++ T₂)).length (W3 T₁ TI T₂ ((a, c), dd))

/-- **The uncut action of a coordinate `d` of `T₂` with the unit on `T₁ T_I`.** -/
def unitHeadOp (u : (Z₀).L → ℂ) {ι : Type} (T₁ TI T₂ : List ι) (dd : WL (zw T₂.length)) :
    Matrix (Fin k × (Tn) (T₁ ++ (TI ++ T₂)).length) (Fin k × (Tn) (T₁ ++ (TI ++ T₂)).length) ℂ :=
  passedSlice (SP (T₁ ++ (TI ++ T₂)).length) (unitHeadSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ dd)

/-- The slices of the part of a vector at `d`, with the unit on `T_I T₂`. -/
def headSlice (u : (Z₀).L → ℂ) {ι : Type} (T₁ T' : List ι) (z : LL k (zw T₁.length) → ℂ) (i : Fin k) :
    Matrix ((Tn) (T₁ ++ T').length) ((Tn) (T₁ ++ T').length) ℂ :=
  ∑ a, z (i, a) • ∑ b, Su T'.length b • Sl (T₁ ++ T').length ((σw T₁ T').symm (a, b))

include hu hB in
/-- **The uncut action of `ι x`** is `∑_d X_d A_d`: the uncut action of the part of `x` at `d` with the unit on
`T_I T₂`, followed by that of `d` with the unit on `T₁ T_I`. -/
theorem stringChartU_insUnit_split {ι : Type} (T₁ TI T₂ : List ι) (x : LL k (zw (T₁ ++ T₂).length) → ℂ) :
    UC (T₁ ++ (TI ++ T₂)).length (insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂ x) =
      ∑ dd, UC (T₁ ++ (TI ++ T₂)).length (TV T₁ (TI ++ T₂) (xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd)) *
        unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd := by
  have hfac := (sliceSplit_append M xfer roots conj keep positive d hpc hu hB (TI ++ T₂) T₁).factor
  have hS : ∀ i, ∑ h, insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂ x (i, h) •
      Sl (T₁ ++ (TI ++ T₂)).length h =
      ∑ dd, headSlice M xfer roots conj keep positive d hpc u T₁ (TI ++ T₂)
          (xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd) i *
        unitHeadSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ dd := by
    intro i
    simp only [headSlice, unitHeadSlice]
    rw [sum_wsplit3]
    have e1 : ∀ a c dd, insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂ x (i, W3 T₁ TI T₂ ((a, c), dd)) •
        Sl (T₁ ++ (TI ++ T₂)).length (W3 T₁ TI T₂ ((a, c), dd)) =
        (Su TI.length c * xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd (i, a)) •
          ((∑ b, Su (TI ++ T₂).length b • Sl (T₁ ++ (TI ++ T₂)).length ((σw T₁ (TI ++ T₂)).symm (a, b))) *
            ∑ a', Su T₁.length a' • Sl (T₁ ++ (TI ++ T₂)).length ((σw T₁ (TI ++ T₂)).symm (a', (σw TI T₂).symm (c, dd)))) := by
      intro a c dd
      change (gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ (W3 T₁ TI T₂ ((a, c), dd)) *
        x (i, gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ (W3 T₁ TI T₂ ((a, c), dd)))) • _ = _
      rw [gapWeight_wsplit3, gapDrop_wsplit3, ← hfac a ((σw TI T₂).symm (c, dd))]
      rfl
    simp only [e1]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun dd _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    generalize (∑ b, Su (TI ++ T₂).length b • Sl (T₁ ++ (TI ++ T₂)).length ((σw T₁ (TI ++ T₂)).symm (a, b))) = F
    simp only [Finset.mul_sum, Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c _ => ?_
    rw [show W3 T₁ TI T₂ ((a', c), dd) = (σw T₁ (TI ++ T₂)).symm (a', (σw TI T₂).symm (c, dd)) from rfl]
    rw [show Su TI.length c * xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd (i, a) * Su T₁.length a' =
      Su T₁.length a' * Su TI.length c * xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd (i, a) by ring]
  have hL : UC (T₁ ++ (TI ++ T₂)).length (insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂ x) =
      ∑ i, ∑ dd, Lk (T₁ ++ (TI ++ T₂)).length (Pi.single i 1) *
        (passedSlice (SP (T₁ ++ (TI ++ T₂)).length) (headSlice M xfer roots conj keep positive d hpc u T₁ (TI ++ T₂)
          (xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd) i) *
          unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd) := by
    rw [stringChartU_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS i, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dd _ => ?_
    rw [passedSlice_mul]
    rfl
  have hR : ∀ dd, UC (T₁ ++ (TI ++ T₂)).length (TV T₁ (TI ++ T₂) (xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd)) *
      unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd =
      ∑ i, Lk (T₁ ++ (TI ++ T₂)).length (Pi.single i 1) *
        (passedSlice (SP (T₁ ++ (TI ++ T₂)).length) (headSlice M xfer roots conj keep positive d hpc u T₁ (TI ++ T₂)
          (xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd) i) *
          unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd) := by
    intro dd
    rw [stringChartU_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [slices_tailUnitVec, Matrix.mul_assoc]
    rfl
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun dd _ => (hR dd).symm

/-- The uncut action of a vector of `T₁` with the unit on `T'` through the slices of its parts. -/
theorem stringChartU_tailUnitVec_eq {ι : Type} (T₁ T' : List ι) (z : LL k (zw T₁.length) → ℂ) :
    UC (T₁ ++ T').length (TV T₁ T' z) =
      ∑ i, Lk (T₁ ++ T').length (Pi.single i 1) *
        passedSlice (SP (T₁ ++ T').length) (headSlice M xfer roots conj keep positive d hpc u T₁ T' z i) := by
  rw [stringChartU_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slices_tailUnitVec]
  rfl

include hu hB in
/-- **A right action of `𝒩` through the word of `A`** on a vector of `A` with the unit on `B` is the left
multiplication on the right of its uncut action. -/
theorem stringChartU_tailUnit_rightAct {ι : Type} (A B : List ι) (w : Fin k → ℂ) (z : LL k (zw A.length) → ℂ) :
    UC (A ++ B).length (TV A B (SymPlGH.Paper.numberedRightAct (frobRegAlg R)
        (wordNumPass M xfer roots conj keep positive d lxfer hpc R A.length) w *ᵥ z)) =
      UC (A ++ B).length (TV A B z) * Lk (A ++ B).length w := by
  have hL := passLeft_of_passMul (frobRegAlg R) _ (frobRefPass_productLaw R (stringCarrier M xfer roots conj keep positive
    d lxfer hpc A.length))
  have hU := frobRefPass_unit R (stringCarrier M xfer roots conj keep positive d lxfer hpc A.length)
  have hr : UC A.length (SymPlGH.Paper.numberedRightAct (frobRegAlg R)
      (wordNumPass M xfer roots conj keep positive d lxfer hpc R A.length) w *ᵥ z) = UC A.length z * Lk A.length w :=
    liftChart_right (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU _ _
      (chart_string_natural M xfer roots conj keep positive d lxfer hpc R A.length) w z
  rw [stringChartU_tailUnit M xfer roots conj keep positive d lxfer hpc R hu hB,
    stringChartU_tailUnit M xfer roots conj keep positive d lxfer hpc R hu hB, hr, kron_one_numSplit A B,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The slices of the coordinate `c` of `T_I` and `d` of `T₂`, with the unit on `T₁`. -/
def gapSlice (u : (Z₀).L → ℂ) {ι : Type} (T₁ TI T₂ : List ι) (c : WL (zw TI.length)) (dd : WL (zw T₂.length)) :
    Matrix ((Tn) (T₁ ++ (TI ++ T₂)).length) ((Tn) (T₁ ++ (TI ++ T₂)).length) ℂ :=
  ∑ a, Su T₁.length a • Sl (T₁ ++ (TI ++ T₂)).length (W3 T₁ TI T₂ ((a, c), dd))

/-- **The uncut action of a vector `x′` of `T_I` placed in the gap, with the coordinate `d` on `T₂`.** -/
def insGapOp (u : (Z₀).L → ℂ) {ι : Type} (T₁ TI T₂ : List ι) (x' : LL k (zw TI.length) → ℂ) (dd : WL (zw T₂.length)) :
    Matrix (Fin k × (Tn) (T₁ ++ (TI ++ T₂)).length) (Fin k × (Tn) (T₁ ++ (TI ++ T₂)).length) ℂ :=
  ∑ c, Lk (T₁ ++ (TI ++ T₂)).length (fun m => x' (m, c)) *
    passedSlice (SP (T₁ ++ (TI ++ T₂)).length) (gapSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ c dd)

include hu hB in
/-- **The uncut action of `(1 ⊗ x′ ⊗ 1) x`** is `∑_d X_d Z_d`: the uncut action of the part of `x` at `d` with the
unit on `T_I T₂`, followed by that of `x′` placed in the gap with `d` on `T₂`. -/
theorem stringChartU_insVec_split {ι : Type} (T₁ TI T₂ : List ι) (x : LL k (zw (T₁ ++ T₂).length) → ℂ)
    (x' : LL k (zw TI.length) → ℂ) :
    UC (T₁ ++ (TI ++ T₂)).length (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x') =
      ∑ dd, UC (T₁ ++ (TI ++ T₂)).length (TV T₁ (TI ++ T₂) (xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd)) *
        insGapOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ x' dd := by
  have hfac := (sliceSplit_append M xfer roots conj keep positive d hpc hu hB (TI ++ T₂) T₁).factor
  have hS : ∀ i, ∑ h, insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x' (i, h) •
      Sl (T₁ ++ (TI ++ T₂)).length h =
      ∑ c, ∑ dd, headSlice M xfer roots conj keep positive d hpc u T₁ (TI ++ T₂)
          (SymPlGH.Paper.numberedRightAct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R
            T₁.length) (fun m => x' (m, c)) *ᵥ xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd) i *
        gapSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ c dd := by
    intro i
    rw [sum_wsplit3]
    have e1 : ∀ a c dd, insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x' (i, W3 T₁ TI T₂ ((a, c), dd)) •
        Sl (T₁ ++ (TI ++ T₂)).length (W3 T₁ TI T₂ ((a, c), dd)) =
        (SymPlGH.Paper.numberedRightAct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R
            T₁.length) (fun m => x' (m, c)) *ᵥ xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd) (i, a) •
          ((∑ b, Su (TI ++ T₂).length b • Sl (T₁ ++ (TI ++ T₂)).length ((σw T₁ (TI ++ T₂)).symm (a, b))) *
            gapSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ c dd) := by
      intro a c dd
      have hW : ∀ a', W3 T₁ TI T₂ ((a', c), dd) = (σw T₁ (TI ++ T₂)).symm (a', (σw TI T₂).symm (c, dd)) :=
        fun _ => rfl
      rw [insVec_wsplit3]
      unfold gapSlice
      simp only [hW]
      rw [← hfac a ((σw TI T₂).symm (c, dd))]
      rfl
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun dd _ => ?_
    unfold headSlice
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mul]
  have hL : UC (T₁ ++ (TI ++ T₂)).length (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x') =
      ∑ c, ∑ dd, UC (T₁ ++ (TI ++ T₂)).length (TV T₁ (TI ++ T₂)
          (SymPlGH.Paper.numberedRightAct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R
            T₁.length) (fun m => x' (m, c)) *ᵥ xPart M xfer roots conj keep positive d hpc T₁ T₂ x dd)) *
        passedSlice (SP (T₁ ++ (TI ++ T₂)).length) (gapSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ c dd) := by
    rw [stringChartU_eq_sum]
    simp only [stringChartU_tailUnitVec_eq, Finset.sum_mul, hS, map_sum, Finset.mul_sum, passedSlice_mul,
      Matrix.mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
  rw [hL]
  simp only [stringChartU_tailUnit_rightAct M xfer roots conj keep positive d lxfer hpc R hu hB, insGapOp,
    Finset.mul_sum, Matrix.mul_assoc]
  rw [Finset.sum_comm]

/-- The slices of the coordinate `c` of `T_I` with the unit on `T₁` and `T₂`. -/
def gapUnitSlice (u : (Z₀).L → ℂ) {ι : Type} (T₁ TI T₂ : List ι) (c : WL (zw TI.length)) :
    Matrix ((Tn) (T₁ ++ (TI ++ T₂)).length) ((Tn) (T₁ ++ (TI ++ T₂)).length) ℂ :=
  ∑ a, Su T₁.length a • ∑ dd, Su T₂.length dd • Sl (T₁ ++ (TI ++ T₂)).length (W3 T₁ TI T₂ ((a, c), dd))

include hu hB in
/-- **The gap operator factors through the unit on `T₂`**: `Z_d = Ŷ A_d`. -/
theorem insGapOp_factor {ι : Type} (T₁ TI T₂ : List ι) (x' : LL k (zw TI.length) → ℂ) (dd : WL (zw T₂.length)) :
    insGapOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ x' dd =
      (∑ c, Lk (T₁ ++ (TI ++ T₂)).length (fun m => x' (m, c)) *
        passedSlice (SP (T₁ ++ (TI ++ T₂)).length) (gapUnitSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ c)) *
      unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd := by
  have hfac := (sliceSplit_append3 M xfer roots conj keep positive d hpc hu hB TI T₂ T₁).factor
  have hg : ∀ c, gapSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ c dd =
      gapUnitSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ c *
        unitHeadSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ dd := by
    intro c
    unfold gapSlice gapUnitSlice unitHeadSlice
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mul, hfac (a, c) dd, Fintype.sum_prod_type]
  unfold insGapOp unitHeadOp
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hg, passedSlice_mul, Matrix.mul_assoc]

include hu hB in
/-- The slices of the unit word of `T₁ T_I T₂`, as the coordinates of `T₂` with the unit on `T₁ T_I`. -/
theorem unitHeadSlice_sum {ι : Type} (T₁ TI T₂ : List ι) :
    ∑ dd, Su T₂.length dd • unitHeadSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ dd = 1 := by
  rw [← stringSlices_unitWord M xfer roots conj keep positive d hpc hu hB (T₁ ++ (TI ++ T₂)).length, sum_wsplit3]
  unfold unitHeadSlice
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun dd _ => ?_
  have hsu : Su (T₁ ++ (TI ++ T₂)).length (W3 T₁ TI T₂ ((a, c), dd)) =
      Su T₂.length dd * (Su T₁.length a * Su TI.length c) := by
    rw [show W3 T₁ TI T₂ ((a, c), dd) = (σw T₁ (TI ++ T₂)).symm (a, (σw TI T₂).symm (c, dd)) from rfl,
      stringUnitVec_wsplit, stringUnitVec_wsplit]
    ring
  rw [hsu]

include hu hB in
/-- **The uncut action of the vector of `T_I` placed in the gap, with the unit on `T₁ T₂`**, is `Ŷ`. -/
theorem stringChartU_insVec_unit {ι : Type} (T₁ TI T₂ : List ι) (x' : LL k (zw TI.length) → ℂ) :
    UC (T₁ ++ (TI ++ T₂)).length (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂
        (chartPure (frobRegAlg R).unit (Su (T₁ ++ T₂).length)) x') =
      ∑ c, Lk (T₁ ++ (TI ++ T₂)).length (fun m => x' (m, c)) *
        passedSlice (SP (T₁ ++ (TI ++ T₂)).length) (gapUnitSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ c) := by
  have hx : ∀ dd, TV T₁ (TI ++ T₂) (xPart M xfer roots conj keep positive d hpc T₁ T₂
      (chartPure (frobRegAlg R).unit (Su (T₁ ++ T₂).length)) dd) =
      Su T₂.length dd • TV T₁ (TI ++ T₂) (chartPure (frobRegAlg R).unit (Su T₁.length)) := by
    intro dd
    funext ⟨i, V⟩
    simp only [tailUnitVec, xPart, chartPure, stringUnitVec_wsplit, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : UC (T₁ ++ (TI ++ T₂)).length (TV T₁ (TI ++ T₂) (chartPure (frobRegAlg R).unit (Su T₁.length))) = 1 := by
    rw [stringChartU_tailUnit M xfer roots conj keep positive d lxfer hpc R hu hB, stringChartU_chartPure_unit,
      stringSlices_unitWord M xfer roots conj keep positive d hpc hu hB, passedSlice_one, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  rw [stringChartU_insVec_split M xfer roots conj keep positive d lxfer hpc R hu hB]
  simp only [hx, map_smul, h1, Matrix.smul_mul, Matrix.one_mul,
    insGapOp_factor M xfer roots conj keep positive d lxfer hpc R hu hB, ← Matrix.mul_smul, ← Finset.mul_sum]
  unfold unitHeadOp
  rw [show (∑ i, Su T₂.length i • passedSlice (SP (T₁ ++ (TI ++ T₂)).length)
      (unitHeadSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ i)) =
      passedSlice (SP (T₁ ++ (TI ++ T₂)).length)
        (∑ i, Su T₂.length i • unitHeadSlice M xfer roots conj keep positive d hpc u T₁ TI T₂ i) by
      rw [map_sum]; simp only [map_smul],
    unitHeadSlice_sum M xfer roots conj keep positive d hpc hu hB, passedSlice_one, Matrix.mul_one]

end SymPlGH.Paper.Section15Steps
