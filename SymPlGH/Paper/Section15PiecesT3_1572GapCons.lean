module

public import SymPlGH.Paper.Section15PiecesT3_1572GapDefs
public import SymPlGH.Paper.Section15PiecesT3_1572GapAlg

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the exterior gap law

* `stringChartCore_sum`: the chart `P̂_T` of a string is linear in the vector;
* `insUnit_unitVecW`: `ι` of a unit vector;
* `passBlockDW_gap`: the unit of `𝖠₀` passes the doubled wire inside a word, so the blocks of the passage of the word
  of `T₁ T_I T₂`, weighted by the unit on the letters of `T_I`, are those of the word of `T₁ T₂`.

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

/-! ### Linearity of the chart of a string -/

/-- The chart of a letter is linear in its coefficient. -/
theorem letterChart_sum (x : Cs.X pieceSort) {n : Type} [Fintype n] (a : n → ℂ) (g : n → Fin k → ℂ) (l : (Z₀).L) :
    LC x (fun i => ∑ j, a j * g j i) l = ∑ j, a j • LC x (g j) l := by
  unfold letterChart
  have h : (fun p : Fin k × (Z₀).L => if p.2 = l then ∑ j, a j * g j p.1 else 0) =
      ∑ j, a j • (fun p : Fin k × (Z₀).L => if p.2 = l then g j p.1 else 0) := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [h, map_sum]
  simp only [map_smul]

theorem leftMulR_finsum {n : Type} [Fintype n] (a : n → ℂ) (f : n → Fin k → ℂ) :
    leftMulR (frobRegAlg R) (fun i => ∑ j, a j * f j i) = ∑ j, a j • leftMulR (frobRegAlg R) (f j) := by
  ext i b
  simp only [leftMulR, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **The chart `P̂_T` of a string is linear in the vector.** -/
theorem stringChartCore_sum (xs : List (Cs.X pieceSort)) {n : Type} [Fintype n] (a : n → ℂ)
    (f : n → LL k (zw xs.length) → ℂ) :
    SC xs (fun p => ∑ j, a j * f j p) = ∑ j, a j • SC xs (f j) := by
  cases xs with
  | nil =>
    simp only [stringChartCore]
    rw [leftMulR_finsum, gap_finsum_kron]
    simp only [Matrix.smul_kronecker]
  | cons x xs =>
    simp only [stringChartCore]
    rw [← gap_submatrix_smul_sum]
    refine congrArg (fun X => Matrix.submatrix X (doubledSplit xs.length) (doubledSplit xs.length)) ?_
    simp only [letterChart_sum, gap_finsum_kron, Matrix.smul_kronecker, Matrix.sum_mul, Matrix.smul_mul,
      Finset.smul_sum]
    exact (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm

/-! ### The unit inserted in the gap, on the unit vectors and on the coefficients -/

/-- `ι` of a unit vector `1 ⊗ e_w` is the combination of the unit vectors `1 ⊗ e_{W}` over `w`, weighted by the unit. -/
theorem insUnit_unitVecW {ι : Type} (u : (Z₀).L → ℂ) (T₁ TI T₂ : List ι) (w : WL (zw (T₁ ++ T₂).length)) :
    insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂
        (unitVecW M xfer roots conj keep positive d lxfer hpc R _ w) =
      fun p => ∑ V, (if gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V = w then
          gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V else 0) *
        unitVecW M xfer roots conj keep positive d lxfer hpc R _ V p := by
  funext p
  simp only [insUnit, unitVecW]
  rw [Finset.sum_eq_single p.2]
  · by_cases h : gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ p.2 = w <;> simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-! ### The passage of the word through the doubled wire, with the unit in the gap -/

/-- The block of the passage of a word `B :: U` through the doubled wire, letter by letter. -/
theorem passBlockDW_cons (B : LiftObj M xfer roots conj keep positive d hpc)
    (U : List (LiftObj M xfer roots conj keep positive d hpc)) (l l' : B.L) (w w' : WL U)
    (y y' : strType q [false, true]) :
    passBlockDW M xfer roots conj keep positive d hpc (B :: U) (l, w) (l', w') y y' =
      ∑ y'', bundlePassB M xfer roots conj keep positive d B [false, true] (y, l') (l, y'') *
        passBlockDW M xfer roots conj keep positive d hpc U w w' y'' y' := by
  simp only [passBlockDW, liftWordPassDW, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- The coordinates of the word of `(z :: T) ++ T′` as those of the first letter and of the rest. -/
def zwConsE {ι : Type} (z : ι) (T T' : List ι) :
    (Z₀).L × WL (zw (T ++ T').length) ≃ WL (zw ((z :: T) ++ T').length) := Equiv.refl _

theorem passBlockDW_consE {ι : Type} (z : ι) (T T' : List ι) (l l' : (Z₀).L) (w w' : WL (zw (T ++ T').length))
    (y y' : strType q [false, true]) :
    passBlockDW M xfer roots conj keep positive d hpc (zw ((z :: T) ++ T').length)
        (zwConsE M xfer roots conj keep positive d hpc z T T' (l, w))
        (zwConsE M xfer roots conj keep positive d hpc z T T' (l', w')) y y' =
      ∑ y'', bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l') (l, y'') *
        passBlockDW M xfer roots conj keep positive d hpc (zw (T ++ T').length) w w' y'' y' :=
  passBlockDW_cons M xfer roots conj keep positive d hpc (Z₀) (zw (T ++ T').length) l l' w w' y y'

theorem gapDropI_consE {ι : Type} (T₂ : List ι) (z : ι) (TI : List ι) (p : (Z₀).L × WL (zw (TI ++ T₂).length)) :
    gapDropI M xfer roots conj keep positive d hpc T₂ (z :: TI) (zwConsE M xfer roots conj keep positive d hpc z TI T₂ p) =
      gapDropI M xfer roots conj keep positive d hpc T₂ TI p.2 := rfl

theorem gapWeightI_consE {ι : Type} (u : (Z₀).L → ℂ) (T₂ : List ι) (z : ι) (TI : List ι)
    (p : (Z₀).L × WL (zw (TI ++ T₂).length)) :
    gapWeightI M xfer roots conj keep positive d hpc u T₂ (z :: TI)
        (zwConsE M xfer roots conj keep positive d hpc z TI T₂ p) =
      u p.1 * gapWeightI M xfer roots conj keep positive d hpc u T₂ TI p.2 := rfl

theorem gapDrop_consE {ι : Type} (TI T₂ : List ι) (z : ι) (T₁ : List ι)
    (p : (Z₀).L × WL (zw (T₁ ++ (TI ++ T₂)).length)) :
    gapDrop M xfer roots conj keep positive d hpc TI T₂ (z :: T₁)
        (zwConsE M xfer roots conj keep positive d hpc z T₁ (TI ++ T₂) p) =
      zwConsE M xfer roots conj keep positive d hpc z T₁ T₂
        (p.1, gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ p.2) := rfl

theorem gapWeight_consE {ι : Type} (u : (Z₀).L → ℂ) (TI T₂ : List ι) (z : ι) (T₁ : List ι)
    (p : (Z₀).L × WL (zw (T₁ ++ (TI ++ T₂)).length)) :
    gapWeight M xfer roots conj keep positive d hpc u TI T₂ (z :: T₁)
        (zwConsE M xfer roots conj keep positive d hpc z T₁ (TI ++ T₂) p) =
      gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ p.2 := rfl

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

set_option maxHeartbeats 2000000 in
include hu in
/-- **The unit passes the doubled wire inside a word**: the blocks of the passage of the word of `T_I T₂`, weighted
by the unit on the letters of `T_I`, are those of the word of `T₂`. -/
theorem passBlockDW_gapI {ι : Type} (T₂ : List ι) : ∀ (TI : List ι) (w : WL (zw T₂.length))
    (W'' : WL (zw (TI ++ T₂).length)) (y y' : strType q [false, true]),
    ∑ V, (if gapDropI M xfer roots conj keep positive d hpc T₂ TI V = w then
        gapWeightI M xfer roots conj keep positive d hpc u T₂ TI V else 0) *
      passBlockDW M xfer roots conj keep positive d hpc (zw (TI ++ T₂).length) V W'' y y' =
    gapWeightI M xfer roots conj keep positive d hpc u T₂ TI W'' *
      passBlockDW M xfer roots conj keep positive d hpc (zw T₂.length) w
        (gapDropI M xfer roots conj keep positive d hpc T₂ TI W'') y y' := by
  intro TI
  induction TI with
  | nil =>
    intro w W'' y y'
    change ∑ V : WL (zw T₂.length), (if V = w then (1 : ℂ) else 0) *
      passBlockDW M xfer roots conj keep positive d hpc (zw T₂.length) V W'' y y' =
      1 * passBlockDW M xfer roots conj keep positive d hpc (zw T₂.length) w W'' y y'
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | cons z TI ihTI =>
    intro w W'' y y'
    obtain ⟨⟨l'', W₀⟩, rfl⟩ := (zwConsE M xfer roots conj keep positive d hpc z TI T₂).surjective W''
    have ih := ihTI w W₀
    rw [← (zwConsE M xfer roots conj keep positive d hpc z TI T₂).sum_comp, Fintype.sum_prod_type]
    simp only [gapDropI_consE M xfer roots conj keep positive d hpc T₂ z TI,
      gapWeightI_consE M xfer roots conj keep positive d hpc u T₂ z TI,
      passBlockDW_consE M xfer roots conj keep positive d hpc z TI T₂, Finset.mul_sum]
    have step : ∀ (l : (Z₀).L) (V : WL (zw (TI ++ T₂).length)) (y'' : strType q [false, true]),
        (if gapDropI M xfer roots conj keep positive d hpc T₂ TI V = w then
          u l * gapWeightI M xfer roots conj keep positive d hpc u T₂ TI V else 0) *
          (bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') *
            passBlockDW M xfer roots conj keep positive d hpc (zw (TI ++ T₂).length) V W₀ y'' y') =
        (u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'')) *
          ((if gapDropI M xfer roots conj keep positive d hpc T₂ TI V = w then
            gapWeightI M xfer roots conj keep positive d hpc u T₂ TI V else 0) *
          passBlockDW M xfer roots conj keep positive d hpc (zw (TI ++ T₂).length) V W₀ y'' y') := by
      intro l V y''; split_ifs <;> ring
    simp only [step]
    have e1 : ∀ l : (Z₀).L, (∑ V : WL (zw (TI ++ T₂).length), ∑ y'' : strType q [false, true],
        (u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'')) *
          ((if gapDropI M xfer roots conj keep positive d hpc T₂ TI V = w then
            gapWeightI M xfer roots conj keep positive d hpc u T₂ TI V else 0) *
          passBlockDW M xfer roots conj keep positive d hpc (zw (TI ++ T₂).length) V W₀ y'' y')) =
        ∑ y'' : strType q [false, true],
          (u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'')) *
          (gapWeightI M xfer roots conj keep positive d hpc u T₂ TI W₀ *
            passBlockDW M xfer roots conj keep positive d hpc (zw T₂.length) w
              (gapDropI M xfer roots conj keep positive d hpc T₂ TI W₀) y'' y') := by
      intro l
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y'' _ => ?_
      rw [← Finset.mul_sum, ih y'' y']
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hu]
    rw [Finset.sum_eq_single y]
    · simp only [if_true]
      ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp

set_option maxHeartbeats 2000000 in
include hu in
/-- **The unit passes the doubled wire inside a word**, with the gap after `T₁`. -/
theorem passBlockDW_gap {ι : Type} (TI T₂ : List ι) : ∀ (T₁ : List ι) (w : WL (zw (T₁ ++ T₂).length))
    (W'' : WL (zw (T₁ ++ (TI ++ T₂)).length)) (y y' : strType q [false, true]),
    ∑ V, (if gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V = w then
        gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V else 0) *
      passBlockDW M xfer roots conj keep positive d hpc (zw (T₁ ++ (TI ++ T₂)).length) V W'' y y' =
    gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ W'' *
      passBlockDW M xfer roots conj keep positive d hpc (zw (T₁ ++ T₂).length) w
        (gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ W'') y y' := by
  intro T₁
  induction T₁ with
  | nil => exact passBlockDW_gapI M xfer roots conj keep positive d hpc hu T₂ TI
  | cons z T₁ ihT =>
    intro w W'' y y'
    obtain ⟨⟨l₀, w₀⟩, rfl⟩ := (zwConsE M xfer roots conj keep positive d hpc z T₁ T₂).surjective w
    obtain ⟨⟨l'', W₀⟩, rfl⟩ := (zwConsE M xfer roots conj keep positive d hpc z T₁ (TI ++ T₂)).surjective W''
    have ih := ihT w₀ W₀
    rw [← (zwConsE M xfer roots conj keep positive d hpc z T₁ (TI ++ T₂)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single l₀]
    · simp only [gapDrop_consE M xfer roots conj keep positive d hpc TI T₂ z T₁,
        gapWeight_consE M xfer roots conj keep positive d hpc u TI T₂ z T₁,
        passBlockDW_consE M xfer roots conj keep positive d hpc z T₁ (TI ++ T₂),
        passBlockDW_consE M xfer roots conj keep positive d hpc z T₁ T₂, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
        true_and, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y'' _ => ?_
      have e : ∀ V : WL (zw (T₁ ++ (TI ++ T₂)).length),
          (if gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V = w₀ then
            gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V else 0) *
            (bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l₀, y'') *
              passBlockDW M xfer roots conj keep positive d hpc (zw (T₁ ++ (TI ++ T₂)).length) V W₀ y'' y') =
          bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l₀, y'') *
            ((if gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V = w₀ then
              gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V else 0) *
            passBlockDW M xfer roots conj keep positive d hpc (zw (T₁ ++ (TI ++ T₂)).length) V W₀ y'' y') := by
        intro V; ring
      simp only [e, ← Finset.mul_sum, ih]
      ring
    · intro b _ hb
      simp only [gapDrop_consE M xfer roots conj keep positive d hpc TI T₂ z T₁, Equiv.apply_eq_iff_eq,
        Prod.mk.injEq, hb, false_and, ite_false, zero_mul, Finset.sum_const_zero]
    · simp

/-! ### The step of the exterior gap law -/

/-- **The chart of a letter is right-linear**: carried past the doubled wire it commutes with the right
multiplications. -/
theorem letterChart_passRight (x : Cs.X pieceSort) (a : Fin k → ℂ) (l : (Z₀).L) (w : Fin k → ℂ) :
    cP * LC x a l * (cP)ᴴ * ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) =
      ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * (cP * LC x a l * (cP)ᴴ) := by
  have hLP := pieceLabelProjections M xfer roots conj keep positive d lxfer hpc R
  have hid : pieceProj M xfer roots conj keep positive d lxfer hpc R x *
      pieceProj M xfer roots conj keep positive d lxfer hpc R x = pieceProj M xfer roots conj keep positive d lxfer hpc R x := by
    have h := hLP.2.1 x x
    rwa [if_pos rfl] at h
  have hT := (balancedChart_mem R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    (SymPlGH.Evaluation.Odd.Codes.placeSlice (chartAction M xfer roots conj keep positive d hpc))
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x) hid
    (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x)
    (fun p => if p.2 = l then a p.1 else 0)).2.2 w
  have hT' : LC x a l * numRight M xfer roots conj keep positive d lxfer hpc R w =
      numRight M xfer roots conj keep positive d lxfer hpc R w * LC x a l := hT
  rw [numRight_eq_conj] at hT'
  obtain ⟨h1, h2⟩ := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  calc cP * LC x a l * (cP)ᴴ * ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w)
      = cP * (LC x a l * ((cP)ᴴ * ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * cP)) *
          (cP)ᴴ := by
        simp only [Matrix.mul_assoc]; rw [h2, Matrix.mul_one]
    _ = cP * (((cP)ᴴ * ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * cP) * LC x a l) *
          (cP)ᴴ := by rw [hT']
    _ = _ := by
        simp only [← Matrix.mul_assoc]; rw [h2, Matrix.one_mul]

include hu in
/-- **The step of the exterior gap law** (Lemma 15.76): if the insertion `J′` after `T₁` is left-linear and passes
the charts of the strings `T₁ T₂` to those of `T₁ T_I T₂` with the unit of `𝖠₀` inserted on the letters of `T_I`, so
does the insertion after `x T₁`. -/
theorem gap_cons (x : Cs.X pieceSort) (T₁ TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ)
    (hJ : LeftLinStr (frobRegAlg R) (A := T₁ ++ (TI ++ T₂)) (B := T₁ ++ ([] ++ T₂)) (insJM (cP) T₁ TI T₂ a))
    (IH : ∀ v, insJM (cP) T₁ TI T₂ a * SC (T₁ ++ T₂) v =
      SC (T₁ ++ (TI ++ T₂)) (insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂ v) * insJM (cP) T₁ TI T₂ a)
    (v : LL k (zw ((x :: T₁) ++ T₂).length) → ℂ) :
    insJM (cP) (x :: T₁) TI T₂ a * SC ((x :: T₁) ++ T₂) v =
      SC ((x :: T₁) ++ (TI ++ T₂)) (insUnit M xfer roots conj keep positive d hpc u (x :: T₁) TI T₂ v) *
        insJM (cP) (x :: T₁) TI T₂ a := by
  obtain ⟨hc1, hc2⟩ := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  set J' := insJM (cP) T₁ TI T₂ a with hJ'
  have hL : ∀ (l : (Z₀).L) (w : WL (zw (T₁ ++ T₂).length)),
      passOver (cP) J' * (LC x (fun i => v (i, (l, w))) l ⊗ₖ
        (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length)) (strType q (doubledWord (T₁ ++ T₂).length)) ℂ)) =
      (LC x (fun i => v (i, (l, w))) l ⊗ₖ
        (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
          (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) * passOver (cP) J' := fun l w =>
    (passOver_interchange (frobRegAlg R) hc1 hc2 hc1 hc2
      (letterChart_passRight M xfer roots conj keep positive d lxfer hpc R x _ l) hJ).symm
  have hK : ∀ w'' : WL (zw (T₁ ++ T₂).length),
      J' * SC (T₁ ++ T₂) (unitVecW M xfer roots conj keep positive d lxfer hpc R _ w'') =
        ∑ W'', (if gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ W'' = w'' then
          gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ W'' else 0) •
          (SC (T₁ ++ (TI ++ T₂)) (unitVecW M xfer roots conj keep positive d lxfer hpc R _ W'') * J') := by
    intro w''
    rw [IH, insUnit_unitVecW, stringChartCore_sum, Matrix.sum_mul]
    simp only [Matrix.smul_mul]
  have hP : ∀ (w : WL (zw (T₁ ++ T₂).length)) (W'' : WL (zw (T₁ ++ (TI ++ T₂)).length)),
      ∑ V, (if gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V = w then
          gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V else 0) •
        passBlockDW M xfer roots conj keep positive d hpc (zw (T₁ ++ (TI ++ T₂)).length) V W'' =
      gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ W'' •
        passBlockDW M xfer roots conj keep positive d hpc (zw (T₁ ++ T₂).length) w
          (gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ W'') := by
    intro w W''
    ext y y'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact passBlockDW_gap M xfer roots conj keep positive d hpc hu TI T₂ T₁ w W'' y y'
  have core := afterWord_gap hc2 J'
    (passBlockDW M xfer roots conj keep positive d hpc (zw (T₁ ++ T₂).length))
    (passBlockDW M xfer roots conj keep positive d hpc (zw (T₁ ++ (TI ++ T₂)).length))
    (gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁) (gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁)
    (fun w'' => SC (T₁ ++ T₂) (unitVecW M xfer roots conj keep positive d lxfer hpc R _ w''))
    (fun W'' => SC (T₁ ++ (TI ++ T₂)) (unitVecW M xfer roots conj keep positive d lxfer hpc R _ W''))
    (fun l w => LC x (fun i => v (i, (l, w))) l) hL hK hP
  have hcoef : ∀ (l : (Z₀).L) (V : WL (zw (T₁ ++ (TI ++ T₂)).length)),
      LC x (fun i => insUnit M xfer roots conj keep positive d hpc u (x :: T₁) TI T₂ v (i, (l, V))) l =
        gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V •
          LC x (fun i => v (i, (l, gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V))) l := by
    intro l V
    change LC x (fun i => gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V *
      v (i, (l, gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V))) l = _
    have h := letterChart_sum M xfer roots conj keep positive d lxfer hpc R x (n := Unit)
      (fun _ => gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V)
      (fun _ i => v (i, (l, gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V))) l
    simpa using h
  unfold insJM at hJ' ⊢
  change (passOver (cP) J').submatrix (doubledSplit (T₁ ++ (TI ++ T₂)).length) (doubledSplit (T₁ ++ T₂).length) *
      SC (x :: (T₁ ++ T₂)) v =
    SC (x :: (T₁ ++ (TI ++ T₂))) (insUnit M xfer roots conj keep positive d hpc u (x :: T₁) TI T₂ v) *
      (passOver (cP) J').submatrix (doubledSplit (T₁ ++ (TI ++ T₂)).length) (doubledSplit (T₁ ++ T₂).length)
  simp only [stringChartCore]
  refine (Matrix.submatrix_mul_equiv _ _ _ (doubledSplit (T₁ ++ T₂).length) _).trans ?_
  refine Eq.trans ?_ (Matrix.submatrix_mul_equiv _ _ _ (doubledSplit (T₁ ++ (TI ++ T₂)).length) _).symm
  refine congrArg (fun X => Matrix.submatrix X (doubledSplit (T₁ ++ (TI ++ T₂)).length)
    (doubledSplit (T₁ ++ T₂).length)) ?_
  simp only [hcoef]
  exact core

end SymPlGH.Paper.Section15Steps
