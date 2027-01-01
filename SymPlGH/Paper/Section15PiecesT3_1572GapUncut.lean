module

public import SymPlGH.Paper.Section15PiecesT3_1572GapCons
public import SymPlGH.Paper.Section15PiecesChartUncutInside
public import SymPlGH.Paper.Section15PiecesChartStringNatural
public import SymPlGH.Paper.Section15PiecesChart1572

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the exterior gap law for the uncut action

* `liftChart_passRight`: the uncut chart of a letter is right-linear;
* `gap_cons_uncut`: the step of the exterior gap law for the uncut action `stringChartU`, by induction on `T₁`.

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

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

/-! ### The step of the exterior gap law for the uncut action -/

/-- **The uncut chart of a letter is right-linear**: carried past the doubled wire it commutes with the right
multiplications. -/
theorem liftChart_passRight (a : Fin k × (Z₀).L → ℂ) (w : Fin k → ℂ) :
    cP * liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ a * (cP)ᴴ *
        ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) =
      ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) *
        (cP * liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ a * (cP)ᴴ) := by
  have hT' : liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ a * numRight M xfer roots conj keep positive d lxfer hpc R w =
      numRight M xfer roots conj keep positive d lxfer hpc R w * liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ a :=
    balancedCore_chartCore_comm_numRight M xfer roots conj keep positive d lxfer hpc R a w
  rw [numRight_eq_conj] at hT'
  obtain ⟨h1, h2⟩ := R.carrierPass_unitary (V₀)
  calc cP * liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ a * (cP)ᴴ *
        ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w)
      = cP * (liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ a *
          ((cP)ᴴ * ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * cP)) * (cP)ᴴ := by
        simp only [Matrix.mul_assoc]; rw [h2, Matrix.mul_one]
    _ = cP * (((cP)ᴴ * ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * cP) *
          liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ a) * (cP)ᴴ := by rw [hT']
    _ = _ := by
        simp only [← Matrix.mul_assoc]; rw [h2, Matrix.one_mul]

/-- `ι` of a unit vector, as a combination of unit vectors. -/
theorem insUnit_unitVecW' {ι : Type} (T₁ TI T₂ : List ι) (w : WL (zw (T₁ ++ T₂).length)) :
    insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂
        (unitVecW M xfer roots conj keep positive d lxfer hpc R _ w) =
      ∑ V, (if gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V = w then
          gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V else 0) •
        unitVecW M xfer roots conj keep positive d lxfer hpc R _ V := by
  rw [insUnit_unitVecW]
  funext p
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  split_ifs <;> simp

include hu in
/-- **The step of the exterior gap law for the uncut action** (Lemma 15.76): if the insertion `J′` after `T₁` is
left-linear and passes the uncut actions on `T₁ T₂` to those on `T₁ T_I T₂` with the unit of `𝖠₀` inserted on the
letters of `T_I`, so does the insertion after `x T₁`. -/
theorem gap_cons_uncut (x : Cs.X pieceSort) (T₁ TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ)
    (hJ : LeftLinStr (frobRegAlg R) (A := T₁ ++ (TI ++ T₂)) (B := T₁ ++ ([] ++ T₂)) (insJM (cP) T₁ TI T₂ a))
    (IH : ∀ v, insJM (cP) T₁ TI T₂ a * UC (T₁ ++ T₂).length v =
      UC (T₁ ++ (TI ++ T₂)).length (insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂ v) *
        insJM (cP) T₁ TI T₂ a)
    (v : LL k (zw ((x :: T₁) ++ T₂).length) → ℂ) :
    insJM (cP) (x :: T₁) TI T₂ a * UC ((x :: T₁) ++ T₂).length v =
      UC ((x :: T₁) ++ (TI ++ T₂)).length (insUnit M xfer roots conj keep positive d hpc u (x :: T₁) TI T₂ v) *
        insJM (cP) (x :: T₁) TI T₂ a := by
  obtain ⟨hc1, hc2⟩ := R.carrierPass_unitary (V₀)
  set J' := insJM (cP) T₁ TI T₂ a with hJ'
  set LCu := fun (l : (Z₀).L) (w : WL (zw (T₁ ++ T₂).length)) =>
    liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ (fun p => if p.2 = l then v (p.1, (l, w)) else 0) with hLCu
  have hL : ∀ (l : (Z₀).L) (w : WL (zw (T₁ ++ T₂).length)),
      passOver (cP) J' * (LCu l w ⊗ₖ
        (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length)) (strType q (doubledWord (T₁ ++ T₂).length)) ℂ)) =
      (LCu l w ⊗ₖ
        (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
          (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) * passOver (cP) J' := fun l w =>
    (passOver_interchange (frobRegAlg R) hc1 hc2 hc1 hc2
      (liftChart_passRight M xfer roots conj keep positive d lxfer hpc R _) hJ).symm
  have hK : ∀ w'' : WL (zw (T₁ ++ T₂).length),
      J' * UC (T₁ ++ T₂).length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ w'') =
        ∑ W'', (if gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ W'' = w'' then
          gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ W'' else 0) •
          (UC (T₁ ++ (TI ++ T₂)).length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ W'') * J') := by
    intro w''
    rw [IH, insUnit_unitVecW', map_sum, Matrix.sum_mul]
    simp only [map_smul, Matrix.smul_mul]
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
    (fun w'' => UC (T₁ ++ T₂).length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ w''))
    (fun W'' => UC (T₁ ++ (TI ++ T₂)).length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ W''))
    LCu hL hK hP
  have hcoef : ∀ (l : (Z₀).L) (V : WL (zw (T₁ ++ (TI ++ T₂)).length)),
      liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀
          (fun p => if p.2 = l then insUnit M xfer roots conj keep positive d hpc u (x :: T₁) TI T₂ v (p.1, (l, V))
            else 0) =
        gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V •
          LCu l (gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V) := by
    intro l V
    rw [hLCu, ← map_smul]
    congr 1
    funext p
    change (if p.2 = l then gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ V *
      v (p.1, (l, gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ V)) else 0) = _
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  unfold insJM at hJ' ⊢
  change (passOver (cP) J').submatrix (doubledSplit (T₁ ++ (TI ++ T₂)).length) (doubledSplit (T₁ ++ T₂).length) *
      UC ((T₁ ++ T₂).length + 1) v =
    UC ((T₁ ++ (TI ++ T₂)).length + 1) (insUnit M xfer roots conj keep positive d hpc u (x :: T₁) TI T₂ v) *
      (passOver (cP) J').submatrix (doubledSplit (T₁ ++ (TI ++ T₂)).length) (doubledSplit (T₁ ++ T₂).length)
  rw [chart_uncut_succ, chart_uncut_succ]
  refine (Matrix.submatrix_mul_equiv _ _ _ (doubledSplit (T₁ ++ T₂).length) _).trans ?_
  refine Eq.trans ?_ (Matrix.submatrix_mul_equiv _ _ _ (doubledSplit (T₁ ++ (TI ++ T₂)).length) _).symm
  refine congrArg (fun X => Matrix.submatrix X (doubledSplit (T₁ ++ (TI ++ T₂)).length)
    (doubledSplit (T₁ ++ T₂).length)) ?_
  simp only [hcoef]
  exact core

end SymPlGH.Paper.Section15Steps
