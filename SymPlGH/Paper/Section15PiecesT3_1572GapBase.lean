module

public import SymPlGH.Paper.Section15PiecesT3_1572GapUncut
public import SymPlGH.Paper.Section15PiecesT3_1572GapNest
public import SymPlGH.Paper.Section15PiecesT3_1572GapArc

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the uncut action with the unit in the gap

* `slI`, `stringSlices_gapI`: the slices of the word of `T_I T₂` with the unit of `𝖠₀` on the letters of `T_I`.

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

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

variable (hB : ∑ l, u l • B₀ l = 1)

/-! ### The slices of the string with the unit of `𝖠₀` on the letters of `T_I` -/

/-- **The action of a coordinate of the word of `T₂` on the string `T_I T₂`**: the coordinate passes the doubled
wires of `T_I` one after the other and acts on `T₂`. -/
def slI {ι : Type} (T₂ : List ι) : (TI : List ι) → WL (zw T₂.length) →
    Matrix (strType q (doubledWord (TI ++ T₂).length)) (strType q (doubledWord (TI ++ T₂).length)) ℂ
  | [], h => Sl T₂.length h
  | _ :: TI, h => (∑ h', PBw (zw T₂.length) h h' ⊗ₖ slI T₂ TI h').submatrix
      (strAppendEquiv [false, true] (doubledWord (TI ++ T₂).length))
      (strAppendEquiv [false, true] (doubledWord (TI ++ T₂).length))

theorem stringSlices_consE {ι : Type} (z : ι) (T T' : List ι) (l : (Z₀).L) (w : WL (zw (T ++ T').length)) :
    Sl ((z :: T) ++ T').length (zwConsE M xfer roots conj keep positive d hpc z T T' (l, w)) =
      (∑ w', (B₀ l * PBw (zw (T ++ T').length) w w') ⊗ₖ Sl (T ++ T').length w').submatrix
        (strAppendEquiv [false, true] (doubledWord (T ++ T').length))
        (strAppendEquiv [false, true] (doubledWord (T ++ T').length)) := rfl

include hu in
/-- The blocks of the passage of the word of `T_I T₂`, weighted by the unit on the letters of `T_I`, as matrices. -/
theorem passBlockDW_gapI_mat {ι : Type} (T₂ TI : List ι) (w : WL (zw T₂.length)) (W'' : WL (zw (TI ++ T₂).length)) :
    ∑ V, (if gapDropI M xfer roots conj keep positive d hpc T₂ TI V = w then
        gapWeightI M xfer roots conj keep positive d hpc u T₂ TI V else 0) • PBw (zw (TI ++ T₂).length) V W'' =
      gapWeightI M xfer roots conj keep positive d hpc u T₂ TI W'' •
        PBw (zw T₂.length) w (gapDropI M xfer roots conj keep positive d hpc T₂ TI W'') := by
  ext y y'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact passBlockDW_gapI M xfer roots conj keep positive d hpc hu T₂ TI w W'' y y'

set_option maxHeartbeats 2000000 in
include hu hB in
/-- **The slices with the unit of `𝖠₀` inserted on the letters of `T_I`** are those of the word of `T₂` passing the
doubled wires of `T_I`. -/
theorem stringSlices_gapI {ι : Type} (T₂ : List ι) : ∀ (TI : List ι) (h : WL (zw T₂.length)),
    ∑ H, (if gapDropI M xfer roots conj keep positive d hpc T₂ TI H = h then
        gapWeightI M xfer roots conj keep positive d hpc u T₂ TI H else 0) • Sl (TI ++ T₂).length H =
      slI M xfer roots conj keep positive d hpc T₂ TI h := by
  intro TI
  induction TI with
  | nil =>
    intro h
    change ∑ H : WL (zw T₂.length), (if H = h then (1 : ℂ) else 0) • Sl T₂.length H = Sl T₂.length h
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | cons z TI ih =>
    intro h
    rw [← (zwConsE M xfer roots conj keep positive d hpc z TI T₂).sum_comp, Fintype.sum_prod_type]
    simp only [gapDropI_consE M xfer roots conj keep positive d hpc T₂ z TI,
      gapWeightI_consE M xfer roots conj keep positive d hpc u T₂ z TI,
      stringSlices_consE M xfer roots conj keep positive d hpc z TI T₂]
    change _ = (∑ h', PBw (zw T₂.length) h h' ⊗ₖ slI M xfer roots conj keep positive d hpc T₂ TI h').submatrix _ _
    simp only [← ih]
    rw [Finset.sum_congr rfl fun l _ => (gap_submatrix_smul_sum _ _ _ _).symm, ← gap_submatrix_sum]
    refine congrArg (fun X => Matrix.submatrix X (strAppendEquiv [false, true] (doubledWord (TI ++ T₂).length))
      (strAppendEquiv [false, true] (doubledWord (TI ++ T₂).length))) ?_
    have hl : ∀ w' : WL (zw (TI ++ T₂).length),
        ∑ l : (Z₀).L, ∑ V : WL (zw (TI ++ T₂).length),
          (if gapDropI M xfer roots conj keep positive d hpc T₂ TI V = h then
            u l * gapWeightI M xfer roots conj keep positive d hpc u T₂ TI V else 0) •
            (B₀ l * PBw (zw (TI ++ T₂).length) V w') =
        gapWeightI M xfer roots conj keep positive d hpc u T₂ TI w' •
          PBw (zw T₂.length) h (gapDropI M xfer roots conj keep positive d hpc T₂ TI w') := by
      intro w'
      rw [← passBlockDW_gapI_mat M xfer roots conj keep positive d hpc hu T₂ TI h w']
      calc _ = ∑ l : (Z₀).L, (u l • B₀ l) * ∑ V : WL (zw (TI ++ T₂).length),
            (if gapDropI M xfer roots conj keep positive d hpc T₂ TI V = h then
              gapWeightI M xfer roots conj keep positive d hpc u T₂ TI V else 0) •
              PBw (zw (TI ++ T₂).length) V w' := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun V _ => ?_
            by_cases hc : gapDropI M xfer roots conj keep positive d hpc T₂ TI V = h
            · rw [if_pos hc, if_pos hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            · rw [if_neg hc, if_neg hc, zero_smul, zero_smul, Matrix.mul_zero]
        _ = _ := by rw [← Finset.sum_mul, hB, Matrix.one_mul]
    calc ∑ l : (Z₀).L, ∑ V : WL (zw (TI ++ T₂).length),
          (if gapDropI M xfer roots conj keep positive d hpc T₂ TI V = h then
            u l * gapWeightI M xfer roots conj keep positive d hpc u T₂ TI V else 0) •
            ∑ w', (B₀ l * PBw (zw (TI ++ T₂).length) V w') ⊗ₖ Sl (TI ++ T₂).length w'
        = ∑ w', (∑ l : (Z₀).L, ∑ V : WL (zw (TI ++ T₂).length),
          (if gapDropI M xfer roots conj keep positive d hpc T₂ TI V = h then
            u l * gapWeightI M xfer roots conj keep positive d hpc u T₂ TI V else 0) •
            (B₀ l * PBw (zw (TI ++ T₂).length) V w')) ⊗ₖ Sl (TI ++ T₂).length w' := by
          simp only [Finset.smul_sum, gap_finsum_kron, Matrix.smul_kronecker]
          refine (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans ?_
          exact Finset.sum_comm
      _ = ∑ w', (gapWeightI M xfer roots conj keep positive d hpc u T₂ TI w' •
            PBw (zw T₂.length) h (gapDropI M xfer roots conj keep positive d hpc T₂ TI w')) ⊗ₖ
            Sl (TI ++ T₂).length w' := by simp only [hl]
      _ = _ := by
          simp only [gap_kron_finsum, Matrix.kronecker_smul, ite_smul, zero_smul, Matrix.kronecker_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [Finset.sum_eq_single (gapDropI M xfer roots conj keep positive d hpc T₂ TI w')]
          · simp [Matrix.smul_kronecker, Matrix.kronecker_smul]
          · intro b _ hb; simp [Ne.symm hb]
          · simp

/-! ### The passed slices with the unit in the gap: the coordinate of `T₂` placed after `T_I` -/

/-- **The blocks of the passage of the word of `T₂` through the string `T_I`**, doubled wire after doubled wire. -/
def PWs {ι : Type} (T₂ : List ι) : (TI : List ι) → WL (zw T₂.length) → WL (zw T₂.length) →
    Matrix (strType q (doubledWord TI.length)) (strType q (doubledWord TI.length)) ℂ
  | [], h, h'' => if h = h'' then 1 else 0
  | _ :: TI, h, h'' => (∑ h', PBw (zw T₂.length) h h' ⊗ₖ PWs T₂ TI h' h'').submatrix
      (dwCons (q := q) TI.length) (dwCons (q := q) TI.length)

/-- **The passed slice of a combination of slices after one doubled wire**: the passage of `𝒩` through
`Vᵛ V ⊗ (Vᵛ V)^n` is the passage through `Vᵛ V`, then through `(Vᵛ V)^n`. -/
theorem passedSlice_succ_sum (n : ℕ) {W' : Type} [Fintype W'] [DecidableEq W']
    (PB : W' → W' → Matrix (strType q [false, true]) (strType q [false, true]) ℂ) (h : W')
    (S : W' → Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ) :
    passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R (n + 1))
        ((∑ h', PB h h' ⊗ₖ S h').submatrix (strAppendEquiv [false, true] (doubledWord n))
          (strAppendEquiv [false, true] (doubledWord n))) =
      (afterWord (cP) PB h (fun h' => passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R n)
        (S h'))).submatrix (doubledSplit n) (doubledSplit n) := by
  set cT := R.carrierPass (stringCarrier M xfer roots conj keep positive d lxfer hpc n)
  have h1 : passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R (n + 1))
      ((∑ h', PB h h' ⊗ₖ S h').submatrix (strAppendEquiv [false, true] (doubledWord n))
          (strAppendEquiv [false, true] (doubledWord n))) =
      ((successiveCarrierPassage (cP) cT)ᴴ * ((∑ h', PB h h' ⊗ₖ S h') ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        successiveCarrierPassage (cP) cT).submatrix
        ((Equiv.refl (Fin k)).prodCongr (strAppendEquiv [false, true] (doubledWord n)))
        ((Equiv.refl (Fin k)).prodCongr (strAppendEquiv [false, true] (doubledWord n))) := by
    rw [passedSlice_apply, show (stringNumPass M xfer roots conj keep positive d lxfer hpc R (n + 1)).cinv =
        ((stringNumPass M xfer roots conj keep positive d lxfer hpc R (n + 1)).c)ᴴ from rfl,
      stringNumPass_succ_c, reindex_conj]
  have h2 : ((successiveCarrierPassage (cP) cT)ᴴ * ((∑ h', PB h h' ⊗ₖ S h') ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
        successiveCarrierPassage (cP) cT).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      afterWord (cP) PB h (fun h' => passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R n)
        (S h')) := by
    simp only [gap_finsum_kron, Matrix.mul_sum, Matrix.sum_mul, gap_submatrix_sum, succ_conj_kron]
    unfold afterWord
    simp only [gap_submatrix_sum, Matrix.mul_sum, Matrix.sum_mul]
    rfl
  rw [h1, ← h2]
  ext x y
  simp only [Matrix.submatrix_apply, doubledSplit, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply]
  rfl

/-- **The passed slices with the unit of `𝖠₀` on the letters of `T_I`**: the coordinate of the word of `T₂` placed
after the string `T_I`, through the passage of `𝒩` through the whole string `T_I` and the blocks of the passage of
the word through it, acting by the uncut action on `T₂`. -/
theorem passedSlice_slI {ι : Type} (T₂ : List ι) : ∀ (TI : List ι) (h : WL (zw T₂.length)),
    passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R (TI ++ T₂).length)
        (slI M xfer roots conj keep positive d hpc T₂ TI h) =
      (afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h
        (fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h''))).submatrix
        (numSplit TI T₂) (numSplit TI T₂) := by
  intro TI
  induction TI with
  | nil =>
    intro h
    change passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R T₂.length) (Sl T₂.length h) = _
    rw [← stringChartU_unitVecW]
    exact (afterWord_passNil (k := k) (PWs M xfer roots conj keep positive d hpc T₂ []) (fun _ _ => rfl) h
      (fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h''))).symm
  | cons z TI ih =>
    intro h
    change passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R ((TI ++ T₂).length + 1))
      ((∑ h', PBw (zw T₂.length) h h' ⊗ₖ slI M xfer roots conj keep positive d hpc T₂ TI h').submatrix
        (strAppendEquiv [false, true] (doubledWord (TI ++ T₂).length))
        (strAppendEquiv [false, true] (doubledWord (TI ++ T₂).length))) = _
    rw [passedSlice_succ_sum]
    simp only [ih]
    set X := fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h'')
    have hs : ∀ h', (afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h' X).submatrix
        (numSplit TI T₂) (numSplit TI T₂) =
        ((afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h' X).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
          (Prod.map id (dwSplit TI T₂)) (Prod.map id (dwSplit TI T₂)) := fun h' => rfl
    simp only [hs]
    rw [afterWord_submatrix, afterWord_nest, numPassString.eq_2]
    rw [show (fun w w'' => ∑ w', PBw (zw T₂.length) w w' ⊗ₖ PWs M xfer roots conj keep positive d hpc T₂ TI w' w'') =
        fun w w'' => ((fun w w'' => ∑ w', PBw (zw T₂.length) w w' ⊗ₖ PWs M xfer roots conj keep positive d hpc T₂ TI w' w'')
          w w'').submatrix (Equiv.refl _) (Equiv.refl _) from rfl]
    refine Eq.trans ?_ (congrArg (fun Mt => Matrix.submatrix Mt (numSplit (z :: TI) T₂) (numSplit (z :: TI) T₂))
      (afterWord_reindexPassage (passComp (cP) (numPassString (cP) TI)) (dwCons TI.length)
        (fun w w'' => ∑ w', PBw (zw T₂.length) w w' ⊗ₖ PWs M xfer roots conj keep positive d hpc T₂ TI w' w'') h X)).symm
    ext ⟨a, y⟩ ⟨a', y'⟩
    rfl

end SymPlGH.Paper.Section15Steps
