module

public import SymPlGH.Paper.Section15StepsStringPassagesProofLastDiag
public import SymPlGH.Evaluation.Odd.Structure.AlgebraSuppL

/-!
# Section 15.11, Lemma 15.38 (7f): a coordinate of the last letter compressed by the cut (15.cutrows)

On `𝒩 ⊗ Z`, `Z = Z₀ B` with the last letter `B` one of `V`, `Vᵛ`, write `D_x` for the indicator of the
last coordinate `x` and `H_φ = ∑_{row(x) = φ} D_x` for the indicator of a fine class of rows. Then
`r(p) D_x r(p) = λ H_{row(x)} r(p)` with `λ = |S|/q`: the cut `r(p)` after `Z` compresses a coordinate of the
last letter to `λ` times its fine class.

* `ALBlockRef_eq` (15.cutrows): the entry `B_{x x}` at `x = csup` of the passage of `C_R` through `A` is the
  normalized incidence of the fine classes of rows, `λ [row y = row x]`.
* `Lv_AL_rightAct`, `AL_AL_rightAct`: the pointwise products `Vᵛ ⊗ A → Vᵛ` and `A ⊗ A → A` are natural.
* `adjRight_mul_insCol_adjRight`: for a natural product `m : Z ⊗ A → Z`,
  `r(p) (1 ⊗ m ι_y) r(p) = ∑_{y'} B^A_{y' y} (1 ⊗ m ι_{y'}) r(p)`, `B^A` the entry of `A` at `(x, x)`.
* `strLastMul`, `strLastMul_hom`: the product of the last letter of `S₀ b` with a dummy letter `A`;
  `adjRight_lastInd_adjRight` (35b): `r(p) D_x r(p) = λ H_{row(x)} r(p)` on `𝒩 ⊗ S₀ b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Compress

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (r : Fin N) (x0 : F.X (sort r))
  {Y Z A : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]

/-- The insertion `ι_y = 1 ⊗ e_y : Z → Z ⊗ A` of a coordinate of a dummy letter. -/
def insCol (Z : Type) [DecidableEq Z] {A : Type} [DecidableEq A] (y : A) : Matrix (Z × A) Z ℂ :=
  Matrix.of fun w z => if w.1 = z ∧ w.2 = y then 1 else 0

theorem kron_mul_insCol (X : Matrix Z Z ℂ) (B : Matrix A A ℂ) (y : A) :
    (X ⊗ₖ B) * insCol Z y = ∑ y', B y' y • (insCol Z y' * X) := by
  ext ⟨z', a⟩ z
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, insCol,
    Matrix.of_apply, smul_eq_mul]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

/-- The insertion followed by the identification `Z ⊗ ℂ = Z` at the end of a carrier. -/
def unitIn (Y : Type) [DecidableEq Y] : Matrix (Y × Unit) Y ℂ :=
  Matrix.of fun p y => if p.1 = y then 1 else 0

/-- **The identification `Y ⊗ ℂ = Y` is natural.** -/
theorem hom_unitIn (P : F.Carrier Y) : Carrier.Hom P (P.tensor (Carrier.unitC F)) (unitIn Y) := by
  intro s a b
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Finset.sum_eq_single a]
  · ext ⟨y, u⟩ y'
    rw [Carrier.unitC_block, if_pos rfl]
    simp [unitIn, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  · intro h _ h'
    rw [Carrier.unitC_block, if_neg (Ne.symm h'), Matrix.kronecker_zero]
  · simp

/-- **A natural product with a dummy letter compresses the cut at the place**: for `m : Z ⊗ A → Z`
natural, `r(p) (1 ⊗ m ι_y) r(p) = ∑_{y'} B^A_{y' y} (1 ⊗ m ι_{y'}) r(p)`, where `B^A` is the entry of the
passage of the code of `𝔯` through `A` at `(x₀, x₀)`. -/
theorem adjRight_mul_insCol_adjRight {PZ : F.Carrier Z} {PA : F.Carrier A} {m : Matrix Z (Z × A) ℂ}
    (hm : Carrier.Hom (PZ.tensor PA) PZ m) (y : A) :
    adjRight F sort PZ (placeOne F sort r x0) * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (m * insCol Z y)) *
        adjRight F sort PZ (placeOne F sort r x0) =
      ∑ y', passageBlock (PA.pass (sort r)) x0 x0 y' y •
        (((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (m * insCol Z y')) * adjRight F sort PZ (placeOne F sort r x0)) := by
  set Bl : F.X (sort r) → Matrix Z Z ℂ := fun c => passageBlock (PZ.pass (sort r)) x0 c with hBl
  have hherm : ∀ c, (Bl c)ᴴ = Bl c := fun c => ((PZ.magic (sort r)).hermitian x0 c).eq
  -- the block identity
  have hblock : ∀ c, Bl c * (m * insCol Z y) * Bl c =
      ∑ y', passageBlock (PA.pass (sort r)) x0 x0 y' y • (m * insCol Z y' * Bl c) := by
    intro c
    have h1 := hm (sort r) x0 c
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage] at h1
    calc Bl c * (m * insCol Z y) * Bl c = m * (∑ h, passageBlock (PZ.pass (sort r)) h c ⊗ₖ
          passageBlock (PA.pass (sort r)) x0 h) * insCol Z y * Bl c := by
          rw [← Matrix.mul_assoc, h1]
      _ = m * ((∑ h, ∑ y', passageBlock (PA.pass (sort r)) x0 h y' y •
            (insCol Z y' * (passageBlock (PZ.pass (sort r)) h c * Bl c)))) := by
          rw [Matrix.mul_assoc m, Matrix.mul_assoc m, Matrix.sum_mul, Matrix.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [kron_mul_insCol, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          have hc : ∀ h, passageBlock (PZ.pass (sort r)) h c * Bl c =
              if h = x0 then Bl c else 0 := by
            intro h
            rw [hBl]; dsimp only
            rw [(PZ.magic (sort r)).columnProduct c h x0]
            split_ifs with e
            · subst e; rfl
            · rfl
          simp only [hc]
          rw [Finset.sum_eq_single x0]
          · rw [Matrix.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [if_pos rfl, Matrix.mul_smul, Matrix.mul_assoc]
          · intro h _ hh
            simp [hh]
          · simp
  -- the adjoined form
  have hR : adjRight F sort PZ (placeOne F sort r x0) =
      ∑ c, rightMulM (F.frameMul sort) (slotPoint F sort r c) ⊗ₖ Bl c := by
    rw [adjRight, FrameChain.rightActM_slotPoint F sort PZ r x0]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hherm]
  have hprod : ∀ c c' : F.X (sort r), rightMulM (F.frameMul sort) (slotPoint F sort r c) *
      rightMulM (F.frameMul sort) (slotPoint F sort r c') =
        if c' = c then rightMulM (F.frameMul sort) (slotPoint F sort r c) else 0 := by
    intro c c'
    have e := (listRight_mul F sort (slotPoint F sort r c') (slotPoint F sort r c)).symm
    rw [listGamma_mul F sort r c' c] at e
    change listRight F sort (slotPoint F sort r c) * listRight F sort (slotPoint F sort r c') = _
    rw [e]
    split_ifs with h
    · subst h; rfl
    · ext; simp [listRight, rightMulM]
  rw [hR, Matrix.sum_mul, Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  have hterm : ∀ c c' : F.X (sort r),
      (rightMulM (F.frameMul sort) (slotPoint F sort r c) ⊗ₖ Bl c) *
          ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (m * insCol Z y)) *
          (rightMulM (F.frameMul sort) (slotPoint F sort r c') ⊗ₖ Bl c') =
        if c' = c then rightMulM (F.frameMul sort) (slotPoint F sort r c) ⊗ₖ (Bl c * (m * insCol Z y) * Bl c)
        else 0 := by
    intro c c'
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hprod]
    split_ifs with h
    · subst h; rfl
    · rw [zero_kronecker]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hblock]
  simp only [kronecker_sum_right, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.kronecker_smul, ← mul_kronecker_mul, Matrix.one_mul]

/-- A product with a dummy letter, carried past a unit factor at the end. -/
def unitDummyMul (m : Matrix Z (Z × A) ℂ) : Matrix (Z × Unit) ((Z × Unit) × A) ℂ :=
  Matrix.of fun z w => m z.1 (w.1.1, w.2)

/-- A product with a dummy letter at the end of `Z`, with a letter `Y` before it. -/
def leftMul (m : Matrix Z (Z × A) ℂ) : Matrix (Y × Z) ((Y × Z) × A) ℂ :=
  Matrix.of fun z w => (if z.1 = w.1.1 then 1 else 0) * m z.2 (w.1.2, w.2)

theorem hom_unitDummyMul {P : F.Carrier Z} {PA : F.Carrier A} {m : Matrix Z (Z × A) ℂ}
    (hm : Carrier.Hom (P.tensor PA) P m) :
    Carrier.Hom ((P.tensor (Carrier.unitC F)).tensor PA) (P.tensor (Carrier.unitC F)) (unitDummyMul m) := by
  have h := ((Carrier.Hom.kron (hom_unitIn P).adjoint (Carrier.Hom.id PA)).comp hm).comp (hom_unitIn P)
  have e : unitDummyMul m = unitIn Z * (m * ((unitIn Z)ᴴ ⊗ₖ (1 : Matrix A A ℂ))) := by
    ext ⟨z, u⟩ ⟨⟨z', u'⟩, a⟩
    cases u; cases u'
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (z', a)]
      · simp [unitDummyMul, unitIn, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
      · rintro ⟨w, b⟩ _ hne
        simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, unitIn, Matrix.of_apply, Matrix.one_apply]
        by_cases hw : w = z'
        · subst hw
          have hb : b ≠ a := fun hb => hne (by rw [hb])
          simp [hb]
        · have hw' : z' ≠ w := Ne.symm hw
          simp [hw']
      · simp
    · intro w _ hw
      simp [unitIn, Ne.symm hw]
    · simp
  rw [e]; exact h

theorem hom_leftMul (PY : F.Carrier Y) {P : F.Carrier Z} {PA : F.Carrier A} {m : Matrix Z (Z × A) ℂ}
    (hm : Carrier.Hom (P.tensor PA) P m) :
    Carrier.Hom ((PY.tensor P).tensor PA) (PY.tensor P) (leftMul m) := by
  have h := (Carrier.Hom.assoc PY P PA).adjoint.comp (Carrier.Hom.kron (Carrier.Hom.id PY) hm)
  have e : leftMul m = ((1 : Matrix Y Y ℂ) ⊗ₖ m) * (Carrier.assocMat Y Z A)ᴴ := by
    ext ⟨y, z⟩ ⟨⟨y', z'⟩, x⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (y', (z', x))]
    · simp [leftMul, Carrier.assocMat, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply]
    · rintro ⟨y'', ⟨z'', x'⟩⟩ _ hne
      have : ¬(y' = y'' ∧ z' = z'' ∧ x = x') := by
        rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
      simp [Carrier.assocMat, Matrix.conjTranspose_apply, this]
    · simp
  rw [e]; exact h

end Compress

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The pointwise product `Vᵛ ⊗ A → Vᵛ` is natural for both outer codes.** -/
theorem Lv_AL_rightAct : Carrier.Hom (M.Lv.tensor M.AL) M.Lv (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support M.hadamard
  apply Carrier.hom_of_pass
  intro s
  cases s
  · rw [Carrier.tensor_pass, M.Lv_false, M.AL_false]
    have e := carrierPowerPassage_copyProduct charts.left.chargedPassage entL.normal entL.magic
      ((period - 1) * (period - 1)) ((period - 1) * 0)
    dsimp only at e
    rw [show (period - 1) * (period - 1) + (period - 1) * 0 = (period - 1) * (period - 1) by ring] at e
    exact e
  · rw [Carrier.tensor_pass, M.Lv_true, M.AL_true]
    have e := carrierPowerPassage_copyProduct _ normalPL gramPL (period - 1) 0
    dsimp only at e
    rw [add_zero] at e
    exact e

/-- **The pointwise product `A ⊗ A → A` is natural for both outer codes.** -/
theorem AL_AL_rightAct : Carrier.Hom (M.AL.tensor M.AL) M.AL (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support M.hadamard
  apply Carrier.hom_of_pass
  intro s
  cases s
  · rw [Carrier.tensor_pass, M.AL_false]
    have e := carrierPowerPassage_copyProduct charts.left.chargedPassage entL.normal entL.magic
      ((period - 1) * 0) ((period - 1) * 0)
    dsimp only at e
    rw [show (period - 1) * 0 + (period - 1) * 0 = (period - 1) * 0 by ring] at e
    exact e
  · rw [Carrier.tensor_pass, M.AL_true]
    have e := carrierPowerPassage_copyProduct _ normalPL gramPL 0 0
    dsimp only at e
    rw [add_zero] at e
    exact e

/-- **The pointwise product of a leg with `A` is natural.** -/
theorem leg_AL_rightAct (b : Bool) :
    Carrier.Hom (((shoreKindCharts M).legCarrier b).tensor M.AL) ((shoreKindCharts M).legCarrier b)
      (coordinateCopy (C := Fin q))ᴴ := by
  cases b
  · exact Lv_AL_rightAct M
  · exact M.rightAct_hom

/-- The number of the coordinates in a fine class of rows: `n_R λ = 1`. -/
theorem sum_rowIndicator (φ : pair.rightSupport) :
    lamR pair * ∑ z : Fin q, (if (charts.right.row z).2 = φ then (1 : ℂ) else 0) = 1 := by
  have hsum : ∑ z : Fin q, (if (charts.right.row z).2 = φ then (1 : ℂ) else 0) =
      ((Fintype.card (Fin q) / pair.rightSupport.card : ℕ) : ℂ) := by
    rw [← Equiv.sum_comp charts.right.row.symm (fun z => if (charts.right.row z).2 = φ then (1 : ℂ) else 0)]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq']
  have hc := Fintype.card_congr charts.right.row
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc
  have hq : (q : ℂ) ≠ 0 := by
    obtain ⟨s⟩ := (inferInstance : Nonempty pair.rightSupport)
    have : 0 < q := Fin.pos s.1
    exact_mod_cast this.ne'
  rw [hsum, lamR, Fintype.card_fin]
  have hc' : (q : ℂ) = ((q / pair.rightSupport.card : ℕ) : ℂ) * (pair.rightSupport.card : ℂ) := by
    exact_mod_cast hc
  field_simp
  rw [hc']; ring

/-- **(15.cutrows)**: the entry at `(csup, csup)` of the passage of `C_R` through `A` is the normalized
incidence of the fine classes of rows, `B_{y x} = λ [row y = row x]`. -/
theorem ALBlockRef_eq (y x : Fin q) :
    passageBlock (M.AL.pass true) charts.right.referenceClass charts.right.referenceClass y x =
      lamR pair * (if (charts.right.row y).2 = (charts.right.row x).2 then 1 else 0) := by
  set B := passageBlock (M.AL.pass true) charts.right.referenceClass charts.right.referenceClass with hB
  set Pm : Matrix (Fin q) (Fin q) ℂ :=
    Matrix.of fun y x => lamR pair * (if (charts.right.row y).2 = (charts.right.row x).2 then 1 else 0) with hPm
  have hBh : Bᴴ = B := ((M.AL.magic true).hermitian _ _).eq
  have hBB : B * B = B := by
    have h := (M.AL.magic true).rowProduct charts.right.referenceClass charts.right.referenceClass
      charts.right.referenceClass
    split_ifs at h with hh
    · exact h
    · exact absurd rfl hh
  have hBP : B * Pm = Pm := by
    ext y x
    have e := congrFun (rowIndicator_transparent M charts.right.referenceClass charts.right.referenceClass
      (charts.right.row x).2) y
    split_ifs at e with hh
    swap
    · exact absurd rfl hh
    simp only [Matrix.mulVec, dotProduct] at e
    have e' : ∑ j, B y j * (if (charts.right.row j).2 = (charts.right.row x).2 then (1 : ℂ) else 0) =
        if (charts.right.row y).2 = (charts.right.row x).2 then 1 else 0 := e
    simp only [Matrix.mul_apply, hPm, Matrix.of_apply]
    rw [← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hPh : Pmᴴ = Pm := by
    ext y x
    simp only [hPm, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_lamR]
    by_cases h : (charts.right.row x).2 = (charts.right.row y).2
    · rw [if_pos h, if_pos h.symm]; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  have hPB : Pm * B = Pm := by
    have := congrArg conjTranspose hBP
    rwa [conjTranspose_mul, hBh, hPh] at this
  have hPP : Pm * Pm = Pm := by
    ext y x
    simp only [Matrix.mul_apply, hPm, Matrix.of_apply]
    have hs := sum_rowIndicator (charts := charts) (charts.right.row x).2
    calc ∑ z, lamR pair * (if (charts.right.row y).2 = (charts.right.row z).2 then 1 else 0) *
          (lamR pair * (if (charts.right.row z).2 = (charts.right.row x).2 then 1 else 0))
        = lamR pair * (if (charts.right.row y).2 = (charts.right.row x).2 then 1 else 0) *
          (lamR pair * ∑ z : Fin q, (if (charts.right.row z).2 = (charts.right.row x).2 then (1 : ℂ) else 0)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h1 : (charts.right.row z).2 = (charts.right.row x).2
          · by_cases h2 : (charts.right.row y).2 = (charts.right.row x).2
            · rw [if_pos (h2.trans h1.symm), if_pos h1, if_pos h2]
            · rw [if_neg (fun h => h2 (h.trans h1)), if_pos h1, if_neg h2]
          · rw [if_neg h1]; ring
      _ = _ := by rw [hs, mul_one]
  have hD : (B - Pm) * (B - Pm) = B - Pm := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hBB, hBP, hPB, hPP]; abel
  have hDh : (B - Pm)ᴴ = B - Pm := by rw [conjTranspose_sub, hBh, hPh]
  have htr : (B - Pm).trace = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h := AL_rightBlock_out_diag M charts.right.referenceClass x
    simp only [Matrix.diag_apply, Matrix.sub_apply, hB, hPm, Matrix.of_apply]
    rw [h]
    simp
  have hz : B - Pm = 0 := by
    apply (trace_conjTranspose_mul_self_eq_zero_iff).mp
    rw [hDh, hD, htr]
  have := congrFun (congrFun (sub_eq_zero.mp hz) y) x
  rw [this, hPm, Matrix.of_apply]

/-- **The product of the last letter of `S₀ b` with a dummy letter `A`**, `e_z ⊗ e_y ↦ [last z = y] e_z`. -/
def strLastMul (q : ℕ) (S₀ : List Bool) (b : Bool) : Matrix (strType q (S₀ ++ [b])) (strType q (S₀ ++ [b]) × Fin q) ℂ :=
  Matrix.of fun z w => if z = w.1 ∧ strLast S₀ b w.1 = w.2 then 1 else 0

/-- **The product of the last letter with `A` is natural.** -/
theorem strLastMul_hom (b : Bool) : ∀ S₀ : List Bool,
    Carrier.Hom (((shoreKindCharts M).strCarrier (S₀ ++ [b])).tensor M.AL) ((shoreKindCharts M).strCarrier (S₀ ++ [b]))
      (strLastMul q S₀ b)
  | [] => by
    have h := hom_unitDummyMul (leg_AL_rightAct M b)
    have e : strLastMul q [] b = unitDummyMul (coordinateCopy (C := Fin q))ᴴ := by
      ext ⟨y, u⟩ ⟨⟨y', u'⟩, a⟩
      cases u; cases u'
      change (if ((y, ()) : Fin q × Unit) = (y', ()) ∧ y' = a then (1 : ℂ) else 0) =
        star (coordinateCopy (C := Fin q) (y', a) y)
      by_cases h1 : y = y'
      · subst h1
        by_cases h2 : y = a
        · subst h2; simp [coordinateCopy]
        · have h2' : a ≠ y := Ne.symm h2
          simp [coordinateCopy, h2, h2']
      · have h1' : y' ≠ y := Ne.symm h1
        simp [coordinateCopy, h1, h1']
    rw [e]; exact h
  | a :: S₀ => by
    have h := hom_leftMul ((shoreKindCharts M).legCarrier a) (strLastMul_hom b S₀)
    have e : strLastMul q (a :: S₀) b = leftMul (strLastMul q S₀ b) := by
      ext ⟨y, z⟩ ⟨⟨y', z'⟩, x⟩
      change (if ((y, z) : Fin q × strType q (S₀ ++ [b])) = (y', z') ∧ strLast S₀ b z' = x then (1 : ℂ) else 0) =
        (if y = y' then 1 else 0) * (if z = z' ∧ strLast S₀ b z' = x then 1 else 0)
      by_cases h1 : y = y' <;> simp [h1]
    rw [e]; exact h

/-- **The indicator `D_x` of the last coordinate** of `S₀ b`. -/
def lastInd (S₀ : List Bool) (b : Bool) (x : Fin q) : Matrix (strType q (S₀ ++ [b])) (strType q (S₀ ++ [b])) ℂ :=
  Matrix.diagonal fun z => if strLast S₀ b z = x then 1 else 0

/-- **The indicator `H_φ` of a fine class of rows at the last letter** of `S₀ b`. -/
def lastRowInd (S₀ : List Bool) (b : Bool) (φ : pair.rightSupport) :
    Matrix (strType q (S₀ ++ [b])) (strType q (S₀ ++ [b])) ℂ :=
  Matrix.diagonal fun z => if (charts.right.row (strLast S₀ b z)).2 = φ then 1 else 0

theorem strLastMul_insCol (S₀ : List Bool) (b : Bool) (x : Fin q) :
    strLastMul q S₀ b * insCol (strType q (S₀ ++ [b])) x = lastInd S₀ b x := by
  ext z z'
  rw [Matrix.mul_apply, Finset.sum_eq_single (z', x)]
  · by_cases h : z = z'
    · subst h; simp [strLastMul, insCol, lastInd, Matrix.diagonal_apply]
    · simp [strLastMul, insCol, lastInd, Matrix.diagonal_apply, h]
  · rintro ⟨w, y⟩ _ hne
    simp only [insCol, Matrix.of_apply]
    rw [if_neg (fun h => hne (Prod.ext h.1 h.2)), mul_zero]
  · simp

theorem sum_lastInd (S₀ : List Bool) (b : Bool) (φ : pair.rightSupport) :
    ∑ y : Fin q, (if (charts.right.row y).2 = φ then (1 : ℂ) else 0) • lastInd S₀ b y = lastRowInd (charts := charts) S₀ b φ := by
  ext z z'
  simp only [Matrix.sum_apply, Matrix.smul_apply, lastInd, lastRowInd, Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : z = z'
  · subst h
    simp [Finset.sum_ite_eq']
  · simp [h]

variable (k : ℕ) (r : Fin k)

/-- **(35b)**: on `𝒩 ⊗ S₀ b`, the cut `r(p)` after the string compresses the indicator `D_x` of the last
coordinate to `λ` times the indicator of its fine class of rows: `r(p) D_x r(p) = λ H_{row(x)} r(p)`. -/
theorem adjRight_lastInd_adjRight (S₀ : List Bool) (b : Bool) (x : Fin q) :
    adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b]))
        (placeOne (OF) (listR k) r charts.right.referenceClass) *
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ lastInd S₀ b x) *
      adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b]))
        (placeOne (OF) (listR k) r charts.right.referenceClass) =
    lamR pair • (((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ lastRowInd (charts := charts) S₀ b (charts.right.row x).2) *
      adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b]))
        (placeOne (OF) (listR k) r charts.right.referenceClass)) := by
  rw [← strLastMul_insCol, adjRight_mul_insCol_adjRight (listR k) r charts.right.referenceClass (strLastMul_hom M b S₀),
    ← sum_lastInd, kronecker_sum_right, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [strLastMul_insCol, Matrix.kronecker_smul, Matrix.smul_mul, smul_smul]
  congr 1
  exact ALBlockRef_eq M y x

end Corner

end SymPlGH.Paper.Section15Steps
