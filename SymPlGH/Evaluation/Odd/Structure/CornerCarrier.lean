module

public import SymPlGH.Evaluation.Odd.Structure.OuterWire
public import SymPlGH.Evaluation.Odd.Structure.ChargedPassage
public import SymPlGH.Evaluation.Odd.Structure.FineRightSquareCorner
public import SymPlGH.Evaluation.Frames.CarrierTensor

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of the wire is a carrier of the outer codes (Lemma 15.16)

Lemma 15.16 (the passage of `O_L` through `Y` keeps `Y`, since its blocks on `V_(R,-1)` are block diagonal over
the right fine classes, Theorem 15.11, and `S` is a union of them, Corollary 15.10; `O_R` passes `U Y` by the literal
exchange).

On the left carrier `V = V_(L,1)` the corner is `Z₀ = U 1_S U^*`, `U` the normalized source; it is the
range projection `U_m U_m^*` of the masked source (`maskedSource_mul_conjTranspose`).

* `transport_block_offClass`: `H Q_{JJ'} H^*` vanishes between different fine row classes (Section 15);
* `commute_conj_mask`: hence, when the mask is a union of fine row classes of `H`, every block
  `Q_{JJ'}` commutes with `H^* 1_mask H`;
* `OddSupportPair.leftBlocks_commute_corner`: every block of the passage of `O_L` on `V` (the charged
  passage of the left chart at grade `N − 1`, whose blocks are the conjugates of those at grade one)
  commutes with `Z₀`;
* `OddSupportPair.cornerCarrier_keep`: every block of both outer codes keeps the range of the masked
  source, the hypothesis of `Carrier.restrict`: the corner `Y_S = U Y` is a carrier
  (`OddSupportPair.cornerCarrier`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **(Section 15): the transported blocks of the charged passage are block diagonal over the fine row
classes.** -/
theorem transport_block_offClass (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (J I₀ : Fin (Fintype.card I / S.card)) (x y : I) (hxy : (C.row x).2 ≠ (C.row y).2) :
    (H * passageBlock C.chargedPassage J I₀ * Hᴴ) x y = 0 := by
  have g := F.gaugedSForm_gauged hadamard
  rw [F.passageBlock_chargedPassage_eq_Q hadamard I₀ J]
  set Q := (F.gaugedSForm hadamard).Q I₀ J
  set Hs := (dephased C).submatrix (rowIndex C).symm C.column.symm
  have tq := SForm.transport_Q g I₀ J (rowIndex C x) (rowIndex C y)
  have hne : ¬ (rowIndex C x).1 = (rowIndex C y).1 := hxy
  simp only [hne] at tq
  have hs : (Hs * Q * Hsᴴ) (rowIndex C x) (rowIndex C y) =
      ∑ u, ∑ w, dephased C x u * Q (C.column u) (C.column w) * conj (dephased C y w) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Hs, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [← C.column.symm.sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← C.column.symm.sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Equiv.apply_symm_apply]
  have expand : (H * Q.submatrix C.column C.column * Hᴴ) x y =
      (H x C.anchor.val * conj (H y C.anchor.val)) *
        ∑ u, ∑ w, dephased C x u * Q (C.column u) (C.column w) * conj (dephased C y w) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
    rw [dephased_gauge (C := C) hadamard x w, dephased_gauge (C := C) hadamard y u]
    simp only [Complex.star_def, map_mul]
    ring
  rw [expand, ← hs, tq]
  simp

/-- **The blocks commute with the conjugated mask** when the mask is a union of fine row classes:
`Q_{JJ'} (H^* 1_T H) = (H^* 1_T H) Q_{JJ'}`. -/
theorem commute_conj_mask (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) (T : Finset I)
    (union : ∀ a b, (C.row a).2 = (C.row b).2 → (a ∈ T ↔ b ∈ T)) (J I₀ : Fin (Fintype.card I / S.card)) :
    passageBlock C.chargedPassage J I₀ * (Hᴴ * MaskedHadamardClassNumbering.maskDiagonal (S := T) * H) =
      (Hᴴ * MaskedHadamardClassNumbering.maskDiagonal (S := T) * H) * passageBlock C.chargedPassage J I₀ := by
  set B := passageBlock C.chargedPassage J I₀
  set M := MaskedHadamardClassNumbering.maskDiagonal (S := T)
  have hq : (Fintype.card I : ℂ) ≠ 0 := by
    have : Nonempty I := ⟨C.anchor.val⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hHH : H * Hᴴ = (Fintype.card I : ℂ) • 1 := hadamard.mul_conjTranspose
  have hHH' : Hᴴ * H = (Fintype.card I : ℂ) • 1 := hadamard.conjTranspose_mul
  have hX : (H * B * Hᴴ) * M = M * (H * B * Hᴴ) := by
    ext x y
    simp only [M, MaskedHadamardClassNumbering.maskDiagonal, mul_diagonal, diagonal_mul]
    by_cases e : (C.row x).2 = (C.row y).2
    · have := union x y e
      by_cases hx : x ∈ T
      · simp [hx, this.mp hx]
      · simp [hx, show y ∉ T from fun hy => hx (this.mpr hy)]
    · rw [F.transport_block_offClass hadamard J I₀ x y e]
      simp
  -- conjugate back by `H`
  have key : Hᴴ * ((H * B * Hᴴ) * M) * H = Hᴴ * (M * (H * B * Hᴴ)) * H := by rw [hX]
  have l : Hᴴ * ((H * B * Hᴴ) * M) * H = (Fintype.card I : ℂ) • (B * (Hᴴ * M * H)) := by
    calc Hᴴ * ((H * B * Hᴴ) * M) * H = (Hᴴ * H) * B * (Hᴴ * M * H) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hHH', Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  have r : Hᴴ * (M * (H * B * Hᴴ)) * H = (Fintype.card I : ℂ) • ((Hᴴ * M * H) * B) := by
    calc Hᴴ * (M * (H * B * Hᴴ)) * H = (Hᴴ * M * H) * B * (Hᴴ * H) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hHH', Matrix.mul_smul, Matrix.mul_one]
  rw [l, r] at key
  exact smul_right_injective _ hq key

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix
open scoped Classical Matrix

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

/-- **The corner is the range projection of the masked source**: `U 1_S U^* = U_m U_m^*`. -/
theorem maskedSource_mul_conjTranspose (C : MaskedHadamardClassNumbering H S) :
    C.maskedSource * C.maskedSourceᴴ =
      MaskedDoubleHadamardForm.normalizedSource H * maskDiagonal (S := S) *
        (MaskedDoubleHadamardForm.normalizedSource H)ᴴ := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [maskedSource, conjTranspose_apply, submatrix_apply, id, maskDiagonal, Matrix.mul_diagonal,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  -- the columns of the reference class are the elements of `S`
  let e : S ≃ {j : Fin q // j ∈ S} :=
    { toFun := fun s => ⟨C.column.symm (C.referenceClass, s), (C.maskClass _).mp (by simp)⟩
      invFun := fun j => (C.column j.1).2
      left_inv := fun s => by simp
      right_inv := fun j => by
        apply Subtype.ext
        change C.column.symm (C.referenceClass, (C.column j.1).2) = j.1
        rw [Equiv.symm_apply_eq]
        exact Prod.ext ((C.maskClass j.1).mpr j.2).symm rfl }
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv e _ _ fun s => rfl

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix
open scoped Classical Matrix

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

/-- A sum over the carrier of a function vanishing off the mask is a sum over the reference class. -/
theorem sum_reference_class (C : MaskedHadamardClassNumbering H S) (g : Fin q → ℂ)
    (off : ∀ j, j ∉ S → g j = 0) : ∑ j, g j = ∑ s : S, g (C.column.symm (C.referenceClass, s)) := by
  let e : S ≃ {j : Fin q // j ∈ S} :=
    { toFun := fun s => ⟨C.column.symm (C.referenceClass, s), (C.maskClass _).mp (by simp)⟩
      invFun := fun j => (C.column j.1).2
      left_inv := fun s => by simp
      right_inv := fun j => by
        apply Subtype.ext
        change C.column.symm (C.referenceClass, (C.column j.1).2) = j.1
        rw [Equiv.symm_apply_eq]
        exact Prod.ext ((C.maskClass j.1).mpr j.2).symm rfl }
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => off j hj), ← Finset.sum_coe_sort S]
  exact (Fintype.sum_equiv e _ _ fun s => rfl).symm

/-- **The seed in the coordinates of the masked source** (Lemma 15.16): if the field is `κ` times the
conjugate of the source vector `w₀` (supported on the mask), then `U w₀ = (κ̄)⁻¹ U_m f̄`, with `f` the
field read on the reference class. -/
theorem source_mulVec_eq (C : MaskedHadamardClassNumbering H S) (w₀ f : Fin q → ℂ)
    (off : ∀ a, a ∉ S → w₀ a = 0) (κ : ℂ) (hκ : κ ≠ 0) (hf : ∀ j, f j = κ * star (w₀ j)) :
    MaskedDoubleHadamardForm.normalizedSource H *ᵥ w₀ =
      (star κ)⁻¹ • (C.maskedSource *ᵥ fun s => star (f (C.column.symm (C.referenceClass, s)))) := by
  have hw : ∀ j, w₀ j = (star κ)⁻¹ * star (f j) := by
    intro j
    rw [hf, star_mul', star_star, ← mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr hκ), one_mul]
  funext x
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [C.sum_reference_class _ (fun j hj => by rw [off j hj, mul_zero])]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [maskedSource, submatrix_apply, id, hw]
  ring

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily
open scoped Classical Matrix

/-- **A block commuting with the range projection of an isometry keeps its range.** -/
theorem keep_of_commute {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (J : Matrix X Z ℂ) (hJ : Jᴴ * J = 1) (B : Matrix X X ℂ) (h : B * (J * Jᴴ) = (J * Jᴴ) * B) :
    B * J = J * (Jᴴ * B * J) := by
  calc B * J = B * (J * Jᴴ) * J := by rw [Matrix.mul_assoc B, Matrix.mul_assoc J, hJ, Matrix.mul_one]
    _ = J * (Jᴴ * B * J) := by rw [h]; simp only [Matrix.mul_assoc]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The blocks of `O_L` on the wire commute with the corner** (Lemma 15.16): every block of the
charged passage of the left chart at grade `N − 1` commutes with `Z₀ = U 1_S U^*`. -/
theorem OddSupportPair.leftBlocks_commute_corner
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    let U := MaskedDoubleHadamardForm.normalizedSource (core D.presentation)
    let Z₀ := U * MaskedHadamardClassNumbering.maskDiagonal (S := pair.rightSupport) * Uᴴ
    ∀ I I', passageBlock (carrierPowerPassage charts.left.chargedPassage ((period - 1) * 1)) I I' * Z₀ =
      Z₀ * passageBlock (carrierPowerPassage charts.left.chargedPassage ((period - 1) * 1)) I I' := by
  intro U Z₀ I I'
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  obtain ⟨-, lawsQL, -, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have hN : 1 ≤ period := C.entryPositive
  have union := (pair.classRefinement hadamard charts).2.1
  set B := passageBlock charts.left.chargedPassage I' I
  set M := MaskedHadamardClassNumbering.maskDiagonal (S := pair.rightSupport)
  set Ht := (core D.presentation)ᵀ
  have comm := charts.leftForm.commute_conj_mask hadamard.transpose pair.rightSupport union I' I
  have herm : Bᴴ = B := by
    have := lawsQL.herm I' I
    rw [lawsQL.power_one] at this
    exact this
  have tr : Bᵀ = B.map (starRingEnd ℂ) := by
    conv_lhs => rw [← herm]
    rfl
  have comm' : B.map (starRingEnd ℂ) * (Htᴴ * M * Ht).map (starRingEnd ℂ) =
      (Htᴴ * M * Ht).map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, comm]
  have hZ : Z₀ = (Fintype.card (Fin q) : ℂ)⁻¹ • (Htᴴ * M * Ht).map (starRingEnd ℂ) := by
    have e1 : Htᴴ.map (starRingEnd ℂ) = core D.presentation := by
      ext i j; simp [Ht]
    have e2 : Ht.map (starRingEnd ℂ) = (core D.presentation)ᴴ := by
      ext i j; simp [Ht]
    have e3 : M.map (starRingEnd ℂ) = M := by
      ext i j
      simp only [M, MaskedHadamardClassNumbering.maskDiagonal, Matrix.map_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [Matrix.map_mul, Matrix.map_mul, e1, e2, e3]
    simp only [Z₀, U, MaskedDoubleHadamardForm.normalizedSource, Matrix.smul_mul, Matrix.mul_smul,
      conjTranspose_smul, smul_smul, hadamardClassScale_adjoint, hadamardClassScale_mul_self]
    rfl
  rw [mul_one, passageBlock_mate_grade hN lawsQL hN I I', lawsQL.power_one, tr, hZ, Matrix.mul_smul,
    Matrix.smul_mul, comm']

set_option maxHeartbeats 1000000 in
/-- **Every block of both outer codes keeps the corner** (Lemma 15.16): on the left carrier at grade
one, with the passage of `O_R` the transported charged passage at grade one and that of `O_L` the
charged passage of the left chart at grade `N − 1`, every block `B` satisfies `B U_m = U_m (U_m^* B U_m)`,
`U_m` the masked source. -/
theorem OddSupportPair.cornerCarrier_keep
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))
      charts.right.chargedPassage
    let Q_L := charts.left.chargedPassage
    ∀ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (L1 : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      L1.pass true = carrierPowerPassage P_L 1 →
      L1.pass false = carrierPowerPassage Q_L ((period - 1) * 1) →
      ∀ s (x x' : (outerCodeFamily VL VR hL hR).X s),
        passageBlock (L1.pass s) x x' * charts.right.maskedSource =
          charts.right.maskedSource *
            (charts.right.maskedSourceᴴ * passageBlock (L1.pass s) x x' * charts.right.maskedSource) := by
  intro VR VL P_L Q_L hL hR L1 h1 h2 s x x'
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  have iso := charts.right.maskedSource_isometry hadamard
  have hZ := charts.right.maskedSource_mul_conjTranspose
  apply keep_of_commute _ iso
  rw [hZ]
  cases s
  · rw [h2]
    exact pair.leftBlocks_commute_corner C finite charts x x'
  · obtain ⟨-, -, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
    obtain ⟨-, -, -, -, blocks, -⟩ := pair.corner_of_cyclic C charts
    rw [h1]
    have herm : (passageBlock (carrierPowerPassage P_L 1) x x')ᴴ = passageBlock (carrierPowerPassage P_L 1) x x' :=
      lawsPL.herm x x'
    rw [lawsPL.power_one] at herm ⊢
    set Z₀ := MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *
      MaskedHadamardClassNumbering.maskDiagonal (S := pair.rightSupport) *
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))ᴴ
    have hb : passageBlock P_L x x' * Z₀ = if x = x' then Z₀ else 0 := blocks x x'
    have hZh : Z₀ᴴ = Z₀ := by
      simp only [Z₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        MaskedHadamardClassNumbering.maskDiagonal, Matrix.diagonal_conjTranspose]
      congr 2
      ext i j
      by_cases h : i ∈ pair.rightSupport <;> simp [Matrix.diagonal_apply, h]
    have hb' : Z₀ * passageBlock P_L x x' = if x = x' then Z₀ else 0 := by
      have := congrArg Matrix.conjTranspose hb
      rw [Matrix.conjTranspose_mul, herm, hZh] at this
      rw [this]
      split_ifs <;> simp [hZh]
    exact hb.trans hb'.symm

/-- **The corner of the wire as a carrier of the outer codes** (Lemma 15.16): the restriction of the
left carrier at grade one to the range of the masked source, `Y_S = U Y`. -/
def OddSupportPair.cornerCarrier
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    {hL : SelfPassageLaws (restrictBetweenCurrentCharts charts.left.classInclusion
      charts.left.classInclusion charts.left.neutralPassage)}
    {hR : SelfPassageLaws (restrictBetweenCurrentCharts charts.right.classInclusion
      charts.right.classInclusion charts.right.neutralPassage)}
    (L1 : (outerCodeFamily _ _ hL hR).Carrier (Fin q))
    (h1 : L1.pass true = carrierPowerPassage (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) 1)
    (h2 : L1.pass false = carrierPowerPassage charts.left.chargedPassage ((period - 1) * 1)) :
    (outerCodeFamily _ _ hL hR).Carrier pair.rightSupport :=
  L1.restrict charts.right.maskedSource
    (charts.right.maskedSource_isometry
      (core_isHadamard_of_cyclic C (pair.right.rightSupport_nonempty.choose.pos)))
    (pair.cornerCarrier_keep C finite charts hL hR L1 h1 h2)

end SymPlGH.Evaluation.Odd
