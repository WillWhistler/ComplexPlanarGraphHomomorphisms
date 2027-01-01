module

public import SymPlGH.Paper.Section14LeafF8SideAlgebraEq
public import SymPlGH.Problem.Marked.MarkedShoreSwap
public import SymPlGH.Problem.NativeRight.NativeRightCarryChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The algebra of the right side of `F₈` is `span{I, Y², Y⁴, Y⁶}`

Section 14, the paragraph on `F₈`, "The algebras of the sides", for the right side. The Fourier matrix is symmetric,
so the argument for the left side applies after the two shores are exchanged: a native gadget with its terminals on
the right shore is, with both shores exchanged (`MarkedRectangularOperator.swapShores`), a native gadget of the
transposed palette with its terminals on the left shore and the same table.

* `sideExpectation_mem_right`: the expectation of the sides is placed on the right colour wire by the exchanged gadget
  of the left side.
* `translations_le_code_right`: every translation `Y^{2k}` lies in the algebra of the right side.
* `parityProperty_atoms_right`: the adjacent tensor of the atoms has the parity property, read through the exchanged
  placement of the commutant projection.
* `sideAlgebra_eq_right`: the span of the atoms of the code of every native uniform code model of the right colour
  wire is the span of the translations `Y^{2k}` by even numbers.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH SymPlGH.Evaluation.Structural FieldReaderCycle
open SymPlGH.Paper.EvenWeights (adjacentTensor)
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)
open scoped Matrix

local notation "entries" => SymPlGH.ChannelProjection.entries

variable {P : Presentation 8 8} (R : ResiduePalette P) (hL : R.leftOrder ∣ 2) (hR : R.rightOrder ∣ 2)
  (fourier : ∀ x y : Fin 8, P.field.complexEmbedding (P.block x y) = e (x.val * y.val))

theorem fourier_transpose (fourier : ∀ x y : Fin 8, P.field.complexEmbedding (P.block x y) = e (x.val * y.val)) :
    ∀ x y : Fin 8, P.transpose.field.complexEmbedding (P.transpose.block x y) = e (x.val * y.val) := by
  intro x y
  change P.field.complexEmbedding (P.block y x) = _
  rw [fourier, mul_comm]

theorem word_not_false : Bool.not ∘ neutralChannelWord false = neutralChannelWord true := by
  funext i; fin_cases i <;> rfl

/-- **The expectation of the sides on the right colour wire**: the gadget of the left side with both shores
exchanged. -/
def sideOperatorRight :
    MarkedRectangularOperator R (neutralChannelWord true) (neutralChannelWord true) (fun _ => 0) (fun _ => 0) :=
  MarkedRectangularOperator.castWordsAndCurrents (R := R) (sideOperator R.transpose hR hL).swapShores
    word_not_false word_not_false (by funext i; rfl) (by funext i; rfl)

include fourier in
theorem table_sideOperatorRight (a b c d : Fin 8) :
    P.field.complexEmbedding ((sideOperatorRight R hL hR).table ![.inr a, .inr b] ![.inr c, .inr d]) =
      536870912 * sideInd (zc a) (zc b) (zc c) (zc d) := by
  have h := (sideOperator R.transpose hR hL).table_swapShores ![.inl a, .inl b] ![.inl c, .inl d]
  have e1 : (Sum.swap ∘ ![(.inl a : Fin 8 ⊕ Fin 8), .inl b]) = ![.inr a, .inr b] := by
    funext j; fin_cases j <;> rfl
  have e2 : (Sum.swap ∘ ![(.inl c : Fin 8 ⊕ Fin 8), .inl d]) = ![.inr c, .inr d] := by
    funext j; fin_cases j <;> rfl
  rw [e1, e2] at h
  rw [sideOperatorRight, MarkedRectangularOperator.table_castWordsAndCurrents]
  change P.transpose.field.complexEmbedding ((sideOperator R.transpose hR hL).swapShores.table
    ![.inr a, .inr b] ![.inr c, .inr d]) = _
  rw [h]
  exact table_sideOperator R.transpose hR hL P.transpose.field.complexEmbedding (fourier_transpose fourier) a b c d

include hL hR fourier in
/-- **The expectation of the sides is a native anchored expectation on the right colour wire** of `F₈`. -/
theorem sideExpectation_mem_right :
    sideExpectation ∈ NativeAnchoredChannel.expectationFamily R (neutralChannelWord true)
      (physicalChannelNumbering (rightCarryColour 8 8)) P.field.complexEmbedding := by
  refine ⟨⟨⟨sideOperatorRight R hL hR, (2 : P.field.K) ^ 31, ?_, ?_⟩,
    ⟨ZMod 4, inferInstance, sideKraus, 4, by norm_num, rfl⟩,
    normalizedGramChannel_identity sideKraus (by norm_num) sideKraus_covariance,
    normalizedGramChannel_adjoint_identity sideKraus (by norm_num) sideKraus_covariance',
    sideExpectation_uniform⟩, sideExpectation_hermitian, sideExpectation_idempotent⟩
  · intro h
    have := congrArg P.field.complexEmbedding h
    rw [complexEmbedding_two_pow, map_zero] at this
    norm_num at this
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, complexEmbedding_two_pow,
      sideExpectation_apply]
    change P.field.complexEmbedding ((sideOperatorRight R hL hR).table ![.inr a, .inr b] ![.inr c, .inr d]) = _
    rw [table_sideOperatorRight R hL hR fourier]
    ring

include hL hR fourier in
/-- **Every translation `Y^{2k}` lies in the algebra of the right side of `F₈`.** -/
theorem translation_mem_code_right
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord true)
      (neutralChannelWord true))).Finite)
    (C : NativeUniformCodeModel R true (rightCarryColour 8 8) P.field.complexEmbedding) (k : ZMod 4) :
    X2 k ∈ C.codeAtoms.code := by
  have member := sideExpectation_mem_right R hL hR fourier
  obtain ⟨D, one, -, -⟩ := NativeAnchoredChannel.exists_uniformSplit (rightCarryColour 8 8) P.field.complexEmbedding
    (rightCarryColour_complete 8 8) ⟨0⟩ finite member
  obtain ⟨owner, read⟩ := NativeUniformCodeModel.exists_individualCodeAtomPartition C D member one
  have atom (a : Fin D.blockCount) : D.codeAtom a ∈ C.codeAtoms.code := by
    rw [read a]
    refine Submodule.sum_mem _ fun g _ => ?_
    split_ifs
    · exact C.codeAtoms.atom_mem g
    · exact Submodule.zero_mem _
  have fixed := D.commutantChannel_fixes_of_commutes (X2 k) (fun Y hY => commute_of_twirl_fixed Y hY k)
  obtain ⟨c, hc⟩ := D.coefficients_of_code_fixed one _ fixed
  rw [hc]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (atom a)

variable {R hL hR fourier}

include hL hR fourier in
/-- **The atom fixing the vector `1` is absorbed by every translation `Y^{2k}`.** -/
theorem translation_mul_atom_right
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord true)
      (neutralChannelWord true))).Finite)
    (C : NativeUniformCodeModel R true (rightCarryColour 8 8) P.field.complexEmbedding) (root : Fin C.split.blockCount)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : Fin 8 → ℂ) = if a = root then 1 else 0)
    (k : ZMod 4) : X2 k * C.split.codeAtom root = C.split.codeAtom root := by
  have mem : averageE ∈ C.codeAtoms.code := by
    unfold averageE
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      translation_mem_code_right R hL hR fourier finite C k)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
  have hc' : ∑ a : Fin C.split.blockCount, c a • C.split.codeAtom a = averageE := hc
  have unit : (c root) = 1 := by
    have h := averageE_mulVec_one
    rw [← hc', Matrix.sum_mulVec] at h
    have h1 : ∀ a : Fin C.split.blockCount, (c a • C.split.codeAtom a) *ᵥ (1 : Fin 8 → ℂ) =
        if a = root then c a • (1 : Fin 8 → ℂ) else 0 := by
      intro a
      rw [Matrix.smul_mulVec, line]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_ite_eq' Finset.univ root,
      ite_eq_left (Finset.mem_univ _)] at h
    have := congrFun h 0
    simpa using this
  have absorb : averageE * C.split.codeAtom root = C.split.codeAtom root := by
    rw [← hc', Finset.sum_mul]
    have h1 : ∀ a : Fin C.split.blockCount, c a • C.split.codeAtom a * C.split.codeAtom root =
        if a = root then c a • C.split.codeAtom a else 0 := by
      intro a
      rw [Matrix.smul_mul, C.split.codeAtom_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_ite_eq' Finset.univ root,
      ite_eq_left (Finset.mem_univ _), unit, one_smul]
  rw [← absorb, ← Matrix.mul_assoc, X2_mul_averageE]

/-! ### The inclusion `⊆` -/

variable (hL2 : R.leftOrder = 2) (hR2 : R.rightOrder = 2)
  (gL : ∀ i, Even (R.left_grade i)) (gR : ∀ i, Even (R.right_grade i))
  (fL : ∀ i (x : Fin 8), P.field.complexEmbedding (P.leftFields.get i (x + 4)) =
    P.field.complexEmbedding (P.leftFields.get i x))
  (fR : ∀ i (x : Fin 8), P.field.complexEmbedding (P.rightFields.get i (x + 4)) =
    P.field.complexEmbedding (P.rightFields.get i x))
  (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord true)
    (neutralChannelWord true))).Finite)
  (C : NativeUniformCodeModel R true (rightCarryColour 8 8) P.field.complexEmbedding)

include hL2 hR2 gL gR fL fR fourier in
/-- The hypotheses of the step for the transposed presentation. -/
theorem digitData_transpose : DigitData P.transpose R.transpose P.transpose.field.complexEmbedding :=
  ⟨fun x y => by rw [fourier_transpose fourier, natCast_val_eq, natCast_val_eq],
    by show Even R.rightOrder; rw [hR2]; exact even_two, by show Even R.leftOrder; rw [hL2]; exact even_two,
    gR, gL, fR, fL⟩

include hL2 hR2 gL gR fL fR fourier in
/-- **The adjacent tensor of the atoms of the right code has the parity property**: it is read by the placement of
the commutant projection, with both shores exchanged. -/
theorem parityProperty_atoms_right : ParityProperty8 (adjacentTensor C.codeAtoms) := by
  obtain ⟨G, s, live, read⟩ := C.codePlacement
  have embedLive : P.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr live
  have hd0 : (C.split.size C.codeVacuum : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (C.split.size_pos _).ne'
  have hword : ∀ i, operatorContour (Bool.not ∘ neutralChannelWord true) (Bool.not ∘ neutralChannelWord true) i =
      false := by
    intro i; fin_cases i <;> rfl
  have neutral : ∀ i, R.transpose.CurrentNeutral false (G.swapShores.gadget.portCurrent i) := by
    intro i
    have h1 : G.swapShores.gadget.portCurrent i = (G.gadget.portCurrent i).swap :=
      ResidueBoundaryGadget.swapShores_portCurrent G.gadget (fun j => by fin_cases j <;> rfl) i
    rw [h1]
    exact neutral_of_operator8 G i
  have par := parityProperty_left8 G.swapShores.gadget hword (digitData_transpose hL2 hR2 gL gR fL fR (fourier := fourier))
    neutral
  have swapT : ∀ u : Fin 4 → Fin 8, P.transpose.field.complexEmbedding (G.swapShores.gadget.tensor fun j => .inl (u j)) =
      P.field.complexEmbedding (G.gadget.tensor fun j => .inr (u j)) := by
    intro u
    have := G.gadget.swapShores_tensor (fun i => by
      change operatorContour (Bool.not ∘ neutralChannelWord true) (Bool.not ∘ neutralChannelWord true) i = _
      fin_cases i <;> rfl) (fun j => (.inr (u j) : Fin 8 ⊕ Fin 8))
    exact congrArg P.field.complexEmbedding this
  refine parityProperty8_of_read (g := fun u => P.field.complexEmbedding (G.gadget.tensor fun j => .inr (u j)))
    (fun sep u i => by
      have h := par (by
        intro a b hab
        obtain ⟨v, hv, hb⟩ := sep a b hab
        exact ⟨v, by beta_reduce; rw [swapT]; exact hv, hb⟩) u i
      simpa only [swapT] using h)
    (div_ne_zero embedLive hd0) fun u => ?_
  have h := congrFun (congrFun read (u 2, u 3)) (u 1, u 0)
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at h
  have lhs : (G.gadget.tensor fun j => .inr (u j)) =
      G.table (physicalChannelNumbering (rightCarryColour 8 8) (u 2, u 3))
        (physicalChannelNumbering (rightCarryColour 8 8) (u 1, u 0)) := by
    rw [MarkedRectangularOperator.table, Matrix.of_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  change P.field.complexEmbedding (G.gadget.tensor fun j => .inr (u j)) = _
  rw [lhs, h, NativeUniformCodeModel.commutantChannel_apply]
  simp only [adjacentTensor, NativeUniformCodeModel.codeAtoms_P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : star (C.split.codeAtom a (u 1) (u 0)) = C.split.codeAtom a (u 0) (u 1) := by
    have := congrFun (congrFun (C.split.codeAtom_hermitian a).eq (u 0)) (u 1)
    simpa [Matrix.conjTranspose_apply] using this
  rw [hs]
  field_simp

include hL2 hR2 gL gR fL fR fourier finite in
/-- **The vacuum atom of the right code is `[x ≡ y mod 2] / s`.** -/
theorem vac_apply_right (x y : Fin 8) :
    C.codeAtoms.P C.codeAtoms.vac x y = if bit8 x = bit8 y then 1 / (C.codeAtoms.s : ℂ) else 0 := by
  have hL : R.leftOrder ∣ 2 := hL2 ▸ dvd_rfl
  have hR : R.rightOrder ∣ 2 := hR2 ▸ dvd_rfl
  have flat := C.codeAtoms_flatInput finite
  split_ifs with hb
  · obtain ⟨k, hk⟩ := (bit8_eq_iff x y).mp hb
    have absorb := translation_mul_atom_right (hL := hL) (hR := hR) (fourier := fourier) finite C C.codeVacuum
      C.codeVacuum_spec k
    have shift : ∀ z, C.split.codeAtom C.codeVacuum y z = C.split.codeAtom C.codeVacuum x z := by
      intro z
      have := congrFun (congrFun absorb x) z
      rw [Matrix.mul_apply] at this
      simp only [X2, ite_mul, one_mul, zero_mul] at this
      rw [← hk, sum_zc_ite (zc y) (fun v => C.split.codeAtom C.codeVacuum v z)] at this
      exact this
    have herm := congrFun (congrFun (C.split.codeAtom_hermitian C.codeVacuum).eq x) y
    rw [Matrix.conjTranspose_apply] at herm
    change C.split.codeAtom C.codeVacuum x y = _
    rw [← herm, shift, ← NativeUniformCodeModel.codeAtoms_P]
    change star (C.codeAtoms.P C.codeAtoms.vac x x) = _
    rw [C.codeAtoms.diag_eq flat, star_div₀, star_one, star_natCast]
  · exact vac_eq_zero_of_bit_ne8 C.codeAtoms flat (parityProperty_atoms_right hL2 hR2 gL gR fL fR (fourier := fourier) C) hb

include hL2 hR2 gL gR fL fR fourier finite in
/-- **The right code has four atoms.** -/
theorem card_atoms_eq_four_right : C.codeAtoms.s = 4 := by
  have row := congrFun C.codeAtoms.unit 0
  simp only [Matrix.mulVec, dotProduct, mul_one, vac_apply_right hL2 hR2 gL gR fL fR (fourier := fourier) finite C] at row
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    show (Finset.univ.filter fun y : Fin 8 => bit8 0 = bit8 y).card = 4 by decide, nsmul_eq_mul] at row
  have hs : (C.codeAtoms.s : ℂ) ≠ 0 := s_ne_zero8 C.codeAtoms
  have : (C.codeAtoms.s : ℂ) = 4 := by
    field_simp at row
    linear_combination -row
  exact_mod_cast this

include hL2 hR2 gL gR fL fR fourier finite in
/-- **The algebra of the right side of `F₈` is `span{I, Y², Y⁴, Y⁶}`**: the span of the atoms of the code of every
native uniform code model of the right colour wire is the span of the translations by even numbers. -/
theorem sideAlgebra_eq_right : C.codeAtoms.code = Submodule.span ℂ (Set.range X2) := by
  have hL : R.leftOrder ∣ 2 := hL2 ▸ dvd_rfl
  have hR : R.rightOrder ∣ 2 := hR2 ▸ dvd_rfl
  have le : Submodule.span ℂ (Set.range X2) ≤ C.codeAtoms.code := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact translation_mem_code_right R hL hR fourier finite C k
  refine (Submodule.eq_of_le_of_finrank_le le ?_).symm
  rw [finrank_span_eq_card X2_linearIndependent, ZMod.card]
  calc Module.finrank ℂ C.codeAtoms.code ≤ Fintype.card C.codeAtoms.A := finrank_range_le_card _
    _ = 4 := card_atoms_eq_four_right hL2 hR2 gL gR fL fR (fourier := fourier) finite C

end SymPlGH.Paper.LeafF8
