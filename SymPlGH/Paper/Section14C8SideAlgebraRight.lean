module

public import SymPlGH.Paper.Section14C8SideAlgebraEq
public import SymPlGH.Paper.Section14LeafF8SideAlgebraRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# The algebra of the right side of `C₈` is `span{I, X, X², X³}`

Section 14, the worked instance "The matrix `C₈` on two parallel edges", the paragraph on the algebras of the sides,
for the right side: `C₈` being symmetric, the argument for the left side applies after the two shores are exchanged.
A native gadget with its terminals on the right shore is, with both shores exchanged
(`MarkedRectangularOperator.swapShores`), a native gadget of the transposed palette with its terminals on the left
shore and the same table.

* `sideExpC_mem_right`: the expectation `Y ↦ Σ_g E_g Y E_g` is placed on the right colour wire by the exchanged
  series `Φ^*Φ` of the left side;
* `parityProperty_atomsC8_right`: the adjacent tensor of the atoms of the right code has the parity property for the
  bit `x₁`;
* `sideAlgebra_eq_right`: the span of the atoms of the code of every native uniform code model of the right colour
  wire is `span{I, X, X², X³}`; with `sideAlgebra_eq`, `A_L = A_R = span{I, X, X², X³}`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.ExamplesC8

open SymPlGH.TwoSorted SymPlGH SymPlGH.Evaluation.Structural FieldReaderCycle SymPlGH.Paper.LeafF8
open SymPlGH.Paper.EvenWeights (adjacentTensor)
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)
open scoped Matrix

local notation "entries" => SymPlGH.ChannelProjection.entries

variable {P : Presentation 8 8} (R : ResiduePalette P) (hL : R.leftOrder ∣ 2) (hR : R.rightOrder ∣ 2)
  (hblock : ∀ x y : Fin 8, P.field.complexEmbedding (P.block x y) = (c8 x y : ℂ))

theorem hblock_transpose (hblock : ∀ x y : Fin 8, P.field.complexEmbedding (P.block x y) = (c8 x y : ℂ)) :
    ∀ x y : Fin 8, P.transpose.field.complexEmbedding (P.transpose.block x y) = (c8 x y : ℂ) := by
  intro x y
  change P.field.complexEmbedding (P.block y x) = _
  rw [hblock, c8_symm]

/-- The series `Φ^*Φ` on the left colour wire. -/
def seriesOp := (chanOperator R hL hR).series (chanStarOperator R hL hR)

include hblock in
theorem table_seriesOp (a b c d : Fin 8) :
    P.field.complexEmbedding ((seriesOp R hL hR).table ![.inl a, .inl b] ![.inl c, .inl d]) =
      P.field.complexEmbedding ((2 : P.field.K) ^ 18) * sideExpC (a, b) (c, d) := by
  have h := congrFun (congrFun (series_read R hL hR hblock) (a, b)) (c, d)
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at h
  exact h

/-- **The expectation of the sides on the right colour wire**: the series of the left side with both shores
exchanged. -/
def seriesOpRight :
    MarkedRectangularOperator R (neutralChannelWord true) (neutralChannelWord true) (fun _ => 0) (fun _ => 0) :=
  MarkedRectangularOperator.castWordsAndCurrents (R := R) (seriesOp R.transpose hR hL).swapShores
    word_not_false word_not_false (by funext i; rfl) (by funext i; rfl)

include hblock in
theorem table_seriesOpRight (a b c d : Fin 8) :
    P.field.complexEmbedding ((seriesOpRight R hL hR).table ![.inr a, .inr b] ![.inr c, .inr d]) =
      P.field.complexEmbedding ((2 : P.field.K) ^ 18) * sideExpC (a, b) (c, d) := by
  have h := (seriesOp R.transpose hR hL).table_swapShores ![.inl a, .inl b] ![.inl c, .inl d]
  have e1 : (Sum.swap ∘ ![(.inl a : Fin 8 ⊕ Fin 8), .inl b]) = ![.inr a, .inr b] := by
    funext j; fin_cases j <;> rfl
  have e2 : (Sum.swap ∘ ![(.inl c : Fin 8 ⊕ Fin 8), .inl d]) = ![.inr c, .inr d] := by
    funext j; fin_cases j <;> rfl
  rw [e1, e2] at h
  rw [seriesOpRight, MarkedRectangularOperator.table_castWordsAndCurrents]
  change P.transpose.field.complexEmbedding ((seriesOp R.transpose hR hL).swapShores.table
    ![.inr a, .inr b] ![.inr c, .inr d]) = _
  rw [h]
  exact table_seriesOp R.transpose hR hL (hblock_transpose hblock) a b c d

include hL hR hblock in
/-- **The expectation of the sides is a native anchored expectation on the right colour wire** of `C₈`. -/
theorem sideExpC_mem_right :
    sideExpC ∈ NativeAnchoredChannel.expectationFamily R (neutralChannelWord true)
      (physicalChannelNumbering (rightCarryColour 8 8)) P.field.complexEmbedding := by
  refine ⟨⟨⟨seriesOpRight R hL hR, (2 : P.field.K) ^ 18, ?_, ?_⟩,
    ⟨Fin 4, inferInstance, krausC, 4, by norm_num, rfl⟩,
    normalizedGramChannel_identity krausC (by norm_num) krausC_covariance,
    normalizedGramChannel_adjoint_identity krausC (by norm_num) krausC_covariance',
    sideExpC_uniform⟩, sideExpC_hermitian, sideExpC_idempotent⟩
  · intro h
    have := congrArg P.field.complexEmbedding h
    rw [complexEmbedding_two_pow, map_zero] at this
    norm_num at this
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    change P.field.complexEmbedding ((seriesOpRight R hL hR).table ![.inr a, .inr b] ![.inr c, .inr d]) = _
    rw [table_seriesOpRight R hL hR hblock]

include hL hR hblock in
/-- **Every power `X^k` lies in the algebra of the right side of `C₈`.** -/
theorem power_mem_code_right
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord true)
      (neutralChannelWord true))).Finite)
    (C : NativeUniformCodeModel R true (rightCarryColour 8 8) P.field.complexEmbedding) (k : Fin 4) :
    XC k ∈ C.codeAtoms.code := by
  have member := sideExpC_mem_right R hL hR hblock
  obtain ⟨D, one, -, -⟩ := NativeAnchoredChannel.exists_uniformSplit (rightCarryColour 8 8) P.field.complexEmbedding
    (rightCarryColour_complete 8 8) ⟨0⟩ finite member
  obtain ⟨owner, read⟩ := NativeUniformCodeModel.exists_individualCodeAtomPartition C D member one
  have atom (a : Fin D.blockCount) : D.codeAtom a ∈ C.codeAtoms.code := by
    rw [read a]
    refine Submodule.sum_mem _ fun g _ => ?_
    split_ifs
    · exact C.codeAtoms.atom_mem g
    · exact Submodule.zero_mem _
  have fixed := D.commutantChannel_fixes_of_commutes (XC k) (fun Y hY => commute_of_twirlC_fixed Y hY k)
  obtain ⟨c, hc⟩ := D.coefficients_of_code_fixed one _ fixed
  rw [hc]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (atom a)

variable {R hL hR hblock}

include hL hR hblock in
/-- **The atom fixing the vector `1` is absorbed by every power `X^k`**, on the right side. -/
theorem power_mul_atom_right
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord true)
      (neutralChannelWord true))).Finite)
    (C : NativeUniformCodeModel R true (rightCarryColour 8 8) P.field.complexEmbedding) (root : Fin C.split.blockCount)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : Fin 8 → ℂ) = if a = root then 1 else 0)
    (k : Fin 4) : XC k * C.split.codeAtom root = C.split.codeAtom root := by
  have mem : averageC ∈ C.codeAtoms.code := by
    unfold averageC
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      power_mem_code_right R hL hR hblock finite C k)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
  have hc' : ∑ a : Fin C.split.blockCount, c a • C.split.codeAtom a = averageC := hc
  have unit : (c root) = 1 := by
    have h := averageC_mulVec_one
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
  have absorb : averageC * C.split.codeAtom root = C.split.codeAtom root := by
    rw [← hc', Finset.sum_mul]
    have h1 : ∀ a : Fin C.split.blockCount, c a • C.split.codeAtom a * C.split.codeAtom root =
        if a = root then c a • C.split.codeAtom a else 0 := by
      intro a
      rw [Matrix.smul_mul, C.split.codeAtom_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_ite_eq' Finset.univ root,
      ite_eq_left (Finset.mem_univ _), unit, one_smul]
  rw [← absorb, ← Matrix.mul_assoc, XC_mul_averageC]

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

include hL2 hR2 gL gR fL fR hblock in
/-- The hypotheses of the step for the transposed presentation. -/
theorem digitDataC8_transpose : DigitDataC8 P.transpose R.transpose P.transpose.field.complexEmbedding :=
  ⟨hblock_transpose hblock,
    by show Even R.rightOrder; rw [hR2]; exact even_two, by show Even R.leftOrder; rw [hL2]; exact even_two,
    gR, gL, fR, fL⟩

include hL2 hR2 gL gR fL fR hblock in
/-- **The adjacent tensor of the atoms of the right code has the parity property for `C₈`**: it is read by the
placement of the commutant projection, with both shores exchanged. -/
theorem parityProperty_atomsC8_right : ParityPropertyC8 (adjacentTensor C.codeAtoms) := by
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
  have par := parityProperty_leftC8 G.swapShores.gadget hword
    (digitDataC8_transpose hL2 hR2 gL gR fL fR (hblock := hblock)) neutral
  have swapT : ∀ u : Fin 4 → Fin 8, P.transpose.field.complexEmbedding (G.swapShores.gadget.tensor fun j => .inl (u j)) =
      P.field.complexEmbedding (G.gadget.tensor fun j => .inr (u j)) := by
    intro u
    have := G.gadget.swapShores_tensor (fun i => by
      change operatorContour (Bool.not ∘ neutralChannelWord true) (Bool.not ∘ neutralChannelWord true) i = _
      fin_cases i <;> rfl) (fun j => (.inr (u j) : Fin 8 ⊕ Fin 8))
    exact congrArg P.field.complexEmbedding this
  refine parityPropertyC8_of_read (g := fun u => P.field.complexEmbedding (G.gadget.tensor fun j => .inr (u j)))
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

include hL2 hR2 gL gR fL fR hblock finite in
/-- **The vacuum atom of the right code is `[x₁ = z₁] / s`.** -/
theorem vac_applyC8_right (x y : Fin 8) :
    C.codeAtoms.P C.codeAtoms.vac x y = if bitC x = bitC y then 1 / (C.codeAtoms.s : ℂ) else 0 := by
  have hL : R.leftOrder ∣ 2 := hL2 ▸ dvd_rfl
  have hR : R.rightOrder ∣ 2 := hR2 ▸ dvd_rfl
  have flat := C.codeAtoms_flatInput finite
  split_ifs with hb
  · obtain ⟨k, hk⟩ := (bitC_eq_iff x y).mp hb
    have absorb := power_mul_atom_right (hL := hL) (hR := hR) (hblock := hblock) finite C C.codeVacuum
      C.codeVacuum_spec k
    have shift : ∀ z, C.split.codeAtom C.codeVacuum y z = C.split.codeAtom C.codeVacuum x z := by
      intro z
      have := congrFun (congrFun absorb x) z
      rw [XC_mul_apply, ← hk] at this
      exact this
    have herm := congrFun (congrFun (C.split.codeAtom_hermitian C.codeVacuum).eq x) y
    rw [Matrix.conjTranspose_apply] at herm
    change C.split.codeAtom C.codeVacuum x y = _
    rw [← herm, shift, ← NativeUniformCodeModel.codeAtoms_P]
    change star (C.codeAtoms.P C.codeAtoms.vac x x) = _
    rw [C.codeAtoms.diag_eq flat, star_div₀, star_one, star_natCast]
  · exact vac_eq_zero_of_bitC_ne C.codeAtoms flat
      (parityProperty_atomsC8_right hL2 hR2 gL gR fL fR (hblock := hblock) C) hb

include hL2 hR2 gL gR fL fR hblock finite in
/-- **The right code has four atoms.** -/
theorem card_atoms_eq_fourC8_right : C.codeAtoms.s = 4 := by
  have row := congrFun C.codeAtoms.unit 0
  simp only [Matrix.mulVec, dotProduct, mul_one,
    vac_applyC8_right hL2 hR2 gL gR fL fR (hblock := hblock) finite C] at row
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    show (Finset.univ.filter fun y : Fin 8 => bitC 0 = bitC y).card = 4 by decide, nsmul_eq_mul] at row
  have hs : (C.codeAtoms.s : ℂ) ≠ 0 := s_ne_zero8 C.codeAtoms
  have : (C.codeAtoms.s : ℂ) = 4 := by
    field_simp at row
    linear_combination -row
  exact_mod_cast this

include hL2 hR2 gL gR fL fR hblock finite in
/-- **The algebra of the right side of `C₈` is `span{I, X, X², X³}`** (Section 14, "The matrix `C₈` on two parallel
edges"): the span of the atoms of the code of every native uniform code model of the right colour wire is the span
of the powers of `X`. -/
theorem sideAlgebra_eq_right : C.codeAtoms.code = Submodule.span ℂ (Set.range XC) := by
  have hL : R.leftOrder ∣ 2 := hL2 ▸ dvd_rfl
  have hR : R.rightOrder ∣ 2 := hR2 ▸ dvd_rfl
  have le : Submodule.span ℂ (Set.range XC) ≤ C.codeAtoms.code := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact power_mem_code_right R hL hR hblock finite C k
  refine (Submodule.eq_of_le_of_finrank_le le ?_).symm
  rw [finrank_span_eq_card XC_linearIndependent, Fintype.card_fin]
  calc Module.finrank ℂ C.codeAtoms.code ≤ Fintype.card C.codeAtoms.A := finrank_range_le_card _
    _ = 4 := card_atoms_eq_fourC8_right hL2 hR2 gL gR fL fR (hblock := hblock) finite C

end SymPlGH.Paper.ExamplesC8
