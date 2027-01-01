module

public import SymPlGH.Paper.Section14LeafF8SideParity

/-!
# The algebra of the left side of `F₈` is `span{I, X², X⁴, X⁶}`

Section 14, the paragraph on `F₈`, "The algebras of the sides": for a presentation whose block reads `ζ^{xy}`, with
residue orders `2`, even grades and fields independent of the digit `x₂` (the weight `1` at the even degree classes),
under finite type at the four-leg neutral contour, the span of the atoms of the code of every native uniform code model
of the left colour wire is the span of the translations `X^{2k}` (`sideAlgebra_eq`). The inclusion `⊇` is
`translations_le_code` (the gadget of the expectation of the sides); for `⊆`, the adjacent tensor of the atoms has the
parity property (`parityProperty_atoms`), so the vacuum atom vanishes between colours of different parity; absorbed by
the translations it is `[x ≡ y mod 2] / 4` (`vac_apply`), so there are four atoms (`card_atoms_eq_four`), as many as
independent translations (`X2_linearIndependent`). The bank classes of a selected left shore are the parity classes
(`classes_iff_parity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH SymPlGH.Evaluation.Structural
open SymPlGH.Paper.EvenWeights (adjacentTensor channelContour_false)
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)
open scoped Matrix

theorem neutral_of_operator8 {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    (G : MarkedRectangularOperator R (neutralChannelWord side) (neutralChannelWord side) (fun _ => 0) (fun _ => 0))
    (i : Fin (2 + 2)) : R.CurrentNeutral side (G.gadget.portCurrent i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h := G.entry j.rev
    rw [Fin.rev_rev, add_zero] at h
    fin_cases j <;> exact h
  · have h := G.exit j
    rw [sub_zero] at h
    fin_cases j <;> exact h

theorem tr_point : ∀ k m : ZMod 4, (zc (show Fin 8 from tr k) = zc 0 + tr m) ↔ m = k := by decide

theorem X2_linearIndependent : LinearIndependent ℂ X2 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h := congrFun (congrFun hg 0) (show Fin 8 from tr k)
  rw [Matrix.sum_apply] at h
  have term : ∀ m : ZMod 4, (g m • X2 m) 0 (show Fin 8 from tr k) = if m = k then g m else 0 := by
    intro m
    rw [Matrix.smul_apply, smul_eq_mul]
    unfold X2
    rw [if_congr (tr_point k m) rfl rfl]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun m _ => term m, Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ _)] at h
  exact h

variable {P : Presentation 8 8} {R : ResiduePalette P}
  (hL2 : R.leftOrder = 2) (hR2 : R.rightOrder = 2)
  (gL : ∀ i, Even (R.left_grade i)) (gR : ∀ i, Even (R.right_grade i))
  (fL : ∀ i (x : Fin 8), P.field.complexEmbedding (P.leftFields.get i (x + 4)) =
    P.field.complexEmbedding (P.leftFields.get i x))
  (fR : ∀ i (x : Fin 8), P.field.complexEmbedding (P.rightFields.get i (x + 4)) =
    P.field.complexEmbedding (P.rightFields.get i x))
  (fourier : ∀ x y : Fin 8, P.field.complexEmbedding (P.block x y) = e (x.val * y.val))
  (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord false)
    (neutralChannelWord false))).Finite)
  (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding)

include hL2 hR2 gL gR fL fR fourier in
theorem digitData : DigitData P R P.field.complexEmbedding :=
  ⟨fun x y => by rw [fourier, natCast_val_eq, natCast_val_eq], hL2 ▸ even_two, hR2 ▸ even_two, gL, gR, fL, fR⟩

include hL2 hR2 gL gR fL fR fourier in
/-- **The adjacent tensor of the atoms has the parity property**: it is read by the plane placement of the commutant
projection of the code. -/
theorem parityProperty_atoms : ParityProperty8 (adjacentTensor C.codeAtoms) := by
  obtain ⟨G, s, live, read⟩ := C.codePlacement
  have embedLive : P.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr live
  have hd0 : (C.split.size C.codeVacuum : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (C.split.size_pos _).ne'
  refine parityProperty8_of_read (parityProperty_left8 G.gadget channelContour_false
    (digitData hL2 hR2 gL gR fL fR fourier) (neutral_of_operator8 G)) (div_ne_zero embedLive hd0) fun u => ?_
  have h := congrFun (congrFun read (u 2, u 3)) (u 1, u 0)
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at h
  have lhs : (G.gadget.tensor fun j => .inl (u j)) =
      G.table (physicalChannelNumbering leftColour (u 2, u 3)) (physicalChannelNumbering leftColour (u 1, u 0)) := by
    rw [MarkedRectangularOperator.table, Matrix.of_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [lhs, h, NativeUniformCodeModel.commutantChannel_apply]
  simp only [adjacentTensor, NativeUniformCodeModel.codeAtoms_P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : star (C.split.codeAtom a (u 1) (u 0)) = C.split.codeAtom a (u 0) (u 1) := by
    have := congrFun (congrFun (C.split.codeAtom_hermitian a).eq (u 0)) (u 1)
    simpa [Matrix.conjTranspose_apply] using this
  rw [hs]
  field_simp

theorem bit8_eq_iff : ∀ x y : Fin 8, bit8 x = bit8 y ↔ ∃ k : ZMod 4, zc y = zc x + tr k := by decide

include hL2 hR2 gL gR fL fR fourier finite in
/-- **The vacuum atom is `[x ≡ y mod 2] / s`.** -/
theorem vac_apply (x y : Fin 8) :
    C.codeAtoms.P C.codeAtoms.vac x y = if bit8 x = bit8 y then 1 / (C.codeAtoms.s : ℂ) else 0 := by
  have hL : R.leftOrder ∣ 2 := hL2 ▸ dvd_rfl
  have hR : R.rightOrder ∣ 2 := hR2 ▸ dvd_rfl
  have flat := C.codeAtoms_flatInput finite
  split_ifs with hb
  · obtain ⟨k, hk⟩ := (bit8_eq_iff x y).mp hb
    have absorb := translation_mul_atom (hL := hL) (hR := hR) (fourier := fourier) finite C C.codeVacuum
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
  · exact vac_eq_zero_of_bit_ne8 C.codeAtoms flat (parityProperty_atoms hL2 hR2 gL gR fL fR fourier C) hb

include hL2 hR2 gL gR fL fR fourier finite in
/-- **There are four atoms.** -/
theorem card_atoms_eq_four : C.codeAtoms.s = 4 := by
  have row := congrFun C.codeAtoms.unit 0
  simp only [Matrix.mulVec, dotProduct, mul_one, vac_apply hL2 hR2 gL gR fL fR fourier finite C] at row
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    show (Finset.univ.filter fun y : Fin 8 => bit8 0 = bit8 y).card = 4 by decide, nsmul_eq_mul] at row
  have hs : (C.codeAtoms.s : ℂ) ≠ 0 := s_ne_zero8 C.codeAtoms
  have : (C.codeAtoms.s : ℂ) = 4 := by
    field_simp at row
    linear_combination -row
  exact_mod_cast this

include hL2 hR2 gL gR fL fR fourier finite in
/-- **The algebra of the left side of `F₈` is `span{I, X², X⁴, X⁶}`** (Section 14, "The algebras of the sides"):
the span of the atoms of the code of every native uniform code model of the left colour wire is the span of the
translations `X^{2k}` by even numbers. -/
theorem sideAlgebra_eq : C.codeAtoms.code = Submodule.span ℂ (Set.range X2) := by
  have hL : R.leftOrder ∣ 2 := hL2 ▸ dvd_rfl
  have hR : R.rightOrder ∣ 2 := hR2 ▸ dvd_rfl
  have le := translations_le_code R hL hR fourier finite C
  refine (Submodule.eq_of_le_of_finrank_le le ?_).symm
  rw [finrank_span_eq_card X2_linearIndependent, ZMod.card]
  calc Module.finrank ℂ C.codeAtoms.code ≤ Fintype.card C.codeAtoms.A := finrank_range_le_card _
    _ = 4 := card_atoms_eq_four hL2 hR2 gL gR fL fR fourier finite C

include hL2 hR2 gL gR fL fR fourier in
/-- **The bank classes of a selected left shore are the parity classes.** -/
theorem classes_iff_parity (DL : NativeBankShoreData C) (i j : Fin 8) :
    DL.classes.r i j ↔ bit8 i = bit8 j := by
  have hL : R.leftOrder ∣ 2 := hL2 ▸ dvd_rfl
  have hR : R.rightOrder ∣ 2 := hR2 ▸ dvd_rfl
  constructor
  · intro hij
    by_contra hb
    have vac : C.codeVacuum = DL.root := by
      have h1 := C.codeVacuum_spec DL.root
      rw [DL.line, ite_eq_left rfl] at h1
      by_contra ne
      rw [ite_eq_right (Ne.symm ne)] at h1
      exact one_ne_zero (congrFun h1 0)
    have hv := vac_apply hL2 hR2 gL gR fL fR fourier DL.finiteHost C i j
    rw [ite_eq_right hb] at hv
    change C.split.codeAtom C.codeVacuum i j = 0 at hv
    rw [vac, DL.average, Matrix.map_apply] at hv
    unfold Core.matrixClassAverage at hv
    rw [ite_eq_left hij, Complex.ofReal_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at hv
    exact (Finset.card_pos.mpr ⟨i, (Core.mem_matrixAverageClass DL.classes).mpr (DL.classes.refl' i)⟩).ne' hv
  · intro hb
    obtain ⟨k, hk⟩ := (bit8_eq_iff j i).mp hb.symm
    exact classes_of_translation (hL := hL) (hR := hR) (fourier := fourier) C DL j i k hk

end SymPlGH.Paper.LeafF8
