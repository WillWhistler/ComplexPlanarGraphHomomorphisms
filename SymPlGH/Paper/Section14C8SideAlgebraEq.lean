module

public import SymPlGH.Paper.Section14C8SideParity
public import SymPlGH.Paper.Section14LeafF8SideAlgebraEq

/-!
# The algebra of the left side of `C₈` is `span{I, X, X², X³}`

Section 14, the worked instance "The matrix `C₈` on two parallel edges", the paragraph on the algebras of the sides:
for a presentation whose block reads `C₈`, with residue orders `2`, even grades and fields independent of the bit
`x₂` (the weight `1` at the even degree classes), under finite type at the four-leg neutral contour, the span of the
atoms of the code of every native uniform code model of the left colour wire is `span{I, X, X², X³}`
(`sideAlgebra_eq`). The inclusion `⊇` is `powers_le_code` (the series `Φ^*Φ` of the channel of the weight and its
adjoint); for `⊆`, the adjacent tensor of the atoms has the parity property for the bit `x₁`
(`parityProperty_atomsC8`), so the vacuum atom `E₀` vanishes between colours that differ in `x₁`; absorbed by the
powers of `X` it is `[x₁ = z₁] / 4` (`vac_applyC8`), so there are four atoms, the labels `g ∈ ℤ/4`
(`card_atoms_eq_fourC8`), as many as independent powers of `X` (`XC_linearIndependent`). The bank classes of a
selected left shore are the two parts `{x₁ = 0}`, `{x₁ = 1}` (`classes_iff_part`). The algebra of a side is the group
algebra of a cyclic group that permutes the colours, although `C₈` is the character table of no group.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ExamplesC8

open SymPlGH.TwoSorted SymPlGH SymPlGH.Evaluation.Structural SymPlGH.Paper.LeafF8
open SymPlGH.Paper.EvenWeights (adjacentTensor channelContour_false)
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)
open scoped Matrix

/-! ### The powers of `X` as permutation matrices -/

/-- The colour `X^{-k} x`: `X^k (x, z) = [z = X^{-k} x]`. -/
def pk : Fin 4 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![5, 0, 3, 6, 1, 4, 7, 2], ![4, 5, 6, 7, 0, 1, 2, 3], ![1, 4, 7, 2, 5, 0, 3, 6]]

theorem Xk_eq_pk : ∀ k : Fin 4, Xk k = Matrix.of fun x z => if z = pk k x then 1 else 0 := by
  decide +kernel

theorem XC_apply (k : Fin 4) (x z : Fin 8) : XC k x z = if z = pk k x then 1 else 0 := by
  have h := congrFun (congrFun (Xk_eq_pk k) x) z
  simp only [XC, Matrix.map_apply]
  rw [h, Matrix.of_apply]
  split_ifs <;> simp

theorem XC_mul_apply (k : Fin 4) (M : Matrix (Fin 8) (Fin 8) ℂ) (x z : Fin 8) :
    (XC k * M) x z = M (pk k x) z := by
  rw [Matrix.mul_apply]
  simp only [XC_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (pk k x), ite_eq_left (Finset.mem_univ _)]

/-- **Two colours lie in one part exactly when a power of `X` takes the one to the other.** -/
theorem bitC_eq_iff : ∀ x y : Fin 8, bitC x = bitC y ↔ ∃ k : Fin 4, y = pk k x := by decide

/-- The four powers of `X` are linearly independent. -/
theorem XC_linearIndependent : LinearIndependent ℂ XC := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have orb : ∀ m : Fin 4, ∃ x : Fin 8, ∀ k' : Fin 4, (0 = pk k' x ↔ k' = m) := by decide
  obtain ⟨x, hx⟩ := orb k
  have h := congrFun (congrFun hg x) 0
  rw [Matrix.sum_apply] at h
  have term : ∀ m : Fin 4, (g m • XC m) x 0 = if m = k then g m else 0 := by
    intro m
    rw [Matrix.smul_apply, smul_eq_mul, XC_apply, if_congr (hx m) rfl rfl]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun m _ => term m, Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ _)] at h
  exact h

/-- `E₀ = ¼ Σ_k X^k`. -/
def averageC : Matrix (Fin 8) (Fin 8) ℂ := (4 : ℂ)⁻¹ • ∑ k, XC k

theorem XC_mul_averageC (m : Fin 4) : XC m * averageC = averageC := by
  unfold averageC
  rw [Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  simp only [XC_mul]
  exact Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)

theorem averageC_mulVec_one : averageC *ᵥ (1 : Fin 8 → ℂ) = 1 := by
  unfold averageC
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [show ∀ k, XC k *ᵥ (1 : Fin 8 → ℂ) = 1 from fun k => XC_mulVec_one k]
  funext i
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, nsmul_eq_mul]
  norm_num

variable {P : Presentation 8 8} {R : ResiduePalette P}
  (hL2 : R.leftOrder = 2) (hR2 : R.rightOrder = 2)
  (gL : ∀ i, Even (R.left_grade i)) (gR : ∀ i, Even (R.right_grade i))
  (fL : ∀ i (x : Fin 8), P.field.complexEmbedding (P.leftFields.get i (x + 4)) =
    P.field.complexEmbedding (P.leftFields.get i x))
  (fR : ∀ i (x : Fin 8), P.field.complexEmbedding (P.rightFields.get i (x + 4)) =
    P.field.complexEmbedding (P.rightFields.get i x))
  (hblock : ∀ x y : Fin 8, P.field.complexEmbedding (P.block x y) = (c8 x y : ℂ))
  (finite : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord false)
    (neutralChannelWord false))).Finite)
  (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding)

include hblock finite in
/-- **The atom fixing the vector `1` is absorbed by every power `X^k`**: it lies under `E₀`. -/
theorem power_mul_atom (hL : R.leftOrder ∣ 2) (hR : R.rightOrder ∣ 2) (root : Fin C.split.blockCount)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : Fin 8 → ℂ) = if a = root then 1 else 0)
    (k : Fin 4) : XC k * C.split.codeAtom root = C.split.codeAtom root := by
  have mem : averageC ∈ C.codeAtoms.code := by
    unfold averageC
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      power_mem_code R hL hR hblock finite C k)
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

include hL2 hR2 gL gR fL fR hblock in
theorem digitDataC8 : DigitDataC8 P R P.field.complexEmbedding :=
  ⟨hblock, hL2 ▸ even_two, hR2 ▸ even_two, gL, gR, fL, fR⟩

include hL2 hR2 gL gR fL fR hblock in
/-- **The adjacent tensor of the atoms has the parity property for `C₈`**: it is read by the plane placement of the
commutant projection of the code. -/
theorem parityProperty_atomsC8 : ParityPropertyC8 (adjacentTensor C.codeAtoms) := by
  obtain ⟨G, s, live, read⟩ := C.codePlacement
  have embedLive : P.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr live
  have hd0 : (C.split.size C.codeVacuum : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (C.split.size_pos _).ne'
  refine parityPropertyC8_of_read (parityProperty_leftC8 G.gadget channelContour_false
    (digitDataC8 hL2 hR2 gL gR fL fR hblock) (neutral_of_operator8 G)) (div_ne_zero embedLive hd0) fun u => ?_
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

include hL2 hR2 gL gR fL fR hblock finite in
/-- **The vacuum atom is `E₀ = [x₁ = z₁] / s`**: it is the average over the parts `{x₁ = 0}`, `{x₁ = 1}`. -/
theorem vac_applyC8 (x y : Fin 8) :
    C.codeAtoms.P C.codeAtoms.vac x y = if bitC x = bitC y then 1 / (C.codeAtoms.s : ℂ) else 0 := by
  have hL : R.leftOrder ∣ 2 := hL2 ▸ dvd_rfl
  have hR : R.rightOrder ∣ 2 := hR2 ▸ dvd_rfl
  have flat := C.codeAtoms_flatInput finite
  split_ifs with hb
  · obtain ⟨k, hk⟩ := (bitC_eq_iff x y).mp hb
    have absorb := power_mul_atom hblock finite C hL hR C.codeVacuum C.codeVacuum_spec k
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
  · exact vac_eq_zero_of_bitC_ne C.codeAtoms flat (parityProperty_atomsC8 hL2 hR2 gL gR fL fR hblock C) hb

include hL2 hR2 gL gR fL fR hblock finite in
/-- **There are four atoms**, the four labels `g ∈ ℤ/4`. -/
theorem card_atoms_eq_fourC8 : C.codeAtoms.s = 4 := by
  have row := congrFun C.codeAtoms.unit 0
  simp only [Matrix.mulVec, dotProduct, mul_one, vac_applyC8 hL2 hR2 gL gR fL fR hblock finite C] at row
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    show (Finset.univ.filter fun y : Fin 8 => bitC 0 = bitC y).card = 4 by decide, nsmul_eq_mul] at row
  have hs : (C.codeAtoms.s : ℂ) ≠ 0 := s_ne_zero8 C.codeAtoms
  have : (C.codeAtoms.s : ℂ) = 4 := by
    field_simp at row
    linear_combination -row
  exact_mod_cast this

include hL2 hR2 gL gR fL fR hblock finite in
/-- **The algebra of the left side of `C₈` is `span{I, X, X², X³}`** (Section 14, "The matrix `C₈` on two parallel
edges", the paragraph on the algebras of the sides): the span of the atoms of the code of every native uniform code
model of the left colour wire is the span of the powers of the permutation `X` of the colours with the cycles
`0 → 1 → 4 → 5` and `2 → 7 → 6 → 3`. -/
theorem sideAlgebra_eq : C.codeAtoms.code = Submodule.span ℂ (Set.range XC) := by
  have hL : R.leftOrder ∣ 2 := hL2 ▸ dvd_rfl
  have hR : R.rightOrder ∣ 2 := hR2 ▸ dvd_rfl
  have le := powers_le_code R hL hR hblock finite C
  refine (Submodule.eq_of_le_of_finrank_le le ?_).symm
  rw [finrank_span_eq_card XC_linearIndependent, Fintype.card_fin]
  calc Module.finrank ℂ C.codeAtoms.code ≤ Fintype.card C.codeAtoms.A := finrank_range_le_card _
    _ = 4 := card_atoms_eq_fourC8 hL2 hR2 gL gR fL fR hblock finite C

include hL2 hR2 gL gR fL fR hblock in
/-- **The bank classes of a selected left shore are the parts `{x₁ = 0}`, `{x₁ = 1}`.** -/
theorem classes_iff_part (DL : NativeBankShoreData C) (i j : Fin 8) :
    DL.classes.r i j ↔ bitC i = bitC j := by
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
    have hv := vac_applyC8 hL2 hR2 gL gR fL fR hblock DL.finiteHost C i j
    rw [ite_eq_right hb] at hv
    change C.split.codeAtom C.codeVacuum i j = 0 at hv
    rw [vac, DL.average, Matrix.map_apply] at hv
    unfold Core.matrixClassAverage at hv
    rw [ite_eq_left hij, Complex.ofReal_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at hv
    exact (Finset.card_pos.mpr ⟨i, (Core.mem_matrixAverageClass DL.classes).mpr (DL.classes.refl' i)⟩).ne' hv
  · intro hb
    obtain ⟨k, hk⟩ := (bitC_eq_iff j i).mp hb.symm
    have h := congrFun (congrFun (power_mul_atom hblock DL.finiteHost C hL hR DL.root DL.line k) j) j
    rw [XC_mul_apply, ← hk, DL.average] at h
    change ((Core.matrixClassAverage DL.classes i j : ℝ) : ℂ) =
      ((Core.matrixClassAverage DL.classes j j : ℝ) : ℂ) at h
    unfold Core.matrixClassAverage at h
    by_contra hn
    have hn' : ¬ DL.classes.r i j := hn
    rw [ite_eq_right hn', ite_eq_left (DL.classes.refl' j)] at h
    have pos : (0 : ℝ) < ((Core.matrixAverageClass DL.classes j).card : ℝ)⁻¹ := by
      apply inv_pos.mpr
      exact_mod_cast Finset.card_pos.mpr ⟨j, (Core.mem_matrixAverageClass DL.classes).mpr (DL.classes.refl' j)⟩
    have := Complex.ofReal_injective h
    linarith

end SymPlGH.Paper.ExamplesC8
