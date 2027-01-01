module

public import SymPlGH.Paper.Section13LabelWireWord
public import SymPlGH.Paper.Section13ConjugateClosedTransfer

@[expose] public section

attribute [local simp] Function.swap

/-!
# Theorem 13.6 for a label wire on any string

The label wire `V` is the range of a realisable projection on a string `u` of any length, whose
legs carry any degree classes `κ`; its basis is given by an isometric chart `J`. Its equality
structure (the copying tensor, its adjoint and the vector `1`) is realisable, the adjoint of its cup
is realisable, it is closed under conjugation, and the weighted matrix has finitely many lines at
the boundary of four legs of `V`, two in and two out.

* `theorem_13_6_printed_full`: Theorem 13.6 with its last sentence, at this generality, for a palette
  in which the adjoint of the cup and the adjoint of the copying tensor are realisable.
* `theorem_13_6_printed_full_at`: Theorem 13.6 for framed product tables whose entries have a common
  period, with the printed hypotheses only. The adjoints are realisable over a number field `L` closed
  under conjugation that contains the field of the tables (the conjugate of a gadget, Lemma 6.6), and
  the realisable maps and expectations of the conclusion are read over `L`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Structural
  SymPlGH.Paper.LabelWireLabels SymPlGH.TwoSorted.LabelWireWord
open scoped Matrix Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I]
  {u : Fin a → Bool} {κ : Fin a → R.PortCurrent} (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => Fin.append u u
local notation "charge" => Fin.append κ κ
local notation "bank" => R.currentCodeMapBank word word charge charge pair pair
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

open Classical in
/-- **Theorem 13.6 (the labels of a wire), for a label wire on any string.** Let `V` be a label wire
closed under conjugation: the range of a realisable projection on the string `u`, whose legs have
the degree classes `κ`, with the isometric chart `J` of its basis; the copying tensor, its adjoint,
the vector `1` and the adjoint of the cup are realisable, and the entrywise conjugate of the matrix
of every realisable map of `V ⊗ V` to itself is the matrix of a realisable map. Suppose that the
weighted matrix has finitely many lines at the boundary of four legs of `V`, two in and two out.
Then among the realisable expectations there is a least one `E`, with `E F = E = F E` for every
other `F`; it equals its transpose; its split model has multiplicity one and one block size (the
commutant of its range is commutative, its minimal projections `P_a` have one rank, and the range is
the algebra of the matrices commuting with them); the projection onto the commutant is realisable;
and exactly one minimal projection `P_{a₀}` fixes `1`. If moreover every realisable map of `V` to
itself is torsion, then, with `n` the dimension of `V` and `d` the number of the minimal projections,
the `n` labels fall into `n / d` disjoint sets of `d` elements each such that `P_{a₀}` is the sum of
the averaging projections of these sets, and every minimal projection has every diagonal entry
`1 / d`, every entry at two elements of one set of absolute value `1 / d`, and every entry at
elements of two different sets zero. -/
theorem theorem_13_6_printed_full (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank u word κ charge J pair)
    (copyAdj : (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word u charge κ pair J)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
    (cap : cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 charge 0 pair emptyPacketChart)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    (finite : FiniteLinesAt R word word charge charge) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word charge pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word charge pair A → E * A = E ∧ A * E = E) ∧
      Eᵀ = E ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃ a₀ : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0) ∧
          (∀ b : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = b then 1 else 0) →
            b = a₀) ∧
          ((∀ M : Matrix I I ℂ, M ∈ R.currentCodeMapBank u u κ κ J J →
              SymPlGH.HasTorsionRatios (fun p : I × I => M p.1 p.2)) →
            ∃ Q : Finpartition (Finset.univ : Finset I),
              Q.parts.card = Fintype.card I / D.blockCount ∧
              (∀ T ∈ Q.parts, T.card = D.blockCount) ∧
              D.codeAtom a₀ = ∑ T ∈ Q.parts, averagingProjection T ∧
              (∀ a x, D.codeAtom a x x = 1 / D.blockCount) ∧
              (∀ a, ∀ T ∈ Q.parts, ∀ x ∈ T, ∀ y ∈ T, ‖D.codeAtom a x y‖ = 1 / D.blockCount) ∧
              (∀ a, ∀ T ∈ Q.parts, ∀ T' ∈ Q.parts, T ≠ T' → ∀ x ∈ T, ∀ y ∈ T',
                D.codeAtom a x y = 0)) := by
  have cup := wireCup_mem_bank_word J iso copy ones
  obtain ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, only⟩ :=
    exists_supportedFineUniformCode_labels_of_conjugate_word J iso inhabited wire cup cap conjugate
      finite ⟨1, expectation_ofWire_word J wire⟩
  refine ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, fun b hb => only b hb,
    fun torsion => ?_⟩
  have := inhabited
  have pairIso := orderedProductChart_isometry J J iso iso
  let C := splitCodeAtoms D one size a₀ line
  have hQ := commutantChannel_apply_atoms D one a₀ (fun a => size a a₀)
  have sandwich : ∀ {X : Matrix (I × I) (I × I) ℂ}, X ∈ bank →
      (copyingTensor I)ᴴ * X * copyingTensor I ∈ R.currentCodeMapBank u u κ κ J J := by
    intro X hX
    have h1 := R.currentCodeMapBank_series (B := pair) (one_inst_word _ _ pairIso) copy hX
    have h2 := R.currentCodeMapBank_series (B := pair) (one_inst_word _ _ pairIso) h1 copyAdj
    simpa only [Matrix.mul_assoc] using h2
  have diag : ∀ a (y : I), star (D.codeAtom a y y) = D.codeAtom a y y := by
    intro a y
    have := congrFun (congrFun (D.codeAtom_hermitian a).eq y) y
    simpa [Matrix.conjTranspose_apply] using this
  have bmEq : (fun p : I × I => ((copyingTensor I)ᴴ * D.commutantChannel * copyingTensor I) p.1 p.2) =
      C.bm := by
    funext p
    rw [copyingTensor_sandwich_apply, hQ]
    simp only [CodeAtoms.bm, C, splitCodeAtoms, diag]
    rfl
  have fmEq : (fun p : I × I =>
      ((copyingTensor I)ᴴ * adjacentChoiOperator D.commutantChannel * copyingTensor I) p.2 p.1) =
      C.fm := by
    funext p
    rw [copyingTensor_sandwich_apply]
    simp only [adjacentChoiOperator, Matrix.of_apply]
    rw [hQ]
    simp only [CodeAtoms.fm, C, splitCodeAtoms]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  have flat : C.FlatInput := by
    constructor
    · rw [← bmEq]
      exact finitePointwiseRays_of_hasTorsionRatios (torsion _ (sandwich placed))
    · rw [← fmEq]
      exact finitePointwiseRays_of_hasTorsionRatios (hasTorsionRatios_comp (torsion _
        (sandwich (adjacentChoi_mem_bank_word J iso wire cup cap placed))) Prod.swap)
  obtain ⟨Q, h1, _, h3, h4, h5, h6, h7⟩ := C.wire_labels_sets flat
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h1
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h3
  · simpa [C, splitCodeAtoms] using h4
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h5
  · simpa [C, splitCodeAtoms, CodeAtoms.s] using h6
  · simpa [C, splitCodeAtoms] using h7

theorem hasTorsionRatios_of_smul {α : Type} {c : ℂ} (hc : c ≠ 0) {f : α → ℂ}
    (h : SymPlGH.HasTorsionRatios (fun i => c * f i)) : SymPlGH.HasTorsionRatios f := by
  intro i j hi hj
  have e := h i j (mul_ne_zero hc hi) (mul_ne_zero hc hj)
  rwa [mul_div_mul_left _ _ hc] at e

section Framed

variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {ν : Fin a → D₀.residuePalette.PortCurrent}

local notation "charge₀" => Fin.append ν ν

open Classical in
/-- **Theorem 13.6 (the labels of a wire), for a label wire on any string, at the printed
hypotheses.** Let `𝒲` be given by framed product tables whose entries are roots of unity of a common
period, and let `V` be a label wire of `𝒲` closed under conjugation: the range of a realisable
projection on the string `u`, whose legs have the degree classes `ν`, with the isometric chart `J`
of its basis, whose copying tensor and vector `1` are realisable, and such that the entrywise
conjugate of the matrix of every realisable map of `V ⊗ V` to itself is the matrix of a realisable
map. Suppose that `𝒲` has finitely many lines at the boundary of four legs of `V`, two in and two
out. Read the realisable maps over a number field `L` closed under conjugation that contains the
field of the tables (they are the nonzero multiples of the realisable maps over that field). Then
among the realisable expectations there is a least one `E`, with `E F = E = F E` for every other `F`;
it equals its transpose; its split model has multiplicity one and one block size (the commutant of its
range is commutative, its minimal projections `P_a` have one rank, and the range is the algebra of
the matrices commuting with them); the projection onto the commutant is realisable; and exactly one
minimal projection `P_{a₀}` fixes `1`. If moreover every realisable map of `V` to itself is torsion,
then, with `n` the dimension of `V` and `d` the number of the minimal projections, the `n` labels fall
into `n / d` disjoint sets of `d` elements each such that `P_{a₀}` is the sum of the averaging
projections of these sets, and every minimal projection has every diagonal entry `1 / d`, every entry
at two elements of one set of absolute value `1 / d`, and every entry at elements of two different
sets zero. -/
theorem theorem_13_6_printed_full_at (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank u u ν ν J J)
    (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank u word ν charge₀ J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      D₀.residuePalette.currentCodeMapBank Fin.elim0 u 0 ν emptyPacketChart J)
    (conjugate : ∀ X, X ∈ D₀.residuePalette.currentCodeMapBank word word charge₀ charge₀ pair pair →
      X.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank word word charge₀ charge₀ pair pair)
    (finite : FiniteLinesAt D₀.residuePalette word word charge₀ charge₀) :
    ∃ (L : ExactFieldPresentation) (lift : D₀.presentation.field.K →+* L.K)
      (_keep : ∀ z, L.complexEmbedding (lift z) = D₀.presentation.field.complexEmbedding z),
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      ∃ E, SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word charge₀
          pair E ∧
        (∀ A, SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word charge₀
          pair A → E * A = E ∧ A * E = E) ∧
        Eᵀ = E ∧
        ∃ D : SplitExpectationModel I E,
          (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧
          D.commutantChannel ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word
            charge₀ charge₀ pair pair ∧
          ∃ a₀ : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0) ∧
            (∀ b : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = b then 1 else 0) →
              b = a₀) ∧
            ((∀ M : Matrix I I ℂ, M ∈ D₀.residuePalette.currentCodeMapBank u u ν ν J J →
                SymPlGH.HasTorsionRatios (fun p : I × I => M p.1 p.2)) →
              ∃ Q : Finpartition (Finset.univ : Finset I),
                Q.parts.card = Fintype.card I / D.blockCount ∧
                (∀ T ∈ Q.parts, T.card = D.blockCount) ∧
                D.codeAtom a₀ = ∑ T ∈ Q.parts, averagingProjection T ∧
                (∀ a x, D.codeAtom a x x = 1 / D.blockCount) ∧
                (∀ a, ∀ T ∈ Q.parts, ∀ x ∈ T, ∀ y ∈ T, ‖D.codeAtom a x y‖ = 1 / D.blockCount) ∧
                (∀ a, ∀ T ∈ Q.parts, ∀ T' ∈ Q.parts, T ≠ T' → ∀ x ∈ T, ∀ y ∈ T',
                  D.codeAtom a x y = 0)) := by
  obtain ⟨L, lift, keep, conj, compatible⟩ := exists_conjugateClosedExtension D₀.presentation.field
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData_coefficientExtend entryPeriod positive periodic lift keep conj
    compatible
  have wireL := currentCodeMapBank_lift (R := D₀.residuePalette) lift keep wire
  have copyL := currentCodeMapBank_lift (R := D₀.residuePalette) lift keep copy
  have onesL := currentCodeMapBank_lift (R := D₀.residuePalette) lift keep ones
  have cupL := wireCup_mem_bank_word J iso copyL onesL
  have capL := Mi.adjoint_mem cupL
  have copyAdjL := Mi.adjoint_mem copyL
  obtain ⟨E, actual, common, transpose, D, one, size, placed, a₀, line, only, sets⟩ :=
    theorem_13_6_printed_full J iso inhabited wireL copyL copyAdjL onesL capL
      (conjugate_lift (R := D₀.residuePalette) lift keep conj compatible conjugate)
      (finiteLinesAt_coefficientExtend (R := D₀.residuePalette) lift finite)
  refine ⟨L, lift, keep, ⟨conj, compatible⟩, E, actual, common, transpose, D, one, size, placed, a₀, line,
    only, fun torsion => sets fun M hM => ?_⟩
  obtain ⟨G, s, live, read⟩ := exists_of_mem_currentCodeMapBank_coefficientExtend
    (R := D₀.residuePalette) lift keep hM
  have scaled : L.complexEmbedding s • M ∈ D₀.residuePalette.currentCodeMapBank u u ν ν J J := by
    refine ⟨G, 1, one_ne_zero, ?_⟩
    rw [read, map_one, one_smul, Matrix.mul_smul, Matrix.smul_mul]
  exact hasTorsionRatios_of_smul ((map_ne_zero _).mpr live) (torsion _ scaled)

end Framed

end SymPlGH.TwoSorted
