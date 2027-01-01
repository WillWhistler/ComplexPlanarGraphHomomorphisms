module

public import SymPlGH.Paper.Section15StepsPieces
public import SymPlGH.Paper.Section15GradeZeroSignedCarriers
public import SymPlGH.Paper.Section15CentreProduct
public import SymPlGH.Paper.Section15CentreStandardForm
public import SymPlGH.Paper.Section15GradeZeroCentreLabels
public import SymPlGH.Paper.Section15GradeZeroCentreAtCut

/-!
# Lemma 15.63 (Step 3: the summands of the grade-zero algebra), as printed

* `lemma_15_63`: **Lemma 15.63**, every clause: the grade-zero algebra `𝔅 = P₀ F_R ⊗ P₀ F_L` with the product `m` is
  an object of grade zero with `m m^* = 1/(s_R s_L)` (`gradeZero_gram`); in signed coordinates it is a sum of
  graded-simple summands of one dimension, the residual dimension `d` (`gradeZero_summands`); the projection `Z` onto
  the span of their units is realisable, below the part of grade zero and fixing `𝟙` (`centreProj_spec`), its range,
  the centre, is closed under the product, and the product of the centre, normalised, is a special dagger Frobenius
  algebra unchanged by the self-passage (`centre_mul_closed`, `centreMul₀_gram`, `centre_laws`, `centreMul₀_self`;
  at a fine cut `FineCut.z_laws`, `FineCut.zMul_zSelf`, in the standard form `FineCut.z_std`); in signed coordinates
  the centre is an even equality structure whose labels are the summands (`centre_equalityStructure_of_reading`);
  at a fine cut, for one and the same `Z` (the centre projection of the vacuum `Π₀ (F_R ⊗ F_L)` of the cut), `Z` is
  realisable (`FineCut.vacZ_realizable`, `FineCut.vacZ_realizable_atCorner`) and, in the unitary super fibre of the
  vacuum ranges of the cut, the separability projection reads as `Z` and the centre is an even equality structure
  whose labels are the summands (`FineCut.centre_equalityStructure`);
  and for equality structures in signed coordinates the adjoining of a numbering holds for every wire that they pass
  by unitaries that are passages for their products and units and satisfy the Yang–Baxter relation
  (`GradeZeroSigned.lemma_15_63_numbering`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

universe u v

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.63** (Step 3: the summands of the grade-zero algebra), every clause as printed: the Gram
`m m^* = 1/(s_R s_L)` on `𝔅` (`gradeZero_gram`); the summands, graded-simple, all of the residual dimension
(`gradeZero_summands`); the projection `Z` realisable (`centreProj_spec`), the centre closed under the product with
a normalised special dagger Frobenius product unchanged by the self-passage (`centre_mul_closed`, `centreMul₀_gram`,
`centre_laws`, `centreMul₀_self`, and at a fine cut `FineCut.z_laws`, `FineCut.zMul_zSelf`, `FineCut.z_std`); the
centre in signed coordinates an even equality structure whose labels are the summands
(`centre_equalityStructure_of_reading`), and at a fine cut, for the same `Z`, realisable and read in the super fibre of
the cut (`FineCut.vacZ_realizable`, `FineCut.vacZ_realizable_atCorner`, `FineCut.centre_equalityStructure`); and the
adjoining of a numbering for equality structures in signed
coordinates (`GradeZeroSigned.lemma_15_63_numbering`). -/
theorem lemma_15_63 :
    type_of% @gradeZero_gram ∧ type_of% @gradeZero_summands ∧
    type_of% @centreProj_spec ∧ type_of% @centre_mul_closed ∧ type_of% @centreMul₀_gram ∧
    type_of% @centre_laws ∧ type_of% @centreMul₀_self ∧
    type_of% @Section15.FineCut.z_laws ∧ type_of% @Section15.FineCut.zMul_zSelf ∧ type_of% @Section15.FineCut.z_std ∧
    type_of% @Section15.centre_equalityStructure_of_reading.{u, v} ∧
    type_of% @Section15.FineCut.vacZ_realizable ∧ type_of% @Section15.FineCut.vacZ_realizable_atCorner ∧
    type_of% @Section15.FineCut.centre_equalityStructure ∧
    type_of% @GradeZeroSigned.lemma_15_63_numbering :=
  ⟨@gradeZero_gram, @gradeZero_summands, @centreProj_spec, @centre_mul_closed, @centreMul₀_gram, @centre_laws,
    @centreMul₀_self, @Section15.FineCut.z_laws, @Section15.FineCut.zMul_zSelf, @Section15.FineCut.z_std,
    @Section15.centre_equalityStructure_of_reading.{u, v}, @Section15.FineCut.vacZ_realizable,
    @Section15.FineCut.vacZ_realizable_atCorner, @Section15.FineCut.centre_equalityStructure,
    @GradeZeroSigned.lemma_15_63_numbering⟩

end SymPlGH.Paper.Section15Steps
