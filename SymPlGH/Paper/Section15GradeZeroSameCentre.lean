module

public import SymPlGH.Paper.Section15GradeZeroWhole
public import SymPlGH.Paper.Section15PairsOfLoopsFineCut
public import SymPlGH.Paper.Section15CentreWireNative
public import SymPlGH.Evaluation.Odd.Record.FineCutScales

/-!
# Lemma 15.63: one projection `Z`, realisable and the centre of an even equality structure

The projection `Z` of Lemma 15.63 is one map. On the doubled wire `𝖢 = F_R F_L` it is `Z = Q Λ`
(`centreProj d true`), the loops of grade zero, a member of the bank of realisable maps of the string. At a fine cut
`c` the grade-zero algebra is the vacuum `Π₀ (F_R ⊗ F_L)` of the cut and its centre projection is
`Z = sepMorW m η s` (`vacZ`). The two are one map: the opening of `vacZ` at the cut is the native centre projection,
and the native centre projection, in the coordinates of `𝖢`, is `Q Λ`.

* `cutVacZ_eq_sepMorW`: for a vacuum `W` of a cut on the range of its vacuum projection with the scale `k² = s_R s_L`,
  the centre projection `vacZ` of the vacuum is the separability projection of `W`;
* `FineCut.vacZ_eq_vacuum`, `FineCut.opens_vacZ`: at a fine cut, `vacZ` is the separability projection of the vacuum
  of the cut, and it opens to the native centre projection `cZ`;
* `Section15Steps.centreProj_eq_cutNatZ`: **the centre projection `Q Λ` of the doubled wire is the native centre
  projection of the vacuum of the cut**, in the coordinates of `𝖢`;
* `Section15Steps.centre_sameZ`: **for one and the same `Z`**: `vacZ` opens at the cut to a map whose matrix on `𝖢`
  is `Q Λ`; that matrix is a realisable orthogonal projection below the part of grade zero that fixes `𝟙`; `vacZ` is
  realised at the corner of the numbered centre-refined reference; and in the unitary super fibre of the vacuum ranges
  of the cut the separability projection reads as `vacZ` and the centre is an even equality structure whose labels
  are the summands;
* `Section15Steps.lemma_15_63_sameZ`: **Lemma 15.63**, every clause, with the clause on `Z` stated for one `Z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Symmetric (sepMorW)

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : SymPlGH.Evaluation.Symmetric.PositiveRead D} {K : CutStrands R}

/-- **The centre projection of the vacuum of a cut is the separability projection of its range vacuum**: for a
vacuum `W` of the cut on the range of its vacuum projection whose product has the scale `k` with `k² = s_R s_L`,
`Z = sepMorW m η s` of the vacuum product `(s_R s_L)^{1/2} (Π₀ ⊗ Π₀) m_H Π₀` and unit `(s_R s_L)^{-1/2} η_H` is
`sepMorW` of the product, unit and self-passage of `W`. -/
theorem cutVacZ_eq_sepMorW (Cr : CutCrossings K) (W : CutVacuumCentre Cr.toCutCrossingsCore)
    (hk : (W.k : ℂ) ^ 2 = (K.KR.s : ℂ) * (K.KL.s : ℂ)) :
    Cr.toVacuum.vacZ = sepMorW D W.V.mul W.V.unit W.V.self := by
  have hm : W.V.mul = (W.k : ℂ) • ((K.vacE ⊗ₘ K.vacE) ≫ K.hostMul ≫ K.vacE) := by rw [W.mul_eq, W.e_eq]
  have hs : W.V.self = Cr.toCutCrossingsCore.vacSelf := by rw [W.self_eq, W.e_eq]; rfl
  have hz : Cr.toVacuum.vacZ = sepMorW D K.vacMul K.vacUnit Cr.toCutCrossingsCore.vacSelf := rfl
  rw [hz, hm, W.unit_eq, hs, CutStrands.vacMul, CutStrands.vacUnit, SymPlGH.Evaluation.Odd.Chains.sepMorW_smul_smul,
    SymPlGH.Evaluation.Odd.Chains.sepMorW_smul_smul]
  congr 1
  have hR : 0 < (K.KR.s : ℝ) := Nat.cast_pos.mpr K.KR.s_pos
  have hL : 0 < (K.KL.s : ℝ) := Nat.cast_pos.mpr K.KL.s_pos
  have hpos : 0 < Real.sqrt ((K.KR.s : ℝ) * K.KL.s) := Real.sqrt_pos.mpr (mul_pos hR hL)
  have hrr : ((Real.sqrt ((K.KR.s : ℝ) * K.KL.s) : ℝ) : ℂ) * ((Real.sqrt ((K.KR.s : ℝ) * K.KL.s) : ℝ) : ℂ) =
      (K.KR.s : ℂ) * (K.KL.s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hR hL).le]
    push_cast
    rfl
  have hr0 : ((Real.sqrt ((K.KR.s : ℝ) * K.KL.s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hk' : (W.k : ℂ) * W.k' = 1 := W.k_mul
  rw [Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_inv]
  have e1 : W.k' * (W.k : ℂ) * W.k * W.k = (W.k : ℂ) ^ 2 := by linear_combination ((W.k : ℂ) ^ 2) * hk'
  rw [e1, hk, ← hrr]
  field_simp

end Generic

namespace FineCut

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}

/-- **At a fine cut the centre projection `vacZ` of the vacuum is the separability projection of the vacuum of the cut
on the range of its vacuum projection.** -/
theorem vacZ_eq_vacuum (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    c.crossings.toVacuum.vacZ =
      sepMorW (d.fineDagger c.R c.hV c.hp c.pass) c.vacuum.V.mul c.vacuum.V.unit c.vacuum.V.self :=
  cutVacZ_eq_sepMorW c.crossings c.vacuum c.vacuum_k_sq

/-- **The centre projection `vacZ` of the vacuum of a fine cut opens to the native centre projection `cZ`.** -/
theorem opens_vacZ (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) : c.Op c.crossings.toVacuum.vacZ (cZ c) := by
  have h := opens_Z c
  rw [← vacZ_eq_vacuum c] at h
  exact h

end FineCut

end SymPlGH.Paper.Section15

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

/-- **The centre projection `Z = Q Λ` of the doubled wire is the native centre projection of the vacuum of a fine
cut**, in the coordinates of `𝖢 = F_R F_L`. -/
theorem centreProj_eq_cutNatZ (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    centreProj d true = (Section15.FineCut.natZ c).submatrix (hostEquiv d) (hostEquiv d) := by
  rw [centreProj, ← loopProj_comm, loopProj_eq_cLoop c, gradeZeroProj_eq_cVacE c, Matrix.submatrix_mul_equiv,
    Section15.FineCut.natZ_eq_loop c]
  rfl

/-- **The centre projection `Z = Q Λ` of the doubled wire is the matrix of the opening of the centre projection
`vacZ` of the vacuum of a fine cut**, in the coordinates of `𝖢`. -/
theorem centreProj_eq_vacZ (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    c.Op c.crossings.toVacuum.vacZ (Section15.FineCut.cZ c) ∧
      (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) = centreProj d true :=
  ⟨Section15.FineCut.opens_vacZ c, (centreProj_eq_cutNatZ c).symm⟩

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Symmetric
  SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
  SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion

attribute [local instance] StrandComponent.positionGroup

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

/-- **Lemma 15.63, the clause on `Z`, for one and the same `Z`**: at a fine cut `c`, the centre projection
`Z = vacZ` of the vacuum `Π₀ (F_R ⊗ F_L)` of the cut opens at the cut to a map whose matrix, in the coordinates of
the doubled wire `𝖢`, is `Q Λ`; this matrix is a realisable orthogonal projection below the part of grade zero of `𝖢`
that fixes `𝟙` (a member of the bank of the string); `Z` is realised at the corner of the numbered centre-refined
reference; and in the unitary super fibre `ω` of the vacuum ranges of the cut the separability projection of the
vacuum reads as `Z`, and the centre is an even equality structure whose labels are the summands. -/
theorem centre_sameZ (c : SymPlGH.Evaluation.Odd.Fine.FineCut d) :
    c.Op c.crossings.toVacuum.vacZ (Section15.FineCut.cZ c) ∧
      (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) = centreProj d true ∧
      ((PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d))ᴴ =
        (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) ∧
      (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) *
          (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) =
        (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) ∧
      gradeZeroProj d (loopWord true) *
          (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) =
        (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) ∧
      (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) ∈
        X.palette.currentCodeMapBank (stringWord d (loopWord true)) (stringWord d (loopWord true)) 0 0
          (stringChart d (loopWord true)) (stringChart d (loopWord true)) ∧
      (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) *ᵥ (fun _ => 1) =
        (fun _ => 1) ∧
      c.Realizable (Section15.FineCut.centreCornerAt c).bridge ∧
      (Section15.FineCut.centreCornerAt c).bridge.Nat c.crossings.toVacuum.vacZ ∧
      ∃ ω : UnitarySuperFibre (CentralRanges c.crossings.toVacuum.detectorRanges.tcRangeCentralLetters)
          c.crossings.toVacuum.vacDagger,
        c.crossings.toVacuum.vacuumReading BalObj.traceRowState BalObj.hom_finiteDimensional
            (sepMor c.crossings.toVacuum.vacDagger
              (c.crossings.toVacuum.vacuumPassage BalObj.traceRowState BalObj.hom_finiteDimensional).mul
              (c.crossings.toVacuum.vacuumPassage BalObj.traceRowState BalObj.hom_finiteDimensional).unit) =
          c.crossings.toVacuum.vacZ ∧
        Section15.CentreEqualityStructure ω
          (c.crossings.toVacuum.vacuumPassage BalObj.traceRowState
            BalObj.hom_finiteDimensional).toFrobeniusAlgebra := by
  have he := (centreProj_eq_cutNatZ c).symm
  have hZ : (PassedCarrier.mat (Section15.FineCut.cZ c)).submatrix (hostEquiv d) (hostEquiv d) =
      centreProj d true := he
  obtain ⟨h1, h2, h3, h4, h5⟩ := centreProj_spec d true
  rw [hZ]
  exact ⟨Section15.FineCut.opens_vacZ c, rfl, h1, h2, h3, h4, h5, (Section15.FineCut.vacZ_realizable_atCorner c).1,
    (Section15.FineCut.vacZ_realizable_atCorner c).2,
    Section15.FineCut.centre_equalityStructure c⟩

universe u v

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.63** (Step 3: the summands of the grade-zero algebra), every clause as printed, the clause on `Z` for
one and the same `Z`: the Gram `m m^* = 1/(s_R s_L)` on `𝔅` (`gradeZero_gram`); the summands, graded-simple, all of
the residual dimension (`gradeZero_summands`); at a fine cut, the centre projection `Z` of the vacuum of the cut, whose
matrix on the doubled wire is `Q Λ`, realisable, below the part of grade zero and fixing `𝟙`, realised at the corner
of the numbered centre-refined reference, and the centre an even equality structure whose labels are the summands in
the super fibre of the cut (`centre_sameZ`), `Z` being realised by every realization of the structure maps of the cut
(`FineCut.vacZ_realizable`); the centre closed under the product with a normalised special dagger Frobenius product
unchanged by the self-passage (`centre_mul_closed`, `centreMul₀_gram`, `centre_laws`, `centreMul₀_self`, and at a fine
cut `FineCut.z_laws`, `FineCut.zMul_zSelf`, `FineCut.z_std`); the centre in signed coordinates an even equality
structure whose labels are the summands (`centre_equalityStructure_of_reading`); and the adjoining of a numbering for
equality structures in signed coordinates (`GradeZeroSigned.lemma_15_63_numbering`). -/
theorem lemma_15_63_sameZ_core :
    type_of% @gradeZero_gram ∧ type_of% @gradeZero_summands ∧
    type_of% @centre_sameZ ∧ type_of% @Section15.FineCut.vacZ_realizable ∧
    type_of% @centreProj_spec ∧ type_of% @centre_mul_closed ∧ type_of% @centreMul₀_gram ∧
    type_of% @centre_laws ∧ type_of% @centreMul₀_self ∧
    type_of% @Section15.FineCut.z_laws ∧ type_of% @Section15.FineCut.zMul_zSelf ∧ type_of% @Section15.FineCut.z_std ∧
    type_of% @Section15.centre_equalityStructure_of_reading.{u, v} ∧
    type_of% @GradeZeroSigned.lemma_15_63_numbering :=
  ⟨@gradeZero_gram, @gradeZero_summands, @centre_sameZ, @Section15.FineCut.vacZ_realizable, @centreProj_spec,
    @centre_mul_closed, @centreMul₀_gram, @centre_laws, @centreMul₀_self, @Section15.FineCut.z_laws,
    @Section15.FineCut.zMul_zSelf, @Section15.FineCut.z_std, @Section15.centre_equalityStructure_of_reading.{u, v},
    @GradeZeroSigned.lemma_15_63_numbering⟩

end SymPlGH.Paper.Section15Steps
