module

public import SymPlGH.Paper.Section13StepsSingleParts

/-!
# The trace form of Lemma 13.23 for complex record data

Complex record data (`ComplexRecordData`) with its laws carry an algebra of numberings
(`recAlg`, with `O = 1`), and matrix units of its reference (`ReferenceUnits`) are its simple summands
(`recUnits`). Then:

* `twoSidedLine_iff_traceForm`: a letter is two-sided of rank one (`TwoSidedLine`, the conclusion
  of `twoSidedLine_of_actionForms`) exactly when every reader satisfies the trace form of the bounds
  of Lemma 13.23, `tr(λ(e_b(0,0)) Θ_i) ≤ s_b` and `tr(ρ(e_c(0,0)) Θ_i) ≤ s_c`;
* `record_single_of_twoSided`: for such a letter, every reader that is a projection commuting with
  both actions has a single range, in the multiplicity form of Lemma 13.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsRecordSingle

open Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.ComplexRecordData
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsSingleParts
open scoped Matrix Kronecker

variable {C : ComplexRecordData}

/-- **The reference of complex record data as an algebra of numberings**, with `O = 1`. -/
def recAlg (laws : C.Laws) : NumAlg (Fin C.rdim) where
  m := C.mul
  u := C.unit
  O := 1
  O_idem := Matrix.one_mul 1
  O_adj := Matrix.conjTranspose_one
  assoc := laws.mul_assoc
  unit_left := fun k b => by
    simp only [Matrix.one_apply]
    rw [← laws.unit_mul k b]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unit_right := fun k b => by
    simp only [Matrix.one_apply]
    rw [← laws.mul_unit k b]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  out := Matrix.one_mul _
  left := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
  right := by rw [Matrix.one_kronecker_one, Matrix.mul_one]

/-- **Matrix units of the reference are the simple summands of its algebra of numberings.** -/
def recUnits (laws : C.Laws) (U : C.ReferenceUnits) : Wedderburn (recAlg laws) where
  B := Fin U.blocks
  size := U.size
  size_pos := U.size_pos
  e := U.unit
  inN := fun _ _ _ => by simp [NumAlg.InNum, recAlg]
  ne := fun b i j h => by
    have e := U.unit_inner b i j b i j
    rw [h] at e
    simp [cinner] at e
    exact (U.size_pos b).ne' (by exact_mod_cast e.symm)
  mul_same := fun b i j l => by
    have e := U.unit_mul b i j b j l
    have e' : C.prod (U.unit b i j) (U.unit b j l) = U.unit b i l := by simpa using e
    exact e'
  mul_idx := fun b i j k l hjk => by
    have e := U.unit_mul b i j b k l
    have e' : C.prod (U.unit b i j) (U.unit b k l) = 0 := by simpa [hjk] using e
    exact e'
  mul_blk := fun b b' i j k l hb => by
    have e := U.unit_mul b i j b' k l
    have e' : C.prod (U.unit b i j) (U.unit b' k l) = 0 := by simpa [hb] using e
    exact e'
  sum := U.unit_sum
  span := fun x _ => ⟨fun b i j => (U.size b : ℂ)⁻¹ * cinner (U.unit b i j) x, U.expand x⟩

/-- **The trace form of Lemma 13.23 is the two-sided condition of record data**: a letter is
two-sided of rank one exactly when each of its readers `Θ_i` has `tr(λ(e_b(0,0)) Θ_i) ≤ s_b` and
`tr(ρ(e_c(0,0)) Θ_i) ≤ s_c` for all blocks, `λ` and `ρ` being the actions of the algebra of numberings
`recAlg` on `R ⊗ Y_a`, the right one through the passage of the letter. -/
theorem twoSidedLine_iff_traceForm (laws : C.Laws) (U : C.ReferenceUnits) (a : Fin C.letters) :
    TwoSidedLine U a ↔ ∀ i,
      (∀ b, (((recAlg laws).lact ((recUnits laws U).e b ((recUnits laws U).i0 b) ((recUnits laws U).i0 b)) *
          C.reader a i).trace).re ≤ ((recUnits laws U).size b : ℝ)) ∧
      (∀ c, (((recAlg laws).ract (C.passage a)
          ((recUnits laws U).e c ((recUnits laws U).i0 c) ((recUnits laws U).i0 c)) *
          C.reader a i).trace).re ≤ ((recUnits laws U).size c : ℝ)) :=
  Iff.rfl

/-- **Lemma 13.23 for record data, in the multiplicity form**: for a two-sided letter of rank one,
every reader that is a projection commuting with both actions has a single range: the multiplicity
of every pair of blocks is `0` or `1`, each block lies in at most one pair of multiplicity `1` on the
left and at most one on the right, and the two blocks of such a pair have the same size. -/
theorem record_single_of_twoSided (laws : C.Laws) (U : C.ReferenceUnits) (a : Fin C.letters)
    (h : TwoSidedLine U a) (i : Fin (C.slots (C.letterSort a)))
    (idem : C.reader a i * C.reader a i = C.reader a i)
    (comm : (recAlg laws).Commutes (C.passage a) (C.passage a) (C.reader a i)) :
    IsSingle (recAlg laws) (recUnits laws U) (C.passage a)
      (LinearMap.range (C.reader a i).mulVecLin) := by
  have iso : (C.passage a)ᴴ * C.passage a = (recAlg laws).O ⊗ₖ (1 : Matrix _ _ ℂ) := by
    rw [laws.passage_unitary_left a]
    exact Matrix.one_kronecker_one.symm
  have coiso : C.passage a * (C.passage a)ᴴ = (1 : Matrix _ _ ℂ) ⊗ₖ (recAlg laws).O := by
    rw [laws.passage_unitary_right a]
    exact Matrix.one_kronecker_one.symm
  have hρ : ∀ w, (recAlg laws).InNum w →
      (recAlg laws).ract (C.passage a) w = rhoPass (recAlg laws) (C.passage a) w := fun w _ =>
    rightActM_eq_conj C.mul (C.passage a) (C.passage a)ᴴ (laws.passage_unitary_left a)
      (laws.to_reference_laws.hcm a) w
  exact single_of_traceForm (recUnits laws U) iso coiso hρ comm idem (h i).1 (h i).2

end SymPlGH.Paper.StepsRecordSingle
