module

public import SymPlGH.Paper.Section15GradeZeroRealisableReaders
public import SymPlGH.Paper.Section15GradeZeroFilteredWord

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.30: the part of grade zero of a string is realisable

For every string `L` of fine classes of both sides and their duals, `P_X = gradeZeroProj d L` is realisable
on the string. For each side `b`, the projection `sideZeroProj d b L` is the running contraction of the
labels of the side read on the string (`sideZeroProj_eq_labelExp_filtered`, `labelExp_eq_runBlk`), closed at
the label `0`: a composite of the readers of the code atoms, the passages of the label wires through the
letters, the table `ϑ` and its bend, and the coefficients of the label read on a dual letter. The two sides
compose. The composite is realisable up to a nonzero scalar (`gradeZeroProj_scaled`); since `P_X` is
idempotent, it is realisable (`gradeZeroProj_actual_of_idem`).

* `filteredWord_map`: every family of the filtered word is realisable.
* `sideZeroProj_map`: the projection of a side is realisable up to a nonzero scalar.
* `gradeZeroProj_scaled`, `gradeZeroProj_actual_of_idem`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

theorem filteredWord_map (L : List FineLetter) (b : Bool) : ∀ (D : List FineLetter) (i : ℕ), L.drop i = D →
    ∀ e ∈ filteredWord d L b D i,
      BankMap ((BankWire.code d b).tens (BankWire.string d L)) (BankWire.string d L) (labelReadMat e.2)
  | [], _, _, e, he => by simp [filteredWord] at he
  | (c, du) :: D, i, hD, e, he => by
    have h1 : L[i]? = some (c, du) := by
      have := congrArg (fun l : List FineLetter => l[0]?) hD
      simpa [List.getElem?_drop] using this
    have h2 : L.drop (i + 1) = D := by
      rw [← List.tail_drop, hD]
      rfl
    by_cases hc : c = b
    · subst hc
      simp only [filteredWord, ite_true, List.mem_cons] at he
      rcases he with rfl | he
      · exact placeRead_map d c L i ⟨du, h1⟩
      · exact filteredWord_map L c D (i + 1) h2 e he
    · simp only [filteredWord, hc, ite_false] at he
      exact filteredWord_map L b D (i + 1) h2 e he

theorem runBlk_zero_map (b : Bool) (W : BankWire X) (w : List (Bool × (Fin (fineCount d b) → Matrix W.T W.T ℂ)))
    (hw : ∀ e ∈ w, BankMap ((BankWire.code d b).tens W) W (labelReadMat e.2)) :
    BankMap W W (runBlk d b W w (fineZero d b)) := by
  have h := ((BankMap.id W).unitOutL (d := d)).comp (((labelRow_map d b).adj.tens (BankMap.id W)).comp
    (runMat_map d b W w hw))
  refine h.congr ?_
  ext y v
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.punitProd_apply, Matrix.conjTranspose_apply, labelRow, Matrix.of_apply,
    runBlk, _root_.id]
  simp only [star_ite', star_one, star_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.univ_unit, Finset.sum_singleton]

/-- **The projection of a side of a string is realisable** up to a nonzero scalar. -/
theorem sideZeroProj_map (b : Bool) (L : List FineLetter) :
    BankMap (BankWire.string d L) (BankWire.string d L) (sideZeroProj d b L) := by
  have h := runBlk_zero_map d b (BankWire.string d L) (filteredWord d L b L 0)
    (filteredWord_map d L b L 0 (List.drop_zero))
  refine h.congr ?_
  rw [sideZeroProj_eq_labelExp_filtered, labelExp_eq_runBlk d b (BankWire.string d L)]
  simp only [Matrix.mul_one, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`P_X` is realisable up to a nonzero scalar** on every string of fine classes of both sides and their
duals. -/
theorem gradeZeroProj_scaled (L : List FineLetter) :
    gradeZeroProj d L ∈ X.palette.ScaledMem (stringWord d L) (stringWord d L) 0 0 (stringChart d L)
      (stringChart d L) :=
  (sideZeroProj_map d true L).comp (sideZeroProj_map d false L)

/-- **Lemma 15.30, realisability**: `P_X`, being idempotent, is realisable. -/
theorem gradeZeroProj_actual_of_idem (L : List FineLetter)
    (idem : gradeZeroProj d L * gradeZeroProj d L = gradeZeroProj d L) :
    gradeZeroProj d L ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L)
      (stringChart d L) := by
  by_cases hz : gradeZeroProj d L = 0
  · obtain ⟨c, _, h⟩ := gradeZeroProj_scaled d L
    rw [hz, smul_zero] at h
    rw [hz]
    exact h
  · exact X.palette.currentCodeMapBank_of_scaled_idem (stringChart_isometry d L) (gradeZeroProj_scaled d L)
      idem hz

end SymPlGH.Paper.Section15Steps
