module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTreeRoot
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixNZ
public import SymPlGH.Evaluation.Odd.Record.ComponentTrace
public import SymPlGH.Evaluation.Odd.Record.KernelLists
public import SymPlGH.Evaluation.Odd.Record.OverlapAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The state after the caps at the root and the pairing of the tree density with the cup density

Lemmas 15.23 and 15.24 (`P_U u = u`).

For the record state `T = f m` of a tree state `m` followed by the prefix `f` of a cap system, both passed by the
component (top labels `1`), with the readers fixing the cut tree state, the cut gram of `T` is the compression of the
density of `f` by the cut tree state (`cut_gram_eq`), so its trace is the trace of the density of the prefix times
the density of the tree (`trace_cut_gram`). When the component reads the gram, that trace is the reading of the gram
times the trace of the component; with the scalar assertion at the root, the state survives at the root exactly when
the trace of the product of the two densities is nonzero (`exists_rootStart_ne_zero_iff_trace`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open RecordDatum Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The trace of a matrix on `R` read on the empty word. -/
theorem trace_kron_unit (M : Matrix R.Reg R.Reg L.K) :
    Matrix.trace (M ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K)) = Matrix.trace M := by
  rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_unique]
  simp [Matrix.kroneckerMap_apply]

end RecordDatum

/-! ### The pairing of two densities in the fibre -/

/-- **A sum of squared moduli is nonzero exactly when one of the terms is.** -/
theorem sum_mul_conj_ne_zero_iff {ι : Type} [Fintype ι] (z : ι → ℂ) :
    ∑ k, z k * starRingEnd ℂ (z k) ≠ 0 ↔ ∃ k, z k ≠ 0 := by
  have e : ∀ k, z k * starRingEnd ℂ (z k) = ((Complex.normSq (z k) : ℝ) : ℂ) := fun k => Complex.mul_conj _
  simp only [e]
  rw [← Complex.ofReal_sum, Ne, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg (z k)]
  simp only [Finset.mem_univ, true_implies, Complex.normSq_eq_zero, not_forall]

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ### The overlaps of the placed products with the tree product as partial overlaps -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The coordinates of a basis tuple as an assignment of the word of sites. -/
def assignmentOf {U : List (Fin V.pieces)} (s : WordIdx V.spin U) :
    Overlap.Assignment (S := V.pieceAlphabet) U :=
  fun i => ⟨(wordIdxNats s).getD i.val 0, getD_wordIdxNats_lt s i.val i.isLt⟩

end VerShared

namespace VerificationData
open VerShared (assignmentOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The letters of the assignment of an index are its list of natural-number coordinates. -/
theorem lettersOf_assignmentOf {U : List (Fin V.pieces)} (s : WordIdx V.spin U) :
    Overlap.lettersOf (V.assignmentOf s) = wordIdxNats s := by
  apply List.ext_getElem (by simp [Overlap.lettersOf, length_wordIdxNats])
  intro i h1 h2
  simp only [Overlap.lettersOf, List.getElem_ofFn, assignmentOf]
  rw [List.getD_eq_getElem _ _ h2]

/-- **A block product at the letters of an assignment is its product value.** -/
theorem blockProductC_lettersOf {U : List (Fin V.pieces)} (blocks : List (Fin V.blockCount × List ℕ))
    (x : Overlap.Assignment (S := V.pieceAlphabet) U) :
    blockProductC V.parity V.blockCoeff U blocks (Overlap.lettersOf x) = productValueC V.blockCoeff blocks x := by
  unfold blockProductC productValueC Overlap.koszulExponent
  have hpar : (fun q => if h : q < U.length then V.parity U[q] ((Overlap.lettersOf x).getD q 0) else 0) =
      Overlap.parityAt x := by
    funext q
    unfold Overlap.parityAt
    by_cases h : q < U.length
    · simp only [h, ↓reduceDIte, Overlap.getD_lettersOf, Overlap.letterAt]
    · simp [h]
  have hpq : ∀ q, (if h : q < U.length then V.parity U[q] ((Overlap.lettersOf x).getD q 0) else 0) =
      Overlap.parityAt x q := fun q => congrFun hpar q
  simp only [hpq]
  congr 2
  refine List.map_congr_left fun β _ => ?_
  congr 1
  refine List.map_congr_left fun q _ => ?_
  exact Overlap.getD_lettersOf x q


end VerShared

namespace VerificationData
open VerShared (assignmentOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
open VerShared (lettersOf_assignmentOf blockProductC_lettersOf)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
