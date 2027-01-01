module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePinTrace
public import SymPlGH.Evaluation.Odd.Structure.ShoreWirePin
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The junction blocks of the head letter have the trace `|S| |T| / q` (Section 15)

Section 15 (every `z_c` has the same rank), Lemma 15.17.

The blocks `Q_t = B_(t₀ t)` of the passage of the pins through `Wᵛ` out of the copied point pair are the products of
the blocks of the two outer codes on the dual wire (`cellWvPinBlock_eq_Lv`), the transposes of those on the wire, so
every one of them has the trace `|S| |T| / q ≠ 0` (`cellWvPinBlock_trace`, `cellPinTrace_ne_zero`). Hence the centre
acts on the junction block of every pin by the character of its point as soon as the image of every point of the
centre on the head letter has that trace (`cellWordCode_pinBlock_diag_of_pointTraces`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- The blocks of the passage of the pins through `Wᵛ` are those of the dual wire. -/
theorem cellWvPinBlock_eq_Lv (t s : oneSlotPt S) :
    cellWvPinBlock Y t s = passageBlock (pairPassage Y.M.Lv) t s := by
  rw [Y.Lv_eq]
  ext i j
  have h := congrFun (congrFun (cellPairPassMat_letter_true Y) ((cellWireLetterEquiv Y true).symm i, t))
    (s, (cellWireLetterEquiv Y true).symm j)
  simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply] at h
  exact h

/-- **Every block of the passage of the pins through `Wᵛ` out of the copied point pair has the trace
`|S| |T| / q`** (for Lemma 15.17): it is the product of the blocks of the two outer codes on the
dual wire, the transposes of
those on the wire (`Lv_mate`), whose product has that trace (`trace_L1_cellBlocks`). -/
theorem cellWvPinBlock_trace (s : oneSlotPt S) :
    (cellWvPinBlock Y (cellPairPt S) s).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  obtain ⟨a, b⟩ := s
  rw [cellWvPinBlock_eq_Lv]
  erw [passageBlock_successiveCablePassage]
  have h1 := Y.M.Lv_mate false S.charts.left.referenceClass a
  have h2 := Y.M.Lv_mate true S.charts.right.referenceClass b
  erw [h1, h2, ← Matrix.transpose_mul, Matrix.trace_transpose]
  exact Y.M.trace_L1_cellBlocks b a

end RNatCell

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
