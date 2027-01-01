module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePinGrades
public import SymPlGH.Evaluation.Odd.Codes.WirePinEnds
public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks into the copied point pair have the common trace `|S| |T| / q`; the end positions (Lemma 15.16)

Section 15 (every `z_c` has the same rank), Lemma 15.16.

* `cellWdPass_trace`: **every block of the passage of the points past `Wᵛ` into the copied point pair `t₀` has the
  trace `|S| |T| / q`**: by the mate relation it is the transpose of the block of the passage past `W` out of `t₀`,
  the product of the blocks of the two outer codes out of their points (`trace_L1_cellBlocks`);
* `cellPinHostGradesOf`: the wire algebra of the cell with its position grades and Gram `|S| |T| / q`, no premise;
* `cellEndPos_mul_cut`: on the middle cut the position grades are the end positions of the wire algebra, the blocks
  of the passage of the points past `Wᵛ W` from `a` into `a + g` (`endPosMat`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- The blocks of the passage of a pair of points of the sorts `false`, `true` past `W` out of the copied point pair
have the trace `|S| |T| / q`. -/
theorem trace_cable_cellPt_aux (M : pair.ShoreMatrices C finite S.charts) (s : Fin 2 → Bool)
    (hs : s = ![false, true]) (a : S.outer.Tup s) :
    (Opened.cableBlocks (fun i => M.L1.pass (s i)) a
        (pairTupEquivAt (S := S) hs (S.charts.left.referenceClass, S.charts.right.referenceClass))).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  subst hs
  simp only [Opened.cableBlocks, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [Matrix.trace_mul_comm]
  exact M.trace_L1_cellBlocks (a 1) (a 0)

variable (Y : RNatCell S C finite)

open scoped Notation.TUPY Notation.PtY

/-- **Every block of the passage of the points past `Wᵛ` into the copied point pair has the trace `|S| |T| / q`**
(Section 15). -/
theorem cellWdPass_trace (a : TUPY) :
    (passageBlock (cellWdPass Y) (PtY) a).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  have hT : passageBlock (cellWdPass Y) (PtY) a = (passageBlock (cellWPass Y) a (PtY))ᵀ := by
    ext i y
    exact cellWdPass_mate Y i (PtY) a y
  rw [hT, Matrix.trace_transpose]
  exact trace_cable_cellPt_aux Y.M (Fine.lastTwo Y.O.sort)
    (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec) a

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (e : TUPY ≃ G)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
