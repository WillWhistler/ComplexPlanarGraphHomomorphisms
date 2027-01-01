module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJ
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJVacReadsCell
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCableJoin
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The laws of the comparison code at a cell (Section 15)

Lemma 15.17 (the range `J` with the product, its Gram `v^* v = n I` with `n = |H|`,
the Frobenius identity), Lemma 15.23 (the scale `n^(-1/2) d_B k²` in the field).

At a cell, at a fine cut `c` of the conjugate-mirror datum, the passages of the vacuum lifts are read as the compressed
exchanges (`cellJVacReads`) and the passage of `X_t ⊗ X_f` through the host is read with the compressed host cable
(`cellJCable_holds`). So the comparison code has its laws at `c` and `n` once the product has Gram `n J′` with
`n > 0` and satisfies the Frobenius identity (`jCodeLaws_cell`). With at most `q²` grades at some fine cut and the
square roots `√m`, `m ≤ q²`, in the field, the laws of the comparison code hold at the cell (`jCompInputs_of_gram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.JVacY Notation.JCabY Notation.JMulY Notation.JRgY Notation.HY

set_option maxHeartbeats 440000 in
set_option maxRecDepth 8000 in
/-- **The laws of the comparison code at a fine cut** (Lemma 15.17) for a number `n > 0` with Gram `v^* v = n J′`:
the readings of the vacuum lifts and of the host cable, and the Frobenius identity of the product. -/
theorem jCodeLaws_cell (c : Fine.FineCut Y.d.conjMirror) (n : ℕ) (hn : 0 < n)
    (hG : (EDagY).adjoint (JMulY) ≫ (JMulY) = (n : ℂ) • (JRgY))
    (hF : ((HY) ◁ (EDagY).adjoint (JMulY)) ≫ (α_ (HY) (HY) (HY)).inv ≫ ((JMulY) ▷ (HY)) =
      (JMulY) ≫ (EDagY).adjoint (JMulY)) : Y.JCodeLaws c n := by
  have hv : JVacY := Y.cellJVacReads
  have hc : JCabY c :=
    cellJCable_holds Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
      c
  exact ⟨hv, hc, hn, hG, hF⟩

/-- **The laws of the comparison code hold at the cell** (Section 15) when the field has the square
roots `√m`, `m ≤ q²`, and at some fine cut the product satisfies the Frobenius identity and has Gram `n J′` with
`0 < n ≤ q²`. -/
theorem jCompInputs_of_gram
    (roots₂ : ∀ m ≤ q ^ 2, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale m)
    (c : Fine.FineCut Y.d.conjMirror)
    (hF : ((HY) ◁ (EDagY).adjoint (JMulY)) ≫ (α_ (HY) (HY) (HY)).inv ≫ ((JMulY) ▷ (HY)) =
      (JMulY) ≫ (EDagY).adjoint (JMulY))
    (hG : ∃ n : ℕ, 0 < n ∧ n ≤ q ^ 2 ∧ (EDagY).adjoint (JMulY) ≫ (JMulY) = (n : ℂ) • (JRgY)) :
    Y.JCompInputs :=
  hG.elim fun n hn => JCompInputs.of_laws Y roots₂ c n (Y.jCodeLaws_cell c n hn.1 hn.2.2 hF) hn.2.1

end RNatCell

end SymPlGH.Evaluation.Odd.Record
