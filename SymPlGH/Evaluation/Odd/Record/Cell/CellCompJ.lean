module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterData
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompUnitCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortMulRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The comparison codes of the cell with their data (Lemma 15.17)

Lemma 15.17 (the comparison code `J` on the pair of host letters, an even code read on
its points, lifting to the transported pair), Lemma 15.17 (the codes of the cell are the anchored
ranges on the total-zero lifts), Lemma 15.16 (B2 at the passages of a code with a cut unit).

At the cell of a support pair, for the comparison code `J` at a fine cut `c₀` of the conjugate-mirror datum with its
laws (`JCodeLaws`) and the scale of its product in the field:

* `jComp`: **the comparison codes of the cell**, the comparison code at each of the two fused letters;
* `jIncl_iso`, `jIncl_actual`, `jIncl_e_left`, `jIncl_e_right`, `jIncl_natural`: the inclusion `j` of the word of
  the two total-zero lifts into the word of `J` is an actual isometry with `e jᴴ j = e = jᴴ j e`, intertwining the
  passages of the lift word with the passages of `J`: the data from which the bridge of `J` to the word of the lifts
  and its lift data are built;
* `jComp_conjLift`: the lifts carry the slot-conjugate classes of the passages of the comparison codes.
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

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.InclY Notation.InclIso

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)

/-- **The comparison codes of the cell** (Lemma 15.17): the comparison code at each of the two fused letters. -/
def jComp : Fin 2 → CellSortCode Y := fun _ => Y.jSortCodeOld c₀ n h hs

/-! ### The inclusion of the word of the two total-zero lifts into the word of the comparison code -/

/-- The inclusion of the word of the two total-zero lifts into the word of the comparison code. -/
abbrev jIncl : Y.liftPairWord (.inr true) (.inr false) ⟶
    Detectors.Alpha.aread (AlphY).obj (Y.jSortCodeOld c₀ n h hs).U :=
  Y.jLiftInclW c₀ n h hs (Y.jLetterDataOld c₀ n h hs)

/-- **The inclusion is an isometry**: `j jᴴ = 1`. -/
theorem jIncl_iso : Y.jIncl c₀ n h hs ≫ (EDagY).adjoint (Y.jIncl c₀ n h hs) = 𝟙 _ := InclIso

/-! ### B2 at the comparison codes -/

variable (hper : 2 < period)

/-! ### The comparison code at a cell from its laws -/

/-- **The laws of the comparison code at the cell** (Section 15): a fine cut of the conjugate-mirror
datum and a number of grades with the laws of the comparison code, the scale of its product the value of a nonzero
element of the field. -/
def JCompInputs : Prop :=
  ∃ (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (_ : Y.JCodeLaws c₀ n),
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n

/-- **The laws of the comparison code at the cell when the field has the square roots `√m`, `m ≤ q²`, and the number
of grades is at most `q²`** (`jScale_field`). -/
theorem JCompInputs.of_laws
    (roots₂ : ∀ m ≤ q ^ 2, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale m)
    (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n) (hnq : n ≤ q ^ 2) : Y.JCompInputs :=
  ⟨c₀, n, h, Y.jScale_field roots₂ h.n_pos hnq⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
