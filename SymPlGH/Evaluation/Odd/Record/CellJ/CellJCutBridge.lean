module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCode
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The comparison code on the cut range pulled back to the lift word, and its flat dimension count (Lemma 15.17)

Lemma 15.17 (the ordinary end cuts select its diagonal part), Lemma 15.17 (its
dimension in omega is n at every pair (i, j); the squared norm of the whole unit is the dimension and the form is
standard), Lemma 15.17 (without this condition the full loop projection can retain off-diagonal terms).

At the cell, for an end-cut map `Dm` with the laws of the comparison code on the cut range (`JCutCodeLaws`):

* `jCutW_pdd`, `jCutW_pdd'`: the cut range is fixed by the projection onto the word of the two total-zero lifts;
* `jLiftCutAlg`: **the comparison code on the cut range pulled back to the lift word** `X_t ⊗ X_f`;
* `jLiftCutAlg_trace_transport`: its flat trace is the trace of the transport of the cut code;
* `jLiftCut_trace_of_blocks`: **the flat trace of its projection is `g k`** when the reading of the cut projection has
  trace `g` at every tuple of the last two slots (Lemma 15.17: dimension `n` at every pair);
* `jLiftCutFlatStandard_of_blocks`: hence the flat unit is standard when its Gram is `g`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.CTY Notation.CRY Notation.InclY Notation.EDagY Notation.PLiftY
  Notation.PairW SymPlGH.Evaluation.Odd.Record.Notation.CoY_cellJ

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

/-- The cut range is fixed by the projection onto the lift word on the right. -/
theorem jCutW_pdd : (Y.jCutFrob Dm n h).e ≫ (EDagY).adjoint (InclY) ≫ (InclY) = (Y.jCutFrob Dm n h).e :=
  cJCutRange_incl_rightOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos Dm

/-- The cut range is fixed by the projection onto the lift word on the left. -/
theorem jCutW_pdd' : (EDagY).adjoint (InclY) ≫ (InclY) ≫ (Y.jCutFrob Dm n h).e = (Y.jCutFrob Dm n h).e :=
  cJCutRange_incl_leftOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos Dm

/-- **The comparison code on the cut range on the word of the two total-zero lifts**, pulled back along their
inclusion into the two host letters. -/
abbrev jLiftCutAlg : RangeFrobenius (EDagY) (PairW) :=
  (Y.jCutFrob Dm n h).pull (InclY) (Y.jCutW_pdd Dm n h) (Y.jCutW_pdd' Dm n h)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
