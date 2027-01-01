module

public import SymPlGH.Evaluation.Odd.Fine.SlotConjInterchange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjAnchor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot conjugate of a transported map beside a word commutes with the transported identity of a word
carried past a word (Lemma 13.25)

See Lemma 13.25.

* `tr_interchange_conj`: **for a map `f : U ⟶ V` of cell words, the slot conjugate of its transport beside a word
  after the transported identity of a word carried past `U` is the transported identity of a word carried past `V`
  after the slot conjugate** (`Fine.slotConj_rtensor_ltensor` at the cell).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY

set_option maxHeartbeats 1600000 in
/-- **The slot conjugate of a transported map beside a word commutes with the transported identity of a word
carried past the words.** -/
theorem tr_interchange_conj (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (Lw : Detectors.Alpha.AWords (LObjY)) {U V : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ V) :
    kronConj (Y.O.res.α g) (rtensorMat ((CTY) f) (Fine.wordTy (YB) ((CBaseY) (Lw)))) *
        ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) U)) Y.O.sort Y.O.res.ι)
          ((CTY) (𝟙 (Lw))) =
      ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) V)) Y.O.sort Y.O.res.ι)
          ((CTY) (𝟙 (Lw))) *
        kronConj (Y.O.res.α g) (rtensorMat ((CTY) f) (Fine.wordTy (YB) ((CBaseY) (Lw)))) := by
  have hG := (openedTr_self Y f).1
  have hH := (openedTr_self Y (𝟙 Lw)).1
  exact Fine.slotConj_rtensor_ltensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) g
    ((CTY) f) hG ((CTY) (𝟙 (Lw))) hH

end RNatCell

end SymPlGH.Evaluation.Odd.Record
