module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayerFacts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessStepsProgram
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The witness steps at the layer caps as a program

See Section 17. From the layers of templates, `witnessStepsLayerProg` prints the steps
`witnessStepsLayer`: the layout fold gives the product start and its caps; for the `j`-th layer with `k`
input strands the number of earlier caps is the sum of the first `j` numbers of input strands, the slot of
its block is read off its first cap, and the step is the comparison template on the block of `2k` slots
(`compareTWProg`) and the test template of the state after the layer cap, or the empty step when `k = 0`.
The rotations of a comparison stay inside the state since the block lies inside it (`blockFits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open Strand

section Programs

variable {m R : ℕ} [NeZero R] [NeZero m] (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m)
  (adjTab conjTab : Fin R → Fin R)

abbrev TLb (m R : ℕ) := listBitEncoding (refEntryBits m R)

abbrev WI (m R : ℕ) := prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (TLb m R))

/-- `compareTW`, for a block of legs `i, …, i + w - 1` with `i + w ≤ 2 |S| + 2`. -/
def compareTWProg : Program (ℕ × ℕ × List (RefEntry m R)) (List (RefEntry m R)) (WI m R) (TLb m R) := by
  let i := projectFirst natBitEncoding (prodBitEncoding natBitEncoding (TLb m R))
  let w := (projectFirst natBitEncoding (TLb m R)).comp (projectSecond natBitEncoding (prodBitEncoding natBitEncoding (TLb m R)))
  let S := (projectSecond natBitEncoding (TLb m R)).comp (projectSecond natBitEncoding (prodBitEncoding natBitEncoding (TLb m R)))
  let Sz := (whichTProg (m := m) (R := R) false).comp S
  let Sw := (whichTProg (m := m) (R := R) true).comp S
  let iw := add.comp (i.fanout w)
  let r1 := (rotateTProg idLetter).comp (i.fanout Sw)
  let r2 := (rotateTProg idLetter).comp (iw.fanout Sw)
  let p2 := (shiftTProg (m := m) (R := R)).comp (i.fanout r1)
  let p3 := (shiftTProg (m := m) (R := R)).comp (iw.fanout ((mirrorTProg adjLetter conjLetter adjTab conjTab).comp r2))
  let p4 := (mirrorTProg adjLetter conjLetter adjTab conjTab).comp Sz
  let app := fun (x y : Program _ (List (RefEntry m R)) (WI m R) (TLb m R)) =>
    (appendFramedList (refEntryBits m R)).comp (x.fanout y)
  exact app (app (app Sz p2) p3) p4

abbrev LayerStepsProgram.LR (m R : ℕ) := prodBitEncoding (prodBitEncoding (TLb m R) (TLb m R)) (listBitEncoding natBitEncoding)
open LayerStepsProgram

abbrev LI (m R : ℕ) := prodBitEncoding (LR m R) (prodBitEncoding natBitEncoding natBitEncoding)

/-- One layer step, from the inserted templates `B`, the caps `C`, the numbers of input strands `ks`, and
the index `j` and number `k` of input strands of a layer. -/
def layerClient : Program (((List (RefEntry m R) × List (RefEntry m R)) × List ℕ) × (ℕ × ℕ))
    (CapStep m R) (LI m R) (capStepBits m R) := by
  let BC := (projectFirst (prodBitEncoding (TLb m R) (TLb m R)) (listBitEncoding natBitEncoding)).comp
    (projectFirst (LR m R) (prodBitEncoding natBitEncoding natBitEncoding))
  let B := (projectFirst (TLb m R) (TLb m R)).comp BC
  let C := (projectSecond (TLb m R) (TLb m R)).comp BC
  let ks := (projectSecond (prodBitEncoding (TLb m R) (TLb m R)) (listBitEncoding natBitEncoding)).comp
    (projectFirst (LR m R) (prodBitEncoding natBitEncoding natBitEncoding))
  let j := (projectFirst natBitEncoding natBitEncoding).comp (projectSecond (LR m R) (prodBitEncoding natBitEncoding natBitEncoding))
  let k := (projectSecond natBitEncoding natBitEncoding).comp (projectSecond (LR m R) (prodBitEncoding natBitEncoding natBitEncoding))
  let c := naturalListSum.comp ((takeFramedList natBitEncoding).comp (j.fanout ks))
  let top := naturalListSum.comp ((mapFramedList (eSlot (m := m) (R := R))).comp
    ((takeFramedList (refEntryBits m R)).comp ((constant (LI m R) natBitEncoding 1).fanout
      ((dropVariableFramedList (refEntryBits m R)).comp (c.fanout C)))))
  let q := subtract.comp ((add.comp (top.fanout (constant (LI m R) natBitEncoding 1))).fanout k)
  let st := fun (n : Program _ ℕ (LI m R) natBitEncoding) =>
    (appendFramedList (refEntryBits m R)).comp (B.fanout ((takeFramedList (refEntryBits m R)).comp (n.fanout C)))
  let kk := add.comp (k.fanout k)
  let ck := add.comp (c.fanout k)
  let real := ((compareTWProg idLetter adjLetter conjLetter adjTab conjTab).comp (q.fanout (kk.fanout (st c)))).fanout
    ((testTProg adjLetter conjLetter adjTab conjTab).comp (st ck))
  let isZ := equal.comp (k.fanout (constant (LI m R) natBitEncoding 0))
  exact (selectByBool (capStepBits m R)).comp (isZ.fanout ((constant (LI m R) (capStepBits m R) ([], [])).fanout real))

end Programs


section Compiled

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

end Compiled

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
