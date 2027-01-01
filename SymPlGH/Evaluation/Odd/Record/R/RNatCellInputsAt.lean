module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodesAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairReadAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagNatQ
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodesJ

/-!
# The inputs of the new codes at every cell

See Section 15.

At a cell the reading at the pair of slots is the reading of the lifted words of the cell (`RNatCell.onePairRead`). It
is linear over the pins: every actual map reads diagonally in the points of the pair (`onePairRead_pinLinear`). The
codes of the cell are the grade code, the code of the centre and the comparison codes on their sub-codes
(`sortsLeftD`). A sub-code has no realization of its own: it keeps the realization of its full code, the word, the
passages through the letters and the cut crossing, and only its range is cut further to `emb (v vᴴ) embᴴ`. So the
data of the codes at a cell (`CellCodeInputs`, `CellCodePremises`) are the full codes realized on words of letters
with their products, the squares of the crossings cut by the range of the first code at independent slot pairs, the
symmetric crossings, and the sub-code data with the passages of the full codes keeping the ranges of the sub-codes
(`DiagNatQ`). The cross laws of the full codes give those of the codes of the cell (`rnatCodes_of_realized`, by
`diag_cross_laws`), and with readers of the comparison codes acting through the legs of the pair, the codes of the
verification component at every cell, at the periods `2 ^ s`, `1 < s` (`rnatCodesAtCells_of_inputs`,
`rnatCodesAtCells_of_cellPremises`). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The reading at the pair of slots of a cell is linear over the pins** (Lemmas 15.16 and 15.17): an actual map of
the lifted words reads diagonally in the points of the pair. -/
theorem RNatCell.onePairRead_pinLinear (cell : RNatCell S C finite) : (RNatCell.onePairRead cell).PinLinear :=
  fun _ hg _ _ u v ha => RNatCell.pairReadAll_pinDiag cell hg ha v u

/-- **The realized inputs of codes at a cell** (Lemmas 15.16 and 15.17): a reading at the pair of slots of the
cell, linear over the pins, and one over two independent slot pairs; the codes realized on words of letters `W`, `Wᵛ`,
with their products as maps of the words; the squares of the crossings cut by the range of the first code at
independent slot pairs with the ranges, the projections and the passages through the letters; and symmetric
crossings. -/
structure CellRealizedInputs (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S) where
  /-- The reading at the pair of slots of the cell. -/
  R : OnePairRead S
  /-- The reading over two independent slot pairs. -/
  Kp : KPairRead R
  /-- The codes realized on words of letters. -/
  X : ∀ t, RealizedCode R (cellCodes cell Lc t)
  /-- The products as maps of the words. -/
  Mt : ∀ t, RealizedMul (X t)
  /-- The reading at the pair is linear over the pins: actual maps read block diagonally in the pins. -/
  pinLinear : ∀ {U V : R.𝒜} (g : U ⟶ V), R.act g → ∀ (a a' : oneSlotPt S) (u : R.idx U) (v : R.idx V), a' ≠ a →
    R.read g (a', v) (a, u) = 0
  sqE : ∀ s t, Kp.beside (R.wire (X s).l) (X t).range ≫ Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) =
    Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) ≫ Kp.beside' (R.wire (X s).l) (X t).range
  sqP : ∀ s t, Kp.beside (R.wire (X s).l) (X t).proj ≫ Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) =
    Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) ≫ Kp.beside' (R.wire (X s).l) (X t).proj
  sqPass : ∀ s t b, Kp.beside (R.wire (X s).l) ((X t).pass b) ≫
      Kp.place ((X s).cutCab (.tensor (.letter b) (WireTree.ofList (X t).l))) =
    Kp.place ((X s).cutCab (.tensor (WireTree.ofList (X t).l) (.letter b))) ≫
      Kp.beside' (R.wire (X s).l) ((X t).pass b)
  symm : ∀ s t, newCross (cellCodes cell Lc t) (cellCodes cell Lc s) *
      ((cellCodes cell Lc t).code.P ⊗ₖ (cellCodes cell Lc s).code.P) =
    (newCross (cellCodes cell Lc s) (cellCodes cell Lc t))ᴴ *
      ((cellCodes cell Lc t).code.P ⊗ₖ (cellCodes cell Lc s).code.P)

/-- **The new codes of a cell from the realized inputs of its full codes are the codes of the verification component
at the cell** (Lemmas 15.16 and 15.17): at a period above `2`, the grade code,
the code of the centre and two bridged comparison codes of the cell, with sub-code data of the comparison codes whose
ranges the passages of the full codes keep (`RNatCell.DiagNatQ`), the comparison codes those of the cut range
(`RNatCell.CutComp`). The sub-codes keep the realizations of their full
codes, so the cross laws of the full codes from the realized inputs restrict to the codes of the cell
(`diag_cross_laws`), when the self-crossing of every code realized with its product as a map of its word fixes the
coproduct; with readers of the comparison codes on their sub-codes acting through the legs of the pair and sub-codes
of the comparison code of the cell, they are the codes of the verification component. -/
theorem rnatCodes_of_realized (cell : RNatCell S C finite) (hper : 2 < period)
    (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
    (Hz : RNatCell.CellLetterData cell (RNatCell.zWordCode cell) (RNatCell.centreLetterPasses cell))
    (comp : Fin 2 → RNatCell.CellSortCode cell) (hbr : ∀ j, cell.SortBridged (comp j) hper) (hJ : cell.CutComp comp)
    (kc : Fin 2 → ℕ)
    (Dd : ∀ j, RNatCell.CellDiagData cell (comp j).K (comp j).Pw (kc j))
    (natQ : cell.DiagNatQ hper (cell.cellSorts Hg Hz comp) kc Dd)
    (F : CellRealizedInputs cell (cell.sortsLeft hper (cell.cellSorts Hg Hz comp)))
    (hcomm : ∀ {O : OpenedCode S} {Yr : RealizedCode F.R O},
      (∀ {U V : F.R.𝒜} (g : U ⟶ V), F.R.act g → ∀ (a a' : oneSlotPt S) (u : F.R.idx U) (v : F.R.idx V), a' ≠ a →
        F.R.read g (a', v) (a, u) = 0) →
      (∀ b b', passageBlock (O.cable O.word) b b' * (O.emb * O.embᴴ) =
        (O.emb * O.embᴴ) * passageBlock (O.cable O.word) b b') →
      RealizedMul Yr → newCross O O * (O.code.m)ᴴ = (O.code.m)ᴴ)
    (Ja : ∀ L : CrossLaws (cellCodes cell (cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd)),
      RNatCell.CellReadersActP cell (cellCodes cell (cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd)) L)
    (hJc : cell.JCutCodesAtD (cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd)) :
    ∃ (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np :=
  ⟨_, _, rnatCodes_of_opened cell (cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd)
    (cell.diag_cross_laws hper (cell.cellSorts Hg Hz comp) kc Dd
      (cellCrossLaws cell (cell.sortsLeft hper (cell.cellSorts Hg Hz comp)) F.Kp F.X F.sqE F.sqP F.sqPass F.symm F.Mt
        F.pinLinear hcomm)
      natQ)
    (Ja _) ⟨hper, Hg, Hz, comp, kc, Dd, hbr, hJ, rfl⟩ hJc⟩

/-- **The inputs of the new codes at a cell** (Lemmas 15.16 and 15.17): at a
period above `2`, the data of the grade code and of the code of the centre at their opened words, two bridged
comparison codes of the cell, sub-code data of the comparison codes whose ranges the passages of the full codes keep
(`RNatCell.DiagNatQ`), the realized inputs of the full codes (`CellRealizedInputs`), readers of the comparison codes
on their sub-codes acting through the legs of the pair, and sub-codes of the comparison code of the cell
(`RNatCell.JCutCodesAtD`). -/
def CellCodeInputs (cell : RNatCell S C finite) : Type 1 :=
  Σ' (hper : 2 < period) (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
    (Hz : RNatCell.CellLetterData cell (RNatCell.zWordCode cell) (RNatCell.centreLetterPasses cell))
    (comp : Fin 2 → RNatCell.CellSortCode cell) (_ : ∀ j, cell.SortBridged (comp j) hper) (_ : cell.CutComp comp)
    (kc : Fin 2 → ℕ)
    (Dd : ∀ j, RNatCell.CellDiagData cell (comp j).K (comp j).Pw (kc j))
    (_ : cell.DiagNatQ hper (cell.cellSorts Hg Hz comp) kc Dd)
    (_ : CellRealizedInputs cell (cell.sortsLeft hper (cell.cellSorts Hg Hz comp)))
    (_ : ∀ L : CrossLaws (cellCodes cell (cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd)),
      RNatCell.CellReadersActP cell (cellCodes cell (cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd)) L),
    cell.JCutCodesAtD (cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd)

/-- **The inputs at a cell give the codes of the verification component at the cell**, when the self-crossing of every
code realized with its product as a map of its word fixes the coproduct (Lemma 15.17). -/
theorem CellCodeInputs.rnatCodes {cell : RNatCell S C finite} (I : CellCodeInputs cell)
    (hcomm : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
      [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
      {S : ChargedSupportInputs D period pair} {R : OnePairRead S} {O : OpenedCode S} {Y : RealizedCode R O},
        (∀ {U V : R.𝒜} (g : U ⟶ V), R.act g → ∀ (a a' : oneSlotPt S) (u : R.idx U) (v : R.idx V), a' ≠ a →
          R.read g (a', v) (a, u) = 0) →
        (∀ b b', passageBlock (O.cable O.word) b b' * (O.emb * O.embᴴ) =
          (O.emb * O.embᴴ) * passageBlock (O.cable O.word) b b') →
        RealizedMul Y → newCross O O * (O.code.m)ᴴ = (O.code.m)ᴴ) :
    ∃ (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np := by
  obtain ⟨hper, Hg, Hz, comp, hbr, hJ, kc, Dd, natQ, F, Ja, hJc⟩ := I
  exact rnatCodes_of_realized cell hper Hg Hz comp hbr hJ kc Dd natQ F hcomm Ja hJc

/-- **The codes of the verification component at every cell** (Lemma 15.17), from
the inputs at every cell and the fixing of the coproducts by the self-crossings: at every support pair of every
two-power cyclic presentation of period `2 ^ s`, `1 < s`, with finite raw type and conjugation roots, every charged
support datum and every cell there, new codes with a placement that are the codes of the verification component at the
cell. -/
theorem rnatCodesAtCells_of_inputs
    (inputs : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Nonempty (CellCodeInputs cell))
    (hcomm : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
      [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
      {S : ChargedSupportInputs D period pair} {R : OnePairRead S} {O : OpenedCode S} {Y : RealizedCode R O},
        (∀ {U V : R.𝒜} (g : U ⟶ V), R.act g → ∀ (a a' : oneSlotPt S) (u : R.idx U) (v : R.idx V), a' ≠ a →
          R.read g (a', v) (a, u) = 0) →
        (∀ b b', passageBlock (O.cable O.word) b b' * (O.emb * O.embᴴ) =
          (O.emb * O.embᴴ) * passageBlock (O.cable O.word) b b') →
        RealizedMul Y → newCross O O * (O.code.m)ᴴ = (O.code.m)ᴴ) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∃ (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np := by
  intro q P Rp D s C hs finite roots pair _ _ S cell
  obtain ⟨I⟩ := inputs C hs finite roots pair S cell
  exact I.rnatCodes hcomm

/-- **The realized data of codes at the reading of a cell** (for Lemma 15.17): at the reading of the
lifted words of the cell at its pair of slots, a reading over two independent slot pairs; the codes realized on words of
letters with their products as maps of the words; the squares of the crossings cut by the range of the first code at
independent slot pairs with the ranges, the projections and the passages through the letters; and symmetric
crossings. -/
structure CellRealizedPremises (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S) where
  /-- The reading over two independent slot pairs. -/
  Kp : KPairRead (RNatCell.onePairRead cell)
  /-- The codes realized on words of letters. -/
  X : ∀ t, RealizedCode (RNatCell.onePairRead cell) (cellCodes cell Lc t)
  /-- The products as maps of the words. -/
  Mt : ∀ t, RealizedMul (X t)
  sqE : ∀ s t, Kp.beside ((RNatCell.onePairRead cell).wire (X s).l) (X t).range ≫
      Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) =
    Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) ≫
      Kp.beside' ((RNatCell.onePairRead cell).wire (X s).l) (X t).range
  sqP : ∀ s t, Kp.beside ((RNatCell.onePairRead cell).wire (X s).l) (X t).proj ≫
      Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) =
    Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) ≫
      Kp.beside' ((RNatCell.onePairRead cell).wire (X s).l) (X t).proj
  sqPass : ∀ s t b, Kp.beside ((RNatCell.onePairRead cell).wire (X s).l) ((X t).pass b) ≫
      Kp.place ((X s).cutCab (.tensor (.letter b) (WireTree.ofList (X t).l))) =
    Kp.place ((X s).cutCab (.tensor (WireTree.ofList (X t).l) (.letter b))) ≫
      Kp.beside' ((RNatCell.onePairRead cell).wire (X s).l) ((X t).pass b)
  symm : ∀ s t, newCross (cellCodes cell Lc t) (cellCodes cell Lc s) *
      ((cellCodes cell Lc t).code.P ⊗ₖ (cellCodes cell Lc s).code.P) =
    (newCross (cellCodes cell Lc s) (cellCodes cell Lc t))ᴴ *
      ((cellCodes cell Lc t).code.P ⊗ₖ (cellCodes cell Lc s).code.P)

/-- **The realized inputs of codes at a cell from their realized data at the reading of the cell**, which is linear
over the pins. -/
def CellRealizedPremises.inputs {cell : RNatCell S C finite} {Lc : RNatSort → LeftOpenedCode S}
    (H : CellRealizedPremises cell Lc) : CellRealizedInputs cell Lc where
  R := (RNatCell.onePairRead cell)
  Kp := H.Kp
  X := H.X
  Mt := H.Mt
  pinLinear := RNatCell.onePairRead_pinLinear cell
  sqE := H.sqE
  sqP := H.sqP
  sqPass := H.sqPass
  symm := H.symm

/-- **The data of the new codes at the reading of a cell** (Lemmas 15.16 and 15.17): the data of the inputs
(`CellCodeInputs`) with the realized data of the full codes at the reading of the lifted words of the cell at its pair
of slots (`CellRealizedPremises`). -/
def CellCodePremises (cell : RNatCell S C finite) : Type 1 :=
  Σ' (hper : 2 < period) (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
    (Hz : RNatCell.CellLetterData cell (RNatCell.zWordCode cell) (RNatCell.centreLetterPasses cell))
    (comp : Fin 2 → RNatCell.CellSortCode cell) (_ : ∀ j, cell.SortBridged (comp j) hper) (_ : cell.CutComp comp)
    (kc : Fin 2 → ℕ)
    (Dd : ∀ j, RNatCell.CellDiagData cell (comp j).K (comp j).Pw (kc j))
    (_ : cell.DiagNatQ hper (cell.cellSorts Hg Hz comp) kc Dd)
    (_ : CellRealizedPremises cell (cell.sortsLeft hper (cell.cellSorts Hg Hz comp)))
    (_ : ∀ L : CrossLaws (cellCodes cell (cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd)),
      RNatCell.CellReadersActP cell (cellCodes cell (cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd)) L),
    cell.JCutCodesAtD (cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd)

/-- **The inputs of the new codes at a cell from their data at the reading of the cell** (Lemmas 15.16 and 15.17): the
reading of the lifted words of the cell at its pair of slots is linear over the pins. -/
theorem cellCodeInputs_of {cell : RNatCell S C finite} (H : Nonempty (CellCodePremises cell)) :
    Nonempty (CellCodeInputs cell) := by
  obtain ⟨⟨hper, Hg, Hz, comp, hbr, hJ, kc, Dd, natQ, F, Ja, hJc⟩⟩ := H
  exact ⟨⟨hper, Hg, Hz, comp, hbr, hJ, kc, Dd, natQ, F.inputs, Ja, hJc⟩⟩

/-- **The codes of the verification component at every cell from the data of the codes at every cell**
(Lemma 15.17): at every support pair of every two-power cyclic presentation of
period `2 ^ s`, `1 < s`, with finite raw type and conjugation roots, every charged support datum and every cell there,
new codes with a placement that are the codes of the verification component at the cell; the self-crossings fix the
coproducts by `RealizedMul.comm` (Lemma 15.17). -/
theorem rnatCodesAtCells_of_cellPremises
    (premises : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Nonempty (CellCodePremises cell)) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∃ (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np :=
  rnatCodesAtCells_of_inputs
    (fun C hs finite roots pair _ _ S cell => cellCodeInputs_of (premises C hs finite roots pair S cell))
    (fun hlin hnat M => M.comm hlin hnat)

end SymPlGH.Evaluation.Odd.Record
