module

public import SymPlGH.Assembly.SolutionOpenWired
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCopiedFlipDiag
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Evaluation.Odd.Record.HeadWeightColumns
public import SymPlGH.Evaluation.Odd.Record.HeadBlocksPassage
public import SymPlGH.Evaluation.Odd.Record.CarriedHeadsLetterTwo
public import SymPlGH.Evaluation.Odd.Codes.PlaceLiveSupport

public import SymPlGH.Evaluation.Odd.Record.CarriedAdjRelUnit
public import SymPlGH.Evaluation.Odd.Record.CompositeSplitHeads
public import SymPlGH.Assembly.Notation

/-!
# The head weights of the frame counts at every cell (Lemma 15.17)

Sections 13 and 15.

At every cell, with the comparison codes on the sub-codes of the whole bundle and the scaled legs of the chart of the
host letters as their action, the two old codes are COPY codes (`cellsJOldCopyL`, `cellsJOldCopyR`). The left head
weight of a head `(p, p')` at a point `h` of a comparison code is the normalized joint trace
`W^L = conj tr(F ρ_h) / d_B` with the joint head block `F = B^R_(p') B^L_p` (`cellsJHeadWeightL`), the right head weight
the normalized carried trace `W^R = tr(C^L_p C^R_(p') C_h) / d_B` of the carried fibres (`cellsJHeadWeightR`); so the
joint slice and carried traces are `d_B conj W^L` and `d_B W^R` (`cellsJJointSlices_traces`, `cellsJCarried_traces`).

The weights are idempotent in the product of the comparison code when the slices, respectively the adjoint carried
fibres, have the projected Gram `d_B P` and contain the head block in their image (`cellsJHeadWeightL_idem_of`,
`cellsJHeadWeightR_idem_of`): the joint head block and its carried form, the conjugate joint block on the second
letter, are self-adjoint idempotents, since the head slices of the COPY codes are and commute at the copied points,
and the trace column of a self-adjoint idempotent in the image of an action with a projected Gram is idempotent
(`FrobCode.gramColumn_idem`; no faithfulness).

The right trace is read at one centre point (Section 15: after the slide the summation over
the centre has a unique surviving index): the centre point `e = B_(r r)` of the copied pair, the joint head block at
the copied points. The right head weight at it is `W^R_e = tr(e C^L_p C^R_(p') C_h e) / d_B`
(`cellsJHeadWeightRe`, `cellsJCarried_traces_e`), idempotent when the cut adjoint carried fibres `e C_hᴴ` have the
projected Gram `d_B P` and `e` commutes with the adjoint carried fibres (`cellsJHeadWeightRe_idem_of`); `e` commutes
with the carried head block, which lives on the second letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders PassReaderNatural)
open ResolvedChargedData
open ComplexRecordData (carriedFibre)
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.HA SymPlGH.Notation.KJ Notation.ActC
  Notation.QJ_2 SymPlGH.Notation.HLn_HRn Notation.HJn SymPlGH.Notation.PassN Notation.CJ

set_option hygiene false in
local notation "CH" o:max j:max p:max => carriedFibre (PassN j (Sum.inl o)) (fun g => (placeSlice (HA o j) g)ᴴ) p

/-- An entry of the Gram of a family that is a multiple of a matrix. -/
theorem cellsJ_famGram_entry {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
    (F : H → Matrix Y Y ℂ) (d : ℂ) (Pm : Matrix H H ℂ) (hG : famGram F = d • Pm) (h k : H) :
    ((F h)ᴴ * F k).trace = d * Pm h k := by
  have e := congrFun (congrFun hG h) k
  simpa only [famGram, Matrix.smul_apply, smul_eq_mul] using e

/-- **The left old code at every cell is a COPY code** (Section 13; the outer codes of the extended family). -/
theorem cellsJOldCopyL :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), ((openedNewCodes DtD L).family.code (Sum.inl false)).IsCopy :=
  fun C hs finite roots pair _ _ S cell L => FrobNewCodes.outer_isCopy (openedNewCodes DtD L) false

/-- **The right old code at every cell is a COPY code** (Section 13; the outer codes of the extended family). -/
theorem cellsJOldCopyR :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), ((openedNewCodes DtD L).family.code (Sum.inl true)).IsCopy :=
  fun C hs finite roots pair _ _ S cell L => FrobNewCodes.outer_isCopy (openedNewCodes DtD L) true

/-- **The left head weights at every cell** (Lemma 15.17): the normalized joint trace
`W^L_(p, p')(h) = conj tr(B^R_(p') B^L_p ρ_h) / d_B` of the joint head block against the slices of the comparison
code. -/
def cellsJHeadWeightL :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2), HLn × HRn × HJn j → ℂ :=
  fun C hs finite roots pair _ _ S cell L j t =>
    jointCol (K := KJ j) (placeSlice (HA true j) t.2.1 * placeSlice (HA false j) t.1)
      (fun h => QJ j h) (cell.hostDB : ℂ) t.2.2

/-- **The joint slice traces at every cell are `d_B` times the conjugate left head weights** (Lemma 15.17). -/
theorem cellsJJointSlices_traces :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2) (pL : HLn) (pR : HRn) (h : HJn j),
      (QJ j h * placeSlice (HA true j) pR * placeSlice (HA false j) pL).trace =
        (cell.hostDB : ℂ) * star (cellsJHeadWeightL C hs finite roots pair S cell L j (pL, pR, h)) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L j pL pR h
  kernel_exact jointCol_trace (K := KJ j) (placeSlice (HA true j) pR) (placeSlice (HA false j) pL) (fun h => QJ j h)
      (cell.hostDB : ℂ) (Nat.cast_ne_zero.mpr (RNatCell.hostDB_pos cell).ne') (Complex.conj_natCast _) h

/-- **The left head weights at every cell are idempotent** (Lemma 15.17), from the place action of the
comparison codes (`hρ`), the Gram of their slices `d_B` times the projection onto the complement of its kernel
(`hG`: the Gram scalar is `d_B`) and the head slices in the image of the slices (`himH`): the joint head block is a
self-adjoint idempotent in the image (`headBlock_herm`, `headBlock_idem`, `exists_image_mul`), so its trace column is
idempotent (`jointCol_idem`). -/
theorem cellsJHeadWeightL_idem_of
    (hρ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2), (KJ j).PlaceAction (openedPointAction DtD L ActC j))
    (hG : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
            famGram (placeSlice (openedPointAction DtD L ActC j)) =
              (cell.hostDB : ℂ) • kerProj (famGramCols (placeSlice (openedPointAction DtD L ActC j))))
    (himH : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2) (o : Bool) (p : ((openedNewCodes DtD L).family.code (Sum.inl o)).H),
            ∃ u : HJn j → ℂ, placeSlice (HA o j) p = ∑ h, u h • QJ j h) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) a pL pR j,
        ∑ h, ∑ h₂, (KJ a).m j (h, h₂) * cellsJHeadWeightL C hs finite roots pair S cell L a (pL, pR, h) *
          cellsJHeadWeightL C hs finite roots pair S cell L a (pL, pR, h₂) =
        cellsJHeadWeightL C hs finite roots pair S cell L a (pL, pR, j) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L a pL pR j
  have hflipD := cell.sortsLeftD_copiedFlip (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1
  have hGk : ∀ h k, ((QJ a h)ᴴ * QJ a k).trace = (cell.hostDB : ℂ) *
      kerProj (famGramCols (placeSlice (openedPointAction DtD L ActC a))) h k := by
    kernel_exact cellsJ_famGram_entry _ _ _ (hG C hs finite roots pair S cell L a)
  have hPk := kerProj_isOrthProjection (famGramCols (placeSlice (openedPointAction DtD L ActC a)))
  have hAB := exists_image_mul (K := KJ a) (fun h => QJ a h) (hρ C hs finite roots pair S cell L a).mul
    (himH C hs finite roots pair S cell L a true pR) (himH C hs finite roots pair S cell L a false pL)
  cases hAB with
  | intro u hu =>
    kernel_exact jointCol_idem (K := KJ a) (fun h => QJ a h) (hρ C hs finite roots pair S cell L a).mul
      (kerProj (famGramCols (placeSlice (openedPointAction DtD L ActC a)))) (cell.hostDB : ℂ) hGk hPk.idempotent
      hPk.hermitian (Nat.cast_ne_zero.mpr (RNatCell.hostDB_pos cell).ne')
      (placeSlice (HA true a) pR * placeSlice (HA false a) pL) u hu
      (ResolvedChargedData.headBlock_herm (copiedPt S) (copiedPt_flips cell.M) hflipD a pL pR)
      (ResolvedChargedData.headBlock_idem (copiedPt S) (copiedPt_flips cell.M) hflipD a pL pR) j

set_option hygiene false in
local notation "Ee" j:max => (placeSlice (HA true j) (copiedPt S true) * placeSlice (HA false j) (copiedPt S false))

end SymPlGH.Assembly.OuterJoin
