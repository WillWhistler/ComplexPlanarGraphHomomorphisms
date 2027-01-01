module

public import SymPlGH.Assembly.CellsJWholeHeads
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsEndMoment
public import SymPlGH.Assembly.Notation

/-!
# One isolated passed column at every cell from the end-cut trace moment (Lemma 15.17)

See Section 15.

At every cell and pair, with the identity of the physical pair as the head, the middle identity for `U = f fᴴ`
(`cellMid_shoreZero_iso`, `cellMid_shoreOne_iso` at the head `1`), the passed form of the slices, the naturality of
`f fᴴ` and the total trace moment `Σ_z |tr A_z|² = d_B k` of the passed centre slices give the Gram `d_B P`
(`EndMoment.gram_of_end_trace`), and with the head `F_t = ρ(e_t)` (`cellsJ_head_eq_relUnit`) one isolated column
(`RNatCell.oneColumn_of_endMoment`): `cellsJOneColumn_of_endMoment`, the leaf `hcol` of
`cellsJLegs_gram_of_oneColumn`.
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
open SymPlGH.Even.Record (pointReaders)
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.Lp Notation.cwD Notation.ActC
  SymPlGH.Notation.KJ Notation.QJ Notation.KZs Notation.FH

/-- **The column square of a comparison code is natural for its first pair passage**:
`Σ_l (f fᴴ)(l, h) P(i, l) = Σ_l (f fᴴ)(i, l) P(l, h)` for the passage `P` of the pair carrier of the fused letter `j`
through the comparison code. -/
def CellsJFirstPassSq {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt) (j : Fin 2)
    {Zc : FrobCode} (f : Matrix ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H Zc.H ℂ) : Prop :=
  ∀ i h, ∑ l, (f * fᴴ) l h • passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V'
      (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j))) i l =
    ∑ l, (f * fᴴ) i l • passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V'
      (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j))) l h

/-- **One isolated passed column at every cell from the end-cut trace moment**. -/
theorem cellsJOneColumn_of_endMoment
    (hadj : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        (fun (cy : (DtD (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters (2 ^ s)) => q)
            (chargedPair (2 ^ s) j)) y => (placeSlice (openedPointAction DtD L ActC j) cy.1)ᴴ cy.2 y) ∈
          (Lp).currentCodeMapBank
          (shores (cwD (chargedPair (2 ^ s) j)))
          (Fin.append (shores (openedKeptWord D (2 ^ s) (DtD (RNatSort.comp j)).word))
            (shores (cwD (chargedPair (2 ^ s) j))))
          (currents (cwD (chargedPair (2 ^ s) j)))
          (Fin.append (currents (openedKeptWord D (2 ^ s) (DtD (RNatSort.comp j)).word))
            (currents (cwD (chargedPair (2 ^ s) j))))
          (pairPinChart D (2 ^ s) j)
          (orderedProductChart (openedKeptChart S (DtD (RNatSort.comp j)).word * (DtD (RNatSort.comp j)).emb)
            (pairPinChart D (2 ^ s) j)))
    (hρ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction (openedPointAction DtD L ActC j))
    (hfk : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        ∃ (f : Matrix (KJ j).H (KZs).H ℂ) (k : ℂ) (A : (KZs).H → Matrix (Fin q) (Fin q) ℂ),
          (∀ z, A z ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) = colAct (fun h => QJ j h) f z) ∧
          k ≠ 0 ∧ star k = k ∧
          CellsJFirstPassSq DtD L j f ∧
          (∀ v : _ → ℂ, ∃ z : (KZs).H → ℂ, fᴴ *ᵥ (f *ᵥ z) = k • z ∧
            f *ᵥ z = (RNatCell.cellRowE cell (openedCodeOpening DtD L (RNatSort.comp j)).emb (HWc j))ᴴ *ᵥ
              fun p => v p.1 * RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell) p.2) ∧
          ∑ z, star (A z).trace * (A z).trace = (cell.hostDB : ℂ) * k) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        Nonempty (OneColumnWitness (placeSlice (openedPointAction DtD L ActC j)) (FH j) (cell.hostDB : ℂ)) := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j
  have hf₀ := @hfk q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j
  cases hf₀ with
  | intro f hf =>
    cases hf with
    | intro k hk =>
      cases hk with
      | intro A hA =>
        kernel_exact RNatCell.oneColumn_of_endMoment cell DtD L HWc
          ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc)
            j (@hadj q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j)
              (@hρ q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j) _
          (@cellsJ_head_eq_relUnit @hρ q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j (RNatCell.cellPairPt S))
            f k A hA.1 hA.2.1 hA.2.2.1
          hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2

end SymPlGH.Assembly.OuterJoin
