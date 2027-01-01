module

public import SymPlGH.Assembly.CellsJHeadWeights
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJointRightWeights
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Assembly.Notation

/-!
# The right head weights at every cell are idempotent (Section 15)

See Lemma 15.17.

At every cell the right head weights `W^R(p_L, p_R, h)`, the carried joint traces divided by `d_B`, are idempotent in
the product of the comparison code: the left head weights are (`hWL`), the joint slice traces are `d_B conj(W^L)`
(`cellsJJointSlices_traces`), and at each fused letter two inclusions `f`, `g` of a centre natural for the first
passage of the comparison code read the two partial traces of the common middle with `E^ᴴ d_i = V f_iᴴ`, take a common
product and satisfy `T₀ f = g` (`hinc0`, `hinc1`), so `RNatCell.cellRightWeight_idem_zero` and
`RNatCell.cellRightWeight_idem_one` apply (`cellsJRightWeights_idem`). The conclusion is the input `hWR` of
`cellsJRightMet_of_jointWeights`.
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
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open ComplexRecordData (carriedFibre)
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.HA SymPlGH.Notation.KJ Notation.ActC
  SymPlGH.Notation.HLn_HRn Notation.HJn Notation.PassFN SymPlGH.Notation.PassN Notation.WRc

/-- **The right head weights at every cell are idempotent** (Section 15):
from the idempotent left head weights and, at each fused letter, two inclusions of a centre natural for the first
passage that read the common middle and take a common product. -/
theorem cellsJRightWeights_idem
    (hWL : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) a pL pR j,
        ∑ h, ∑ h₂, (KJ a).m j (h, h₂) * cellsJHeadWeightL C hs finite roots pair S cell L a (pL, pR, h) *
          cellsJHeadWeightL C hs finite roots pair S cell L a (pL, pR, h₂) =
        cellsJHeadWeightL C hs finite roots pair S cell L a (pL, pR, j))
    (hinc0 : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD),
        ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (r : Matrix (Fin q × Z) (Z × Fin q) ℂ)
          (f g : Matrix (HJn 0) Z ℂ)
          (V : Matrix _ Z ℂ) (n : Matrix Z (Z × Z) ℂ) (T₀ : Matrix (HJn 0) (HJn 0) ℂ),
          MatrixPassNatural (PassFN 0 (Sum.inr (RNatSort.comp 0))) r fᴴ ∧
          MatrixPassNatural (PassFN 0 (Sum.inr (RNatSort.comp 0))) r gᴴ ∧
          (ComplexRecordData.unitInSecond (RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell)))ᴴ *
            RNatCell.cellRowE cell (DtD (RNatSort.comp 0)).emb (HWc 0) = V * fᴴ ∧
          (ComplexRecordData.unitInFirst (RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell)))ᴴ *
            RNatCell.cellRowE cell (DtD (RNatSort.comp 0)).emb (HWc 0) = V * gᴴ ∧
          T₀ * f = g ∧ (KJ 0).m * (f ⊗ₖ f) = f * n ∧ (KJ 0).m * (g ⊗ₖ g) = g * n)
    (hinc1 : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD),
        ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (r : Matrix (Fin q × Z) (Z × Fin q) ℂ)
          (f g : Matrix (HJn 1) Z ℂ)
          (V : Matrix _ Z ℂ) (n : Matrix Z (Z × Z) ℂ) (T₀ : Matrix (HJn 1) (HJn 1) ℂ),
          MatrixPassNatural (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass (RNatSort.comp 1))
            r fᴴ ∧
          MatrixPassNatural (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass (RNatSort.comp 1))
            r gᴴ ∧
          (ComplexRecordData.unitInSecond (RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell)))ᴴ *
            RNatCell.cellRowE cell (DtD (RNatSort.comp 1)).emb (HWc 1) = V * fᴴ ∧
          (ComplexRecordData.unitInFirst (RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell)))ᴴ *
            RNatCell.cellRowE cell (DtD (RNatSort.comp 1)).emb (HWc 1) = V * gᴴ ∧
          T₀ * f = g ∧ (KJ 1).m * (f ⊗ₖ f) = f * n ∧ (KJ 1).m * (g ⊗ₖ g) = g * n) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (openedNewCodes DtD L).charged)
            (openedNewCodes DtD L).letterSort
            (pointReaders R'.toSlotFrame ((openedNewCodes DtD L).points R') ((openedNewCodes DtD L).readers R')))
          (J : OpenedCompReaders DtD L R')
          (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
            X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
          (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
            X.imgJ (X.actJ J)),
          J.ρ = openedPointAction DtD L (fun j x => ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
            cell.cellLegsAct DtD cell.jHostChartW HWc j x) →
          ∀ a (pL : HLn) (pR : HRn) (g : HJn a),
            ∑ h, ∑ h₂, (KJ a).m g (h, h₂) * WRc a pL pR h * WRc a pL pR h₂ = WRc a pL pR g := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L Cd k R' X J hmem hright hJρ
  rw_cast hJρ
  have hflipD : ∀ t o x, passageBlock (oldMix S (DtD t).code (DtD t).word (DtD t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0 := fun t o x => by
    kernel_exact cell.sortsLeftD_copiedFlip (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 t o x
  refine Fin.forall_fin_two.mpr ⟨fun pL pR g => ?_, fun pL pR g => ?_⟩
  · take_chain [Z, iZ, dZ, r, f, g', V, n, T₀, nf, ng, h1, h2, hT, mf, mg] := hinc0 C hs finite roots pair S cell L
    kernel_exact RNatCell.cellRightWeight_idem_zero cell L HWc
      ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) (copiedPt_flips cell.M) hflipD pL pR
      (fun h => cellsJHeadWeightL C hs finite roots pair S cell L 0 (pL, pR, h))
      (fun h => cellsJJointSlices_traces C hs finite roots pair S cell L 0 pL pR h)
      (fun j => hWL C hs finite roots pair S cell L 0 pL pR j) r f g' nf ng V h1 h2 n T₀ hT mf mg g
  · take_chain [Z, iZ, dZ, r, f, g', V, n, T₀, nf, ng, h1, h2, hT, mf, mg] := hinc1 C hs finite roots pair S cell L
    kernel_exact RNatCell.cellRightWeight_idem_one cell L HWc
      ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc)
      (copiedPt_flips cell.M) hflipD (fun t m => rfl) pL pR
      (fun h => cellsJHeadWeightL C hs finite roots pair S cell L 1 (pL, pR, h))
      (fun h => cellsJJointSlices_traces C hs finite roots pair S cell L 1 pL pR h)
      (fun j => hWL C hs finite roots pair S cell L 1 pL pR j) r f g' nf ng V h1 h2 n T₀ hT mf mg g

end SymPlGH.Assembly.OuterJoin
