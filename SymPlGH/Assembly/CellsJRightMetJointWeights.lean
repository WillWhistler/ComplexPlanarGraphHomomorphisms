module

public import SymPlGH.Assembly.CellsJFrameCountsCentre
public import SymPlGH.Evaluation.Odd.Record.CoarseRightJointWeights
public import SymPlGH.Evaluation.Odd.Record.CarriedMetSelector
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The right met traces of the refined head pieces at every cell from the right head weights and the passed centre
selector (Section 15)

Lemma 15.17 (the right trace of a composite piece is the counit at `d_B` on the blocks it
meets), Lemma 15.17 (`P M = M`, `M² = M`, `B c M = g_α B c P`).

At every cell, with the right head weights `W^R(p_L, p_R, h)` the carried joint traces divided by `d_B` (so the carried
joint traces are `d_B W^R` by cancellation) idempotent in the code product (`hWR`), the old three-reader pieces
`P = cut · Θ_i` have the carried met traces `d_B tr E_α` (`RNatCell.coarseRight_of_joint_weights`). The refined
four-reader piece `M = cut · Z_x · Θ_i` is `Z_x P = (G ⊗ 1) P` (the centre cut commutes with the head cuts, and with
the old piece `cut · Θ_i` in its range form `hrange`, Lemma 15.17; `hsel`), a subprojection of `P`, and the pair
passage carries the selector, `c (G ⊗ 1) = (1 ⊗ G) c`
(`hpassG`), so `c M = (1 ⊗ G) c P` and `RNatCell.right_met_of_passed_selector` gives the right met traces of `M`:
the input `hR` of the frame counts through the centre selector (`cellsJRightMet_of_jointWeights`).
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


/-- Three commuting idempotents have an idempotent product. -/
theorem mul₃_idem_of_comm {Y : Type} [Fintype Y] [DecidableEq Y] {A B T : Matrix Y Y ℂ} (hA : A * A = A)
    (hB : B * B = B) (hT : T * T = T) (hAB : A * B = B * A) (hAT : A * T = T * A) (hBT : B * T = T * B) :
    A * B * T * (A * B * T) = A * B * T := by
  have hABT : (A * B) * T = T * (A * B) := by
    rw [Matrix.mul_assoc, hBT, ← Matrix.mul_assoc, hAT, Matrix.mul_assoc]
  calc A * B * T * (A * B * T) = (A * B) * (A * B) * (T * T) := by
        rw [Matrix.mul_assoc (A * B) T, ← Matrix.mul_assoc T, ← hABT]
        simp only [Matrix.mul_assoc]
    _ = A * B * T := by
        rw [Matrix.mul_assoc A B (A * B), ← Matrix.mul_assoc B A B, ← hAB, Matrix.mul_assoc A B B,
          ← Matrix.mul_assoc A A, hA, hB, hT]

/-- Matrix product written as a plain application of `HMul.hMul`. -/
local infixl:70 " *ₘ " => HMul.hMul

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.Lp Notation.EX SymPlGH.Notation.HA
  SymPlGH.Notation.ZA SymPlGH.Notation.PWc SymPlGH.Notation.KJ Notation.WLC_DhN_etc Notation.ActC Notation.QJ_2
  SymPlGH.Notation.HLn_HRn Notation.HZn Notation.HJn Notation.PassFN SymPlGH.Notation.PassN Notation.WRc

set_option hygiene false in
local notation "CUT" => (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) p.2.1.1 *
  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) p.2.1.2)

set_option hygiene false in
local notation "ZXc" => (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) p.2.2)

set_option hygiene false in
local notation "THc" => (X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a p.1)

set_option hygiene false in
local notation "GSUM" => (∑ β, Gs C hs finite roots pair S cell L R' X J hmem hright a p.1 p.2.1 p.2.2 β • X.blockE β)

/-- The idempotence of a product with a selector commuting with an idempotent product. -/
theorem met_sel_idem {Y : Type} [Fintype Y] [DecidableEq Y] {A B C : Matrix Y Y ℂ}
    (hM : A * B * C = B * (A * C)) (hcomm : B * (A * C) = A * C * B) (hP2 : A * C * (A * C) = A * C)
    (hZZ : B * B = B) : A * C * (A * B * C) = A * B * C ∧ A * B * C * (A * B * C) = A * B * C := by
  constructor
  · rw [hM, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, hP2]
  · rw [hM, Matrix.mul_assoc B, ← Matrix.mul_assoc (A * C) B, ← hcomm, Matrix.mul_assoc B (A * C), hP2,
      ← Matrix.mul_assoc, hZZ]

/-- A selector read through a passage that moves its factor. -/
theorem sel_pass_mul {U Y : Type} [Fintype U] [Fintype Y] {P : Matrix U Y ℂ} {A B C G : Matrix Y Y ℂ}
    {H : Matrix U U ℂ} (hM : A * B * C = B * (A * C)) (hsel : B * (A * C) = G * (A * C)) (hpass : P * G = H * P) :
    P * (A * B * C) = H * (P * (A * C)) := by
  rw [hM, hsel, ← Matrix.mul_assoc, hpass, Matrix.mul_assoc]

set_option maxHeartbeats 1000000 in
/-- **The right met traces of the refined head pieces at every cell from the right head weights and the passed
centre selector** (Section 15): the input `hR` of the frame
counts through the centre selector. -/
theorem cellsJRightMet_of_jointWeights
    (A : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), Fin 2 → openedIdx S (DtD RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (hActZ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j t, PassReaderNatural
            ((pairFirstCarrier (2 ^ s) (openedNewCodes DtD L).V' (openedNewCodes DtD L).W' j).pass t)
            ((openedCodeOpening DtD L RNatSort.centre).cable t) (A C hs finite roots pair S cell L j))
    (hρZ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j,
            ((openedNewCodes DtD L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ZA j))
    (hrange : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
          ∀ a (i : Fin ((EX).rs a).n) (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
            (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) x *
              ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
                X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
                X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) =
            ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
                X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
                X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) *
              X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) x)
    (hc_l : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), ((openedNewCodes DtD L).family.code (Sum.inl false)).IsCopy)
    (hcR : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), ((openedNewCodes DtD L).family.code (Sum.inl true)).IsCopy)
    (hnatJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j t,
      PassReaderNatural (PassN j t) ((openedNewCodes DtD L).family.T t (Sum.inr (RNatSort.comp j)))
        (placeSlice (openedPointAction DtD L ActC j)))
    (Gs : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
          ∀ a, Fin ((EX).rs a).n → Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)) →
            Fin (X.base.slots (Sum.inr RNatSort.centre)) → Fin X.refUnits.blocks → ℂ)
    (hsel : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
          (∀ a (i : Fin ((EX).rs a).n) (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
            (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) x *
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) =
              ((∑ β, Gs C hs finite roots pair S cell L R' X J hmem hright a i c x β • X.blockE β) ⊗ₖ
                (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i)))
    (hpassG : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
          ∀ a (i : Fin ((EX).rs a).n) (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
            (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
            X.pairPassB a *ₘ ((∑ β, Gs C hs finite roots pair S cell L R' X J hmem hright a i c x β • X.blockE β) ⊗ₖ
                (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) =
              ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
                (∑ β, Gs C hs finite roots pair S cell L R' X J hmem hright a i c x β • X.blockE β)) *ₘ X.pairPassB a)
    (hWR : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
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
            ∑ h, ∑ h₂, (KJ a).m g (h, h₂) * WRc a pL pR h * WRc a pL pR h₂ = WRc a pL pR g) :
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
          ∀ a (p : Fin ((EX).rs a).n × ((Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true))) ×
            Fin (X.base.slots (Sum.inr RNatSort.centre)))) α,
          ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
              X.blockE α) *ₘ (X.pairPassB a *ₘ
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) p.2.1.1 *ₘ
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) p.2.1.2) *ₘ
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) p.2.2 *ₘ
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a p.1) *ₘ (X.pairPassB a)ᴴ) ≠ 0 →
            (((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
              X.blockE α) *ₘ (X.pairPassB a *ₘ
                ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) p.2.1.1 *ₘ
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) p.2.1.2) *ₘ
                  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) p.2.2 *ₘ
                  X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a p.1) *ₘ (X.pairPassB a)ᴴ)).trace =
              (cell.hostDB : ℂ) * (X.blockE α).trace := by
  intro q P Rp D s C hs finite roots pair inR inL S cell L Cd k R' X J hmem hright hJρ a p α hne
  have hd0 : (cell.hostDB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (RNatCell.hostDB_pos cell).ne'
  have hflipD : ∀ t o x, passageBlock (oldMix S (DtD t).code (DtD t).word (DtD t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0 := fun t o x => by
    kernel_exact cell.sortsLeftD_copiedFlip (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 t o x
  have hnatJf : ∀ j t, PassReaderNatural (PassN j t)
      ((openedNewCodes DtD L).family.T t (Sum.inr (RNatSort.comp j))) (placeSlice (J.ρ j)) := fun j t => by
    rw_cast hJρ
    kernel_exact hnatJ C hs finite roots pair S cell L j t
  -- the old met traces from the right head weights
  have hjC : ∀ (j : Fin 2) (pL : HLn) (pR : HRn) (h : HJn j),
      (carriedFibre (PassN j (Sum.inl false)) (fun g => (placeSlice (HA false j) g)ᴴ) pL *
        carriedFibre (PassN j (Sum.inl true)) (fun g => (placeSlice (HA true j) g)ᴴ) pR *
        carriedFibre (PassN j (Sum.inr (RNatSort.comp j))) (fun g => (placeSlice (J.ρ j) g)ᴴ) h).trace =
        (cell.hostDB : ℂ) * WRc j pL pR h := fun j pL pR h => by
    exact (mul_div_cancel_left₀ _ hd0).symm.trans (mul_div_assoc' _ _ _).symm
  have hold := RNatCell.coarseRight_of_joint_weights cell L R' X J hmem hright hflipD HWc _ hJρ (fun t m => rfl)
    hnatJf (fun j t => WRc j t.1 t.2.1 t.2.2) (hWR C hs finite roots pair S cell L R' X J hmem hright hJρ) hjC
    (hc_l C hs finite roots pair S cell L) (hcR C hs finite roots pair S cell L) hd0 a p.1 p.2.1 α
  -- the refined piece through the selector
  have hZc : CUT * ZXc =
      ZXc * CUT := by
    kernel_exact centreHost_comm_placesCut (hActZ := hActZ C hs finite roots pair S cell L) X (copiedPt S) a p.2.1
      p.2.2
  have hZZ : ZXc * ZXc = ZXc := by
    have e := X.placeCut_orth (hρZ C hs finite roots pair S cell L a) p.2.2 p.2.2
    kernel_exact e.trans (if_pos rfl)
  have hP2 : CUT * THc * (CUT * THc) = CUT * THc := by
    have hL := X.placeCut_orth (headAction_placeAction (copiedPt S) false a) p.2.1.1 p.2.1.1
    have hRr := X.placeCut_orth (headAction_placeAction (copiedPt S) true a) p.2.1.2 p.2.1.2
    have hT := (EX).orth a p.1 p.1
    kernel_exact mul₃_idem_of_comm (hL.trans (if_pos rfl)) (hRr.trans (if_pos rfl)) (hT.trans (if_pos rfl))
      (cell.splitHeads_cross L R' X hflipD a p.2.1.1 p.2.1.2)
      (cell.splitHeads_commL L R' X J hmem hright hflipD HWc
        ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) hJρ (fun t m => rfl) a p.2.1.1 p.1)
      (cell.splitHeads_commR L R' X J hmem hright hflipD HWc
        ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) hJρ (fun t m => rfl) a p.2.1.2 p.1)
  have hM : CUT * ZXc * THc = ZXc * (CUT * THc) := by
    kernel_exact (congrArg (fun M => M * THc) hZc).trans (Matrix.mul_assoc ZXc CUT THc)
  have hsel1 := crossApp% (@hsel) q P Rp D s C hs finite roots pair inR
      inL S cell L Cd k R' X J hmem hright hJρ a p.1
      p.2.1 p.2.2
  have hcomm : ZXc * (CUT * THc) = (CUT * THc) * ZXc := by
    kernel_exact crossApp% (@hrange) q P Rp D s C hs finite roots pair inR
      inL S cell L Cd k R' X J hmem hright hJρ a p.1
      p.2.1 p.2.2
  have hpm := met_sel_idem hM hcomm hP2 hZZ
  have hp : (CUT * THc) * (CUT * ZXc * THc) = CUT * ZXc * THc := hpm.1
  have hm : (CUT * ZXc * THc) * (CUT * ZXc * THc) = CUT * ZXc * THc := hpm.2
  have hsq : X.pairPassB a * (CUT * ZXc * THc) =
      ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
        GSUM) *
        (X.pairPassB a * (CUT * THc)) := by
    kernel_exact sel_pass_mul hM hsel1 (crossApp% (@hpassG) q P Rp D s C hs finite roots pair
        inR
        inL S cell L Cd k R' X J hmem hright a p.1
        p.2.1 p.2.2)
  have hs := RNatCell.right_selector_from_blocks (X.blockE α)
    GSUM
    (Gs C hs finite roots pair S cell L R' X J hmem hright a p.1 p.2.1 p.2.2 α)
    (blockE_mul_blockSum X.blockE X.blockE_mul _ α) (X.pairPassB a) _ _ hsq
  exact RNatCell.right_met_of_passed_selector _ _ (X.pairPassB a) _ _ _ hp hm hs hold hne

end SymPlGH.Assembly.OuterJoin
