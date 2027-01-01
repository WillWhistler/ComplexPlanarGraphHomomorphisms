module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedNatural
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsPlaces
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedSlotRealizeAt
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened

/-!
# The centre selects on the readers of an action of the comparison codes (Lemma 15.17)

Lemma 15.17 (A), Lemma 13.19.

For an action `ρ` of the comparison codes at a resolution of a cell, the centre selects on its readers
(`RNatCell.LegsCentreSelector`) when, at every charged datum over the frame and readers with the action `ρ`, there are
block weights `G_β` for every fused letter, reader, pair of slots of the old codes and slot of the centre such that
the place cut `C` of the host action of the centre on the old three-place product `D₃ = D^L D^R Θ_i` is
`C D₃ = (G ⊗ 1) D₃` with `G = Σ_β G_β E_β`, the cut commutes with `D₃`, and
`G` passes the pair passage of the left shore, `c (G ⊗ 1) = (1 ⊗ G) c`. The host action of the centre
is the turned action at the scale `κ = a / s` of the centre (`RNatCell.centreKappa`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Cell

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

set_option hygiene false in
local notation "EXs" => X.extendedReadersOfOpened J' hmem hright

set_option hygiene false in
local notation "D3s" a:max i:max c:max => (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false)
  (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false a) c.1 *
  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true)
  (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true a) c.2) *
  X.legPairReader (EXs).srt (EXs).rs (EXs).img (EXs).act a i

set_option hygiene false in
local notation "PZs" a:max x:max => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre)
  (ResolvedChargedData.centreHostAction Dt L (RNatCell.centreHeadAct (Y := cell) (Dt := Dt) hwZ
    κ (RNatCell.zWordCode cell).eOf) a) x

set_option hygiene false in
local notation "GSs" a:max i:max c:max x:max => (∑ β, Gs a i c x β • X.blockE β)

/-- **The centre selects on the readers of an action of the comparison codes** (Lemma 15.17): at
every charged datum over the frame of the resolution and readers of the comparison codes with the action
`ρ`, there are block weights `G_β` for every fused letter `a`, reader `i`, pair `c` of slots of the old codes and slot
`x` of the centre such that the place cut `C` of the host action of the centre on the old three-place product
`D₃ = (D^L_(c₁) D^R_(c₂)) Θ_i` is `C D₃ = (G ⊗ 1) D₃` with `G = Σ_β G_β E_β`, the cut commutes with `D₃`, and `G`
passes the pair passage of the left shore, `c (G ⊗ 1) = (1 ⊗ G) c`. -/
def RNatCell.LegsCentreSelector (cell : RNatCell S C finite) {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)
    {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)
    (ρ : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
      ((Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ) :
    Prop :=
  ∀ (hwZ : (Dt RNatSort.centre).word = RNatCell.keptWord cell (cellLastHostN cell.M cell.xfer cell.O
      (corner_one cell.O.res) (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.DL)
      (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1) (cpass_whole cell.O.res cell.M.Lv)
      (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1) (cpass_whole cell.O.res cell.M.Rv)
      (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots cell.d cell.lastSlotL
      cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.vacLaw cell.symm).obj)
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (J' : OpenedCompReaders Dt L R')
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ J' j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
      X.imgJ (X.actJ J')),
    J'.ρ = ρ → ∀ κ : ℂ, κ = (RNatCell.zWordCode cell).a /
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
        chartUnitScale (Fin q) pair.leftSupport) →
    ∃ Gs : ∀ a, Fin ((EXs).rs a).n → Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)) →
        Fin (X.base.slots (Sum.inr RNatSort.centre)) → Fin X.refUnits.blocks → ℂ,
      (∀ a i (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
        x, PZs a x * D3s a i c = (GSs a i c x ⊗ₖ
        (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) * D3s a i c) ∧
      (∀ a i (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
        x, PZs a x * D3s a i c = D3s a i c * PZs a x) ∧
      ∀ a i (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
        x, X.pairPassB 0 * (GSs a i c x ⊗ₖ
          (1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0)) (WordIdx X.base.letterDim (X.pairOf 0)) ℂ)) =
        ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf 0)) (WordIdx X.base.letterDim (X.pairOf 0)) ℂ) ⊗ₖ
          GSs a i c x) * X.pairPassB 0

end Cell

end SymPlGH.Evaluation.Odd.Record
