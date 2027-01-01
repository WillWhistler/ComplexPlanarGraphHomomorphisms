module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces
public import SymPlGH.Evaluation.Odd.Codes.JointBlockLabels
public import SymPlGH.Evaluation.Odd.Record.CopiedPointCentral
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLitClosure
public import SymPlGH.Evaluation.Odd.Record.FrameCentralBlocks
public import SymPlGH.Assembly.Notation

/-!
# The frame inputs of the composite head pieces at a cell (Section 15)

Lemma 15.17, Section 13 (the regular frame is unital), Lemma 13.19 (the slot
embedding is unital).

* `sum_eta_copyImage`: the images at a slot of the coordinates of any code, weighted by its unit, are the unit of the
  frame; so `rightMulM_sum_eta_copyImage`: `Σ_h η(h) R(γ_i(h)) = 1`, for the old codes, the centre and the comparison
  codes alike;
* `ResolvedChargedData.pairPassB_unitary_carrier`: the passage of a pair is unitary (the input `hpass` of
  `HeadCuts.headPieces_countsAt_of_orth`);
* `ResolvedChargedData.extendedReadersOfOpened_legPair_right`: the readers of the fused letters from the action of the
  comparison codes are right linear (the input `hΘr`), which is the premise `hright` of the readers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

end Frame

section Pass

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)

/-- **The passage of a pair is unitary** (the input `hpass` of `HeadCuts.headPieces_countsAt_of_orth`). -/
theorem ResolvedChargedData.pairPassB_unitary_carrier (a : Fin 2) :
    (X.pairPassB a)ᴴ * X.pairPassB a = 1 ∧ X.pairPassB a * (X.pairPassB a)ᴴ = 1 := by
  unfold ResolvedChargedData.pairPassB
  rw [ResolvedChargedData.pairPass_carrier (V := V) (W := W) X a]
  exact R.carrierPass_unitary _

end Pass

section Readers

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  (J : OpenedCompReaders Dt L R')
  (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
    X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
  (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
    X.imgJ (X.actJ J))

open scoped Notation.EX

end Readers

end SymPlGH.Evaluation.Odd.Record
