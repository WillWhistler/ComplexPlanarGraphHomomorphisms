module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentLiveChartSlot
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRootClasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentVacua
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The local transports at the roots of the classes of the host of the cell

Lemma 15.17 (minimal available projections under the two supports correspond bijectively by
`h Y = Y k`), Lemmas 15.18 and 15.24.

At the data of the host of the cell, the cell premises of the route at the bend datum (`CellBentData.premises`) carry
the transports of `BentCellPremises.rootTransports` to every root of the class of a minimal available seed at a
reading atom: the body of `CellBentData.RootTransports`, given the data of the slot pieces at the candidates `e c₀`
(`CellBentData.rootTransports_of_slotParts`). A reading atom passes the readers of the pieces
(`CellBentData.atom_passes_readers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped RNatCell.Notation.Eb RNatCell.Notation.Ib RNatCell.Notation.Wb RNatCell.Notation.hWb RNatCell.Notation.Rb
  RNatCell.Notation.lawsb_4 RNatCell.Notation.rdW RNatCell.Notation.lawsW_WFPW_etc RNatCell.Notation.AtI_2

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

/-- **A reading atom passes the readers of the pieces** (Section 15): it passes every embedded letter. -/
theorem CellBentData.atom_passes_readers (I : CellBentData Y Np R' X E) {c₀ : (Rb).Reg → X.L.K} (hc : AtI c₀)
    (a : Fin (Ib).datum.slotMatePieces) :
    RecordDatum.ocut (Rb) c₀ (rdW a) = RecordDatum.rcut (lawsb) c₀ (rdW a) := by
  have hl : (Rb).LetterCentralOn (lawsb) (Set.range RecordDatum.wemb) c₀ := by kernel_exact hc.1.1
  exact ocut_eq_rcut_of_letterCentralOn hl (fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨_, rfl⟩) (rdW a)
    (obimod_wireSmReader (Ib).laws (hWb) a)

/-- **The local transports at the roots of a class from the data of the slot pieces at the candidates**
(Lemmas 15.17 and 15.18): at a reading atom `c₀` and a minimal available seed `s`, every root of the class of `s`
transports in both directions through every piece cut by `c₀`, given, at the cell premises, the data of the slot
pieces at the cuts `e c₀` of the corner by the minimal available `e`. -/
theorem CellBentData.rootTransports_of_slotParts (I : CellBentData Y Np R' X E)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair)
    (hw : I.cw.vacua.ProjRuleOn I.fl.wire (fun {_} f => (WFPW).ORealized R'.ι (lawsW) f))
    (hc₀ : ∀ i, (WFPW).URealized R'.ι (lawsW) (I.c₀ i) ∧
      (WFPW).URealized R'.ι (lawsW) (RecordDatum.oadj (lawsW) (I.c₀ i)))
    (hcounts : FusedSlotCountsAt I.dB X E)
    (hS : ∀ c₀ (hc : ((RecordDatum.WireCell.lifts (PremI).Cw).scalarLetterAlgebra
        (RecordDatum.WireCell.lifts_laws (PremI).hC) (Set.range RecordDatum.wemb)).IsAtom c₀) (e : (Rb).Reg → X.L.K),
      RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) e →
      ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
        (PremI).SlotPartsAt hc ((Rb).prod e c₀) ((Ib).datum.smPieceAt b (some j)))
    {c₀ s : (Rb).Reg → X.L.K} (hc : AtI c₀) (hs : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) s) :
    I.RootTransports c₀ s := by
  intro h hh p
  have hhM : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) h := (I.classRoot_minimalAvail_iff hh).mp hs
  have hc' : ((RecordDatum.WireCell.lifts (PremI).Cw).scalarLetterAlgebra
      (RecordDatum.WireCell.lifts_laws (PremI).hC) (Set.range RecordDatum.wemb)).IsAtom c₀ := by kernel_exact hc
  have r := (PremI).rootTransports rd hδ hav hX hc' (by kernel_exact hw) (hS c₀ hc') hhM p
  kernel_exact r

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
