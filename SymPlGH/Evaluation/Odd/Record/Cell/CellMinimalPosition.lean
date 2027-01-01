module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellMemberRoots
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCopiedPinPosition
public import SymPlGH.Evaluation.Odd.Record.PinPositionSelect
public import SymPlGH.Evaluation.Odd.Record.AvailableSupportField
public import SymPlGH.Evaluation.Odd.Record.RootMemberPosition
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The position of a minimal available projection of the bend datum

Lemma 15.17 (available supports), Theorem 15.1 (the position of a copied
pair).

The positions of the copied pairs are available projections when they are central (`copiedPointPattern_frameAvailable`),
and they sum to the unit (`sum_copiedPointPattern`). Their field lifts are available at the bend datum, so a minimal
available projection lies below one of them (`RecordDatum.minimalAvail_under_sum`): every minimal available projection
of the bend datum lies below the position of a pair of copied points (`RNatCell.cellBent_exists_position`). This needs
no minimality over the complex numbers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_2

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

/-- **A minimal available projection of the bend datum lies below the position of a pair of copied points**
(Section 15): when the positions are central, their field lifts are available and sum to
the unit, so a minimal available projection lies below one of them. -/
theorem cellBent_exists_position (hR : MatOverL X.L R'.ι)
    (hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range)
    (hcen : ∀ c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
      leftMulM R'.toSlotFrame.mul (N.copiedPointPattern R' c.1 c.2) =
        rightMulM R'.toSlotFrame.mul (N.copiedPointPattern R' c.1 c.2))
    {e : (Rb).Reg → X.L.K} (he : RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) e) :
    ∃ c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
      X.complexData.prod (fun a => X.L.complexEmbedding (e a)) (N.copiedPointPattern R' c.1 c.2) =
        fun a => X.L.complexEmbedding (e a) := by
  classical
  choose z hz using fun c => RNatCell.cellBent_twistedCopiedPin_overL Y N R' X E hR hE c
  have hzA : ∀ c, cellAvail Y Np R' X E (z c) := fun c => by
    have h1 : (fun a => X.L.complexEmbedding (z c a)) = N.copiedPointPattern R' c.1 c.2 := funext (hz c)
    have h2 : ComplexRecordData.AvailableProj (C := X.complexData)
        ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') (N.copiedPointPattern R' c.1 c.2) :=
      Np.copiedPointPattern_frameAvailable Y.xfer Y.roots C Y.conj Y.keep finite R' c.1 c.2 (hcen c)
    exact (congrArg (ComplexRecordData.AvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R')) h1).mpr h2
  have hAv := fun w (hw : cellAvail Y Np R' X E w) => cellAvail_centralIdem (Y := Y) (Np := Np) (R' := R') hw
  have hmul := fun a b (ha : cellAvail Y Np R' X E a) (hb : cellAvail Y Np R' X E b) =>
    cellAvail_prod (Y := Y) (Np := Np) (R' := R') ha hb
  have hlaws := X.claws.to_reference_laws
  have hep : ∀ (w w' : (Rb).Reg → X.L.K) (i : (Rb).Reg), X.L.complexEmbedding ((Rb).prod w w' i) =
      X.complexData.prod (fun a => X.L.complexEmbedding (w a)) (fun a => X.L.complexEmbedding (w' a)) i :=
    fun w w' i => by kernel_exact ComplexRecordData.emb_prod X.complexData X.L X.f X.conj X.hf w w' i
  have hsumC : (fun a => X.L.complexEmbedding ((∑ c, z c) a)) = X.complexData.unit := by
    funext a
    rw [Finset.sum_apply, map_sum]
    simp only [hz]
    exact (Finset.sum_apply a Finset.univ (fun c : Fin (Fintype.card (Cd.X (Sum.inl false))) ×
      Fin (Fintype.card (Cd.X (Sum.inl true))) => N.copiedPointPattern R' c.1 c.2)).symm.trans
        (congrFun (N.sum_copiedPointPattern R') a)
  have hsum : (Rb).prod e (∑ c ∈ Finset.univ, z c) = e := by
    funext i
    apply X.L.complexEmbedding.injective
    exact (hep e _ i).trans ((congrArg (fun w => X.complexData.prod (fun a => X.L.complexEmbedding (e a)) w i)
      hsumC).trans (congrFun (ComplexRecordData.prod_unit hlaws _) i))
  obtain ⟨c, -, hc⟩ := RecordDatum.minimalAvail_under_sum (lawsb) hAv hmul he Finset.univ z
    (fun c _ => hzA c) hsum
  refine ⟨c, ?_⟩
  have hzc : (fun a => X.L.complexEmbedding (z c a)) = N.copiedPointPattern R' c.1 c.2 := funext (hz c)
  funext i
  have e1 := hep e (z c) i
  rw [hc] at e1
  exact (congrArg (fun w => X.complexData.prod (fun a => X.L.complexEmbedding (e a)) w i) hzc).symm.trans e1.symm

/-- **A cut of an element below a position by a central element lies below the same position** (Section 15). -/
theorem cellBent_position_cut (hR : MatOverL X.L R'.ι)
    (hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range)
    {e c : (Rb).Reg → X.L.K} (hc : (Rb).IsCentral c)
    (cs : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
    (hcs : X.complexData.prod (fun a => X.L.complexEmbedding (e a)) (N.copiedPointPattern R' cs.1 cs.2) =
      fun a => X.L.complexEmbedding (e a)) :
    X.complexData.prod (fun a => X.L.complexEmbedding ((Rb).prod e c a)) (N.copiedPointPattern R' cs.1 cs.2) =
      fun a => X.L.complexEmbedding ((Rb).prod e c a) := by
  obtain ⟨z, hz⟩ := RNatCell.cellBent_twistedCopiedPin_overL Y N R' X E hR hE cs
  have hez0 := RNatCell.bendWire_position_of N R' X E cs.1 cs.2 e hcs z hz
  have hez : (Rb).prod e z = e := by kernel_exact hez0
  have hdz : (Rb).prod ((Rb).prod e c) z = (Rb).prod e c :=
    calc (Rb).prod ((Rb).prod e c) z = (Rb).prod e ((Rb).prod c z) := (Rb).prod_assoc (lawsb) e c z
      _ = (Rb).prod e ((Rb).prod z c) := congrArg ((Rb).prod e) (RecordDatum.prod_comm_of_central hc z)
      _ = (Rb).prod ((Rb).prod e z) c := ((Rb).prod_assoc (lawsb) e z c).symm
      _ = (Rb).prod e c := congrArg (fun w => (Rb).prod w c) hez
  have hep : ∀ (w w' : (Rb).Reg → X.L.K) (i : (Rb).Reg), X.L.complexEmbedding ((Rb).prod w w' i) =
      X.complexData.prod (fun a => X.L.complexEmbedding (w a)) (fun a => X.L.complexEmbedding (w' a)) i :=
    fun w w' i => by kernel_exact ComplexRecordData.emb_prod X.complexData X.L X.f X.conj X.hf w w' i
  have hzc : (fun a => X.L.complexEmbedding (z a)) = N.copiedPointPattern R' cs.1 cs.2 := funext hz
  funext i
  have e1 := hep ((Rb).prod e c) z i
  rw [hdz] at e1
  exact (congrArg (fun w => X.complexData.prod (fun a => X.L.complexEmbedding ((Rb).prod e c a)) w i)
    hzc).symm.trans e1.symm

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
