module

public import SymPlGH.Evaluation.Odd.Record.PinCodePassHostWord
public import SymPlGH.Evaluation.Odd.Record.PinSlotHostMoves

/-!
# The moves of the images of the old points through the host word are adjoint blocks (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

An old code passes the carrier of the pair word of a fused letter over the family of the old and the new codes as
the old carrier of the pair word (`frobPairCarrier_pass_inl`). So the moves of the images of the
points of an old code through the wire pair are the adjoint blocks of its passage through the pair word
(`ResolvedChargedData.wirePairMoves_inl`), and through the host word of four wire pairs the adjoint blocks of its
passage through the eight letters (`ResolvedChargedData.hostPairMoves_inl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

/-- **An old code passes the carrier of the pair word of a fused letter over the family of the old and the new codes
as the old carrier of the pair word.** -/
theorem frobPairCarrier_pass_inl (j : Fin 2) (o : Bool) :
    (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o) =
      listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period j) := by
  have h₁ := ((openedNewCodes Dt L).chargedSel_pass_inl _ (Charged.isKeptD_pairDeg period (decide (j = 1))) o).trans
    (chargedSel_toFrob_pass period S.V S.W _ o)
  have h₂ := ((openedNewCodes Dt L).chargedSel_pass_inl _ (Charged.isKeptD_pairDegV period (decide (j = 1))) o).trans
    (chargedSel_toFrob_pass period S.V S.W _ o)
  rw [FrobCodeFamily.Carrier.tensor_pass, FrobCodeFamily.Carrier.tensor_pass, h₁, h₂]
  rfl

section Resolved

variable {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k)
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame
    (R.carrierLetters (frobChargedCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W')) letterSort lrd)
  (E : X.ExtendedReaders)

namespace ResolvedChargedData

/-- **The moves of the images of the points of an old code through the wire pair are the adjoint blocks of its
passage through the pair word** of the fused letter of the left shore. -/
theorem wirePairMoves_inl (o : Bool) (h z : S.outer.X o) :
    X.wirePairMoves R E (Sum.inl o) h z =
      (passageBlock (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0)) z h)ᴴ := by
  have e : passageBlock ((X.frobLetterCarrier R E 0).pass (Sum.inl o)) z h =
      (passageBlock (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0))
        z h).submatrix (X.fusedCoord E 0) (X.fusedCoord E 0) :=
    congrArg (fun M => M.submatrix (X.fusedCoord E 0) (X.fusedCoord E 0))
      (congrArg (fun A => passageBlock A z h) (frobPairCarrier_pass_inl Dt L 0 o))
  unfold wirePairMoves
  simp only []
  rw [e]
  refine (matching_conj (L := X.L) (X.fusedWireEquiv E) _).trans ?_
  ext x x'
  change star (passageBlock (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0))
      z h (X.fusedCoord E 0 ((X.fusedCoord E 0).symm x')) (X.fusedCoord E 0 ((X.fusedCoord E 0).symm x))) =
    star (passageBlock (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0)) z h x' x)
  exact congrArg star (congrArg₂ (fun u v => passageBlock
    (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0)) z h u v)
    ((X.fusedCoord E 0).apply_symm_apply x') ((X.fusedCoord E 0).apply_symm_apply x))

set_option maxHeartbeats 400000 in
/-- **The moves of the images of the points of an old code through the host word of four wire pairs are the adjoint
blocks of its passage through the four pair words** (Lemmas 15.17 and 13.19). -/
theorem hostPairMoves_inl (o : Bool) (h z : S.outer.X o) :
    X.hostPairMoves R E (Sum.inl o) h z =
      (passageBlock (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0 ++
        (chargedPair period 0 ++ (chargedPair period 0 ++ chargedPair period 0)))) z h)ᴴ := by
  have hMp : X.wirePairMoves R E (Sum.inl o) = fun h z =>
      (passageBlock (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0)) z h)ᴴ :=
    funext fun h => funext fun z => X.wirePairMoves_inl Dt L R E o h z
  have h1 := (congrArg₂ (X.bendWireDatum E false).movesAppend hMp hMp).trans
    (RecordDatum.movesAppend_adjBlocks (X.bendWireDatum E false) (u := [RecordDatum.wireDual, RecordDatum.wire])
      (w := [RecordDatum.wireDual, RecordDatum.wire])
      (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0))
      (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0)))
  have h2 := (congrArg₂ (X.bendWireDatum E false).movesAppend hMp h1).trans
    (RecordDatum.movesAppend_adjBlocks (X.bendWireDatum E false) (u := [RecordDatum.wireDual, RecordDatum.wire])
      (w := [RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire])
      (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0)) _)
  have h3 := (congrArg₂ (X.bendWireDatum E false).movesAppend hMp h2).trans
    (RecordDatum.movesAppend_adjBlocks (X.bendWireDatum E false) (u := [RecordDatum.wireDual, RecordDatum.wire])
      (w := [RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
        [RecordDatum.wireDual, RecordDatum.wire]))
      (listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period 0)) _)
  unfold hostPairMoves
  refine (congrFun (congrFun h3 h) z).trans ?_
  rw [listCable_append, listCable_append, listCable_append]
  rfl

end ResolvedChargedData

end Resolved

end SymPlGH.Evaluation.Odd.Record
