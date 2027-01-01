module

public import SymPlGH.Even.Direct.DenNormSlots
public import SymPlGH.Even.Direct.Cut.CutSlotsFree

/-!
# The slots of the split merged values at the keys without rails

Lemmas 14.22, 14.23 and 14.37: at a key whose pieces carry no rail, the merged value of the positions with
sharing has the slots of the value of the instrumented elimination (`CutGraph.mergedSlotData_railFree`), and its split
by the kind of its word node keeps them (`slotDataM_normAt`). So the slot premise of `den_resetVal_key` holds at these
keys, the replay value read at the leaves with the frames at `1` (`slotDataM_replay_normAt_railFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section KeyRoute

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

variable {RT : RecordDatum L} {H : Type} [Group H] {TL : LiftedLetters RT R.letters H}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = R.readerCount a}
  {τ' : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act R.readerCount hreaders τ')

include T in
/-- **At a key without rails the replay value has the slots of the split merged value**
(Lemmas 14.22, 14.23 and 14.37) at
the typed datum, its members read at the shared group words: the merged value has the slots of the replay value
(`mergedSlotData_railFree`), and its split keeps them, at a read cup or read cap when the rebuilt value reads the same
decorated letters with values. -/
theorem slotDataM_replay_normAt_railFree
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (hkeys : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
        Prod.fst =
      (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map Prod.fst)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {origT : ℕ → List (KeyPiece R)} {off : ℕ} {σ : DecoSel R AccTerm}
    (horig : origT off = (((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.lookup off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p)).getD [])
    (hσ : (decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some σ)
    (hrf : (origT off).any (pieceHasRail (compactProg
          (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
            rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) = false)
    (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (k : ℕ)
    (hp : PathTerm (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
      (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
        tsrc p TP ss rd).members.1 leaf) rail
      (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
        tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origT off))
    (hcc : k = 1 ∨ k = 2 →
      PathTerm (normAt (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
          rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)).len k
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
          (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).members.1 leaf) rail
          (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origT off)) ∧
      (expandM (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
        (normAt (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
          rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)).len k
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
          (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).members.1 leaf) rail
          (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origT off))).map
          (letterValue (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
            rail listOne tsrc p TP ss rd).members.1 leaf)) =
      (expandM (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
          (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).members.1 leaf) rail
          (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origT off)).map
          (letterValue (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
            rail listOne tsrc p TP ss rd).members.1 leaf))) :
    CutGraph.slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
        coreOf rail listOne tsrc p TP ss rd).members.1 leaf) ((termDeco NT listOne tsrc rail p).prog p)
        ((((decoFinalW X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
          off).getD (.lit [])).map (AccTerm.eval leaf (fun _ => 1))) =
      CutGraph.slotDataM hτ (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
        coreOf rail listOne tsrc p TP ss rd).members.1 leaf)
        (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
          p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
        (normAt (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
          rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)).len k
        (mergedOracle (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))
          (groupWordValue (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).members.1 leaf) rail
          (compactTurns (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
            tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p).length) origT off)) := by
  rw [(slotDataM_normAt hτ _ _ k hp hcc).2, hσ, Option.getD_some]
  exact (mergedSlotData_railFree X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hτ hB hC hE hF hRl hpr hseg hstart hoff hkeys TP hss hrd horig hσ hrf leaf).symm

end KeyRoute

end CutGraph

end SymPlGH.Record.Direct
