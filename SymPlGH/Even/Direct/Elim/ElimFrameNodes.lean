module

public import SymPlGH.Even.Direct.Elim.ElimFrameDeco
public import SymPlGH.Even.Direct.Elim.ElimAssembly

/-!
# The nodes of a decorated replay in order for the typing at the twists of the frames

Lemmas 13.25 and 14.37, on the elimination of Lemmas 14.23, 14.34 and 14.37.

Every node of a decorated replay is in order for the typing at the twists of the frames (`elimInv_decoNodesM`): a
coupon node by `elimInv_decoCoupon`, its row distinct since the ports of the nodes are, an owner node by hypothesis.
With the start variables of the closure the start readers of their labels at the lift one (`readsAt_routeStart`),
every run of every node and of every cap state is typed at the lifts of its row at the lifts of the elimination
(`portsTypedL_decoNodesL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section DecoNodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (nodeMarks : MacroState → MacroVertex → StartMarks) (rdF : MacroState → ℕ × Bool → List Bool)

/-- **Every node of a decorated replay is in order for the typing at the twists of the frames** Lemmas 13.25 and 14.37:
the ports of the nodes distinct, every coupon vertex not of list one
with a coupon of empty input and output the word of its row, its decorations at its leaving segments the unit and its
starts those of a coupon node with the reads of the labels `qL` keeps and the unit at the read runs of the flags
`rdF`, which keep labels `qL` keeps, every owner node in order. -/
theorem elimInv_decoNodesM {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (wp : CExpr R₀.signature → List ℕ) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)
    (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (p : MacroState) (hP : (compressDeco Dd.progOf Dd.addrOf p).Plain)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false ∧
      ∃ k, NT.occNode l (rowWord (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) v.2) = some k ∧
        R₀.signature.input k = [] ∧
        R₀.signature.output k = (rowWord (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) v.2).map X.letterOf)
    (hpn : ((decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).flatMap Prod.fst).Nodup)
    (hrr : ∀ v ∈ p.1.2.2, ReadRunsRead (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsAt p) (Dd.addrOf p)
      (compressWords Dd.progOf Dd.addrOf p) (readEnd (compressDeco Dd.progOf Dd.addrOf p)) (Dd.entOf p)
      (Dd.readFlags p) (startPieces Dd.progOf Dd.addrOf p) v.2)
    (hpieces : ∀ s ∈ startPieces Dd.progOf Dd.addrOf p,
      ReadCut X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (readLetterOf X Dd.progOf Dd.addrOf p)
        (readEnd (compressDeco Dd.progOf Dd.addrOf p)) s)
    (hslots : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2,
      SlotsAt T X (compressWords Dd.progOf Dd.addrOf p) wp (portAt (Dd.addrOf p) q))
    (hlv : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ∀ s ∈ v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p)),
      s.2.2.1 = true → Dd.memOf p v s = .one)
    (qL : ℕ × ℕ → Bool)
    (hrdF : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ∀ k' i (hk : k' < v.2.length)
      (hi : i < (portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k']).length),
      (rdF p v.2[k']).getD i false = true → (Dd.readFlags p v.2[k']).getD i false = true ∧
        ∀ t, decoWordAt (compressDeco Dd.progOf Dd.addrOf p) ((portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k'])[i]).1
          ((portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k'])[i]).2.1 = [t] → qL t.2.1 = true)
    (hmk : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l →
      nodeMarks p v = (couponMarks (compressDeco Dd.progOf Dd.addrOf p) 1
        (v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p))) ++
          (readsMarks (compressDeco Dd.progOf Dd.addrOf p) (readEnd (compressDeco Dd.progOf Dd.addrOf p)) v.2
            (nVars (nodeExpr NT Tb p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p) v))
            (startPieces Dd.progOf Dd.addrOf p)).filter (fun m => qL m.1), []))
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ b,
      ElimInv T X (compressWords Dd.progOf Dd.addrOf p) wp st tw (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p)
        (Dd.addrOf p) (Dd.entOf p) (Dd.rrOf p)
        (v.2, (substW (AccTerm.shiftFrame b)
          (nodeW X NT Tb Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
            (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF)
            (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
              (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
              (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
              (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
            (nodeCarriedOf X NT Tb Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
              (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
              (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)) p v),
          nodeMarks p v))) :
    ∀ n ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
      ElimInv T X (compressWords Dd.progOf Dd.addrOf p) wp st tw (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p)
        (Dd.addrOf p) (Dd.entOf p) (Dd.rrOf p) n := by
  intro n hn
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFromM _ _ _ _ _ _ _ _ _ _ _ p 0 _ n hn
  rcases hv1 : v.1 with l | r
  · obtain ⟨h1, k, hk, hin, hout⟩ := hcoupon v hv l hv1
    have hnd : v.2.Nodup := (List.nodup_flatMap.1 hpn).1 _ hn
    exact elimInv_decoCoupon X NT Tb Dd hpos transportLabel coreOf rail T wp st tw hmate hdual p hP empty nodeMarks
      v l hv1 h1 k hk hin hnd hout (fun q _ => hseg q) (hrr v hv) (fun s hs _ => hpieces s hs) (hslots v hv)
      (hlv v hv l hv1) rdF qL (hrdF v hv l hv1)
      (by rw [hmk v hv l hv1, nVars_nodeExpr_coupon NT Tb Dd p v l hv1 h1 k hk]) b
  · exact hown v hv r hv1 b

/-- **The compiled state of a decorated replay with the starts `nodeMarks`.** -/
abbrev decoNodesFinal (p : MacroState) : NodeW R₀ × StartMarks :=
  closeNodesM (Dd.progOf p).length (eliminateM (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
    p.1.ribbonNames.length (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))

/-- **The runs typed at the twists of the frames at a decorated replay at the lifts of the elimination**
(Lemmas 13.25, 14.34 and 14.37): at a terminal state, when the frames of the decorations of the leaving
segments are entering runs of smaller rank, the ports of the nodes are distinct, the start readers of the labels of the
compiled state are at the lift one (`routeStart`, its labels distinct) and every node is in order for the typing at the
twists of the frames (`elimInv_decoNodesM`), every run of every initial node and of every cap state of the elimination
is typed at the lifts of its row at the lifts of the elimination. -/
theorem portsTypedL_decoNodesL {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (wp : CExpr R₀.signature → List ℕ) (tw : ℕ → H) (a₀ : ℕ × ℕ → Fin R₀.letters)
    (p : MacroState) (terminal : TerminalState Tb p) (hpass : Dd.SegsPassage_frames p)
    (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (hlab : ((decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).2.1.map Prod.fst).Nodup)
    (hI : ∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
      ElimInv T X (compressWords Dd.progOf Dd.addrOf p) wp
        (routeStart T X (compressWords Dd.progOf Dd.addrOf p)
          (decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).1.1
          (decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).2 a₀) tw
        (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.addrOf p) (Dd.entOf p) (Dd.rrOf p) s)
    (hpn : ((decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).flatMap Prod.fst).Nodup) :
    (∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
        PortsTypedL T X (compressWords Dd.progOf Dd.addrOf p)
          (routeStart T X (compressWords Dd.progOf Dd.addrOf p)
            (decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).1.1
            (decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).2 a₀) tw
          (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.addrOf p)
          (decoTwist X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p)
          (decoLift X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p s.1) (mapSnd Prod.fst s)) ∧
      CapPortsAllL T X (compressWords Dd.progOf Dd.addrOf p)
        (routeStart T X (compressWords Dd.progOf Dd.addrOf p)
          (decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).1.1
          (decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p).2 a₀) tw
        (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p) (Dd.entOf p)
        (decoTwist X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T p) p.1.ribbonNames.length
        (decoNodesW X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p) :=
  portsTypedL_decoNodes X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T wp _ tw p terminal hpass hmate hseg
    empty hI hpn (readsAt_routeStart T X (compressWords Dd.progOf Dd.addrOf p) _ _ a₀ hlab)

end DecoNodes

end SymPlGH.Record.Direct
