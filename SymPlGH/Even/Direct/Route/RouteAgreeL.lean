module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveCaps
public import SymPlGH.Even.Direct.Route.RouteFinalFlags
public import SymPlGH.Even.Direct.Route.RouteOwnerWrap
public import SymPlGH.Even.Direct.Route.RouteCarriedCover
public import SymPlGH.Even.Direct.Route.RouteTypingNodup
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The paired runs agree at the caps of the lifted elimination of the route

Lemmas 14.23 and 14.34, read at the lifts of Lemmas 14.24 and 14.37.

The instrumented nodes of the respelled state of the route at its reset flags are its nodes at its typing flags
(`routeNodes_typingFlags`, from `stateNodesW_congr_ports` and `nodePortsDeco_routeFlags_reset`). They are ranked with
their read runs listed (`routeNodes_uInv`), their members read only their variables and their cap states are typed at
the lifts of the elimination (`elimInv_routeNodes`, `portsTypedL_routeNodes`), and the twists of the frames of the
route solve the equations of the frames of the elimination, each read at the leaves of its step
(`elimFrameTwistV_solves`). So the paired runs agree at every cap of the elimination at the twists of the frames of the
route, and the read entries hold there (`agreeLiveL_route`, from `agreeAllL_td` and `liveAllL_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open scoped Notation.𝓷𝓽 Notation.𝒯 Notation.𝔇 Notation.𝔭 Notation.𝒯𝒱
set_option hygiene false in
local notation "𝒮𝒩" => stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X p) 𝒯𝒱 (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)

/-- **The instrumented nodes of the route at its reset flags are its nodes at its typing flags** (Lemma 14.34): the
members of the runs agree on the entering runs, where the two flags agree, and on the other runs. -/
theorem routeNodes_typingFlags {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    (routeDecoNodes X hpos p).map (mapSnd Prod.fst) = 𝒮𝒩 := by
  refine (decoNodesM_map (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos _ _ _ _ _
    (respellState p)).trans ?_
  exact stateNodesW_congr_ports (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
    (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
    (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf
      ((routeDeco X p).resetFlags (routeTableSide X).NT)) _ _ (respellState p)
    fun v hv => nodePortsDeco_routeFlags_reset X hT hprobes typed hlabels hLC hv

/-- **The instrumented nodes of the route are ranked with their read runs listed** (Lemma 14.34), at its
reset flags. -/
theorem routeNodes_uInv {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    UInv ((routeDeco X p).prog (respellState p)) ((routeDeco X p).segsOf (respellState p))
      ((routeDeco X p).entOf (respellState p)) (decoRd (routeTableSide X).NT (routeDeco X p) (respellState p))
      (rankFrom (runCount (decoNodePorts (routeTableSide X).NT (routeDeco X p)) (respellState p))
        (fun v j => (runRanks ((routeDeco X p).rrOf (respellState p)) ((routeDeco X p).segsOf (respellState p))
          v.2).getD j 0) 0 (respellState p).1.2.2)
      ((routeDeco X p).rrOf (respellState p)) 𝒮𝒩 := by
  set Dd := routeDeco X p with hDd
  set p' := respellState p with hp'
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have lens : ∀ v ∈ p'.1.2.2, List.Forall₂ (fun q ms => ms.length = (Dd.segsOf p' q.1).length) v.2
      (decoNodePorts (routeTableSide X).NT Dd p' v) := fun v _ => by
    have h := forall₂_enterFrames (portSegsAt (Dd.segsAt p') (Dd.addrOf p')) (decoRd (routeTableSide X).NT Dd p') 0
      v.2 _ (forall₂_runsDeco (Dd.segsAt p') (Dd.addrOf p') (Dd.memOf p' v) v.2)
    refine h.imp fun {q ms} hq => ?_
    rw [hq]
    show (Dd.portSegs p' q).length = _
    rw [Dd.length_portSegs]
    simp [ReplayDeco.segsOf, segPairs]
  have hrank := nodes_rank_deco Dd.addrOf Dd.segsAt Dd.memOf (decoRd (routeTableSide X).NT Dd) Dd.segsOf Dd.entOf
    Dd.rrOf p' (fun _ => rfl) (fun _ => rfl) hL.passage
  refine ⟨nInv_stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf
    Dd.raOf (decoCapOf (routeTableSide X).NT Dd) _ _ _ (Dd.entOf p') (decoRd (routeTableSide X).NT Dd p')
    (Dd.rrOf p') (Dd.segsOf p') p' lens hrank, fun n hn => ?_⟩
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFrom (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf
    Dd.addrOf Dd.raOf (decoCapOf (routeTableSide X).NT Dd) _ _ _ p' 0 p'.1.2.2 n hn
  refine ⟨?_, readsListed_shiftFrame (s := (_, _)) _ _ _ _ b ?_⟩
  · show List.Forall₂ _ v.2 ((decoNodePorts (routeTableSide X).NT Dd p' v).map
      (List.map (AccTerm.shiftFrame b)))
    exact List.forall₂_map_right_iff.mpr ((lens v hv).imp fun {q ms} h => by rw [List.length_map]; exact h)
  · have hlenOf : ∀ v ∈ p'.1.2.2, List.Forall₂
        (fun q m => m.length = (portSegsAt (Dd.segsAt p') (Dd.addrOf p') q).length) v.2
        (nodePortsOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (Dd.resetFlags (routeTableSide X).NT) p' v) := by
      intro v hv
      rcases hv1 : v.1 with l | recipe
      · simp only [nodePortsOf, hv1]
        exact forall₂_couponMembers (Dd.segsAt p') (Dd.addrOf p') (Dd.resetFlags (routeTableSide X).NT p') v.2
      · simp only [nodePortsOf, hv1]
        obtain ⟨hW, hsrc, htgt⟩ := hL.owners v hv recipe hv1
        exact forall₂_ownerMembers (routeTableSide X).NT (Dd.words p') (Dd.raOf p') (Dd.cutsAt p') (Dd.segsAt p')
          (cwDecoOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p' v)
          (cvDecoOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p' v)
          (fun _ _ _ _ _ => none) (routeRail X) (Dd.prog p') (routeEx X) (routeCarry X) (fun _ _ _ _ _ _ => True)
          (Dd.addrOf p') (Dd.resetFlags (routeTableSide X).NT p') recipe v.2 hW
          (atomsOK_deco (routeTableSide X).NT (Dd.words p') (Dd.raOf p') (Dd.cutsAt p') (Dd.segsAt p')
            (Dd.memOf p' v) _ _ (fun _ _ _ _ _ => none) _ (routeRail X) (Dd.prog p') _ _ recipe 0 0 [] hW
            (creatorsAt_decoOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p' v
              recipe hv1)
            (hL.threadIn v hv recipe hv1) (tablesDeco_true _ _ _ _ _ recipe) (hL.dual v hv recipe hv1))
          hsrc htgt
    exact nodes_readsListed (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf
      Dd.raOf Dd.cutsAt Dd.segsAt (cwDecoOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
        Dd.memOf) (cvDecoOf (routeTableSide X).NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) Dd.memOf
      (Dd.resetFlags (routeTableSide X).NT) Dd.segsOf Dd.entOf p' (fun _ => rfl) (fun _ => rfl)
      (Dd.decoReadRuns_reset (routeTableSide X).NT p' hL.readRuns)
      (fun v hv => (hlenOf v hv).imp fun {q m} h => by
        rw [h]
        simp [ReplayDeco.segsOf, segPairs, length_portSegsAt]) v hv _ _

variable {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (TL : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H)
  (outP : CExpr (routeRd X).signature → H)
variable [RT.PrincipalReaders]

open scoped Notation.𝓈𝓉_2 Notation.𝓡_2

/-- **The paired runs agree and the read entries hold at the caps of the lifted elimination of the route**
(Lemmas 14.23, 14.24, 14.34 and 14.37): at the twists of the frames of the route,
the start readers of its compiled state and the typed datum, at lifted letters whose dual letters permute by the
inverse and keep their sorts and on which the rails and the currents do not move the lifts, when the cups of the
owners close words off the rails. -/
theorem agreeLiveL_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → TL.σ j = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand s, b)) = 1)
    (hcur : ∀ M, (routeTyping X).cur M → TL.σ ((routeEx X).letterOf (M, false)) = 1)
    (I : TDInputs TL (routeEx X).letterOf tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ 𝓈𝓉)
    (hDL : (𝓡).DualLaw) (d : ℕ)
    (hout : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    (hPL : PortLiftsL ((routeDeco X p).prog (respellState p)) 𝓡 outP
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP ((routeDeco X p).addrOf (respellState p)) q) lam : H))
      ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).addrOf (respellState p))) :
    AgreeAllL TL outP (routeEx X) ((routeDeco X p).words (respellState p)) ((routeDeco X p).prog (respellState p)) 𝓡
        (AdmTD hτ outP (routeDecoTwist X TL hpos p))
        (fun (lam : H) (q : ℕ × Bool) =>
          (permLift (portPermL outP ((routeDeco X p).addrOf (respellState p)) q) lam : H))
        ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).progOf (respellState p)).length
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
        (fun _ t g => (tdCl TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount
          ((routeDeco X p).prog (respellState p)) κ t g : H))
        (decoRd (routeTableSide X).NT (routeDeco X p) (respellState p)) (respellState p).1.ribbonNames.length 𝒮𝒩 ∧
      LiveAllL TL outP (routeEx X) ((routeDeco X p).words (respellState p)) ((routeDeco X p).prog (respellState p)) 𝓡
        (AdmTD hτ outP (routeDecoTwist X TL hpos p))
        (fun (lam : H) (q : ℕ × Bool) =>
          (permLift (portPermL outP ((routeDeco X p).addrOf (respellState p)) q) lam : H))
        ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).progOf (respellState p)).length
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
        (VarCarriedL (d := d) outP (SlotAtTD TL (routeEx X).letterOf hτ pv D₀ ((routeDeco X p).prog (respellState p))
          𝓈𝓉 d))
        (respellState p).1.ribbonNames.length 𝒮𝒩 := by
  set Dd := routeDeco X p with hDd
  set p' := respellState p with hp'
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hNW := routeNodes_typingFlags X hT hprobes typed hlabels hLC hpos
  have hown := elimInv_routeOwners X hT hprobes typed hlabels hLC hshp hcups hpos TL 𝓈𝓉 (fun h => (pv h).right)
    hmate hdual hσ hstrand hcur
  have hPA := (portsTypedL_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL (routeTurnCoords X p)
    (fun h => (pv h).right) a₀ hmate hdual (routeDeco_slotsAt X hT hprobes TL)
    (routeTypingMarks_fst_nodup X hT hprobes typed hlabels hLC hshp _ _ _) hown).2
  have hEI := elimInv_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL (routeTurnCoords X p) 𝓈𝓉
    (fun h => (pv h).right) hmate hdual (routeDecoNodes_portsNodup X hT hprobes hpos)
    (routeDeco_slotsAt X hT hprobes TL) hown
  have hmv : ∀ n ∈ 𝒮𝒩, MemVarsIn n := by
    intro n hn
    rw [← hNW] at hn
    obtain ⟨n', hn', rfl⟩ := List.mem_map.mp hn
    exact (hEI n' hn').2
  have hNI := nInv_decoNodesM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) p' hL.passage
  have hsol : ∀ q ∈ elimFrameEqsV (Dd.segsOf p') (Dd.progOf p').length (Dd.addrOf p') (Dd.entOf p')
      (elimLeaf TL (routeEx X) (Dd.words p') (Dd.segsOf p') (Dd.progOf p').length (Dd.addrOf p') (Dd.entOf p'))
      p'.1.ribbonNames.length 𝒮𝒩,
      routeDecoTwist X TL hpos p q.1 = q.2.1.eval q.2.2 (routeDecoTwist X TL hpos p) := by
    erw [← hNW]
    exact elimFrameTwistV_solves (Dd.entOf p') (routeDecoFlags X p p') (decoRankOf Dd (routeDecoFlags X p) p')
      (Dd.rrOf p') (Dd.segsOf p') (Dd.progOf p').length (Dd.addrOf p') (Dd.entOf_dual p') (Dd.rrOf_dual p')
      (Dd.length_entOf p') (H := H) (elimLeaf TL (routeEx X) (Dd.words p') (Dd.segsOf p') (Dd.progOf p').length
        (Dd.addrOf p') (Dd.entOf p')) p'.1.ribbonNames.length _ hNI _
      (fun j hj => lt_framesRankBound (Dd.entOf p') (decoRankOf Dd (routeDecoFlags X p) p') hj)
  rw [hNW] at hPA
  have hu := routeNodes_uInv X hT hprobes typed hlabels hLC hpos
  exact ⟨agreeAllL_td TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount (Dd.prog p') κ 𝓈𝓉 (routeEx X)
      (Dd.words p') outP (Dd.segsOf p') (Dd.progOf p').length (Dd.addrOf p') (Dd.entOf p')
      (routeDecoTwist X TL hpos p) _ _ (Dd.rrOf p') I rfl hout hPL (Dd.entOf_dual p') (Dd.rrOf_dual p')
      (Dd.length_entOf p') _ _ hu hmv hPA (fun q hq => (hsol q hq)),
    liveAllL_td TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount (Dd.prog p') κ 𝓈𝓉 (routeEx X)
      (Dd.words p') outP (Dd.segsOf p') (Dd.progOf p').length (Dd.addrOf p') (Dd.entOf p')
      (routeDecoTwist X TL hpos p) _ _ (Dd.rrOf p') I hDL d rfl hout hPL (Dd.entOf_dual p') (Dd.rrOf_dual p')
      (Dd.length_entOf p') _ _ hu hmv hPA (fun q hq => (hsol q hq))⟩

end Route

end SymPlGH.Record.Direct
