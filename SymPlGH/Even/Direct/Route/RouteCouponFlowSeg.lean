module

public import SymPlGH.Even.Direct.Lifted.LiftedCouponFlow
public import SymPlGH.Even.Direct.Route.RouteAgreeL
public import SymPlGH.Even.Direct.Route.RouteOwnerSidesH
public import SymPlGH.Even.Direct.Lifted.LiftedRouteCompatTD
public import SymPlGH.Even.Direct.Route.RouteDecoReads
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The coupon nodes of the route read the slots of their rows at their lifts

Lemma 14.34, read at the typed datum at the lifts (Lemma 14.24).

A typed segment list stays typed when its members are replaced by members of the same values (`segsTyped_of_map_eq`). A
coupon node of the respelled terminal state of the route, at the lift of its row in the elimination, has its ports typed
from their left lifts at its members read off the decorations: its node is an initial node of the elimination at its
frame base (`mem_nodesFromM_at`), typed at the lifts of its row (`portsTypedL_routeNodes`) with its members reading only
its variables (`elimInv_routeNodes`), and the members read off the decorations at the reset flags have the values of the
unit members of a coupon (`routeNodePorts_eval`). So it reads the slots of its row and its read layers there
(`routeCoupon_flow`, the premise `hcoupon` of `compatZ_routeS`, from `couponFlowL_td`). Its output letters are
unsummed (`routeCoupon_unsummed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Congr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **A typed segment list stays typed at members of the same values.** -/
theorem segsTyped_of_map_eq (ev ev' : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    ∀ (l0 : H) (segs : List (ℕ × Bool × Bool × ℕ)) (ms ms' : List AccTerm), ms.map ev = ms'.map ev' →
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 segs ms →
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev' l0 segs ms'
  | _, [], _, _, _, _ => trivial
  | _, _ :: _, [], ms', h, _ => by
      cases ms' with
      | nil => trivial
      | cons _ _ => simp at h
  | _, _ :: _, _ :: _, [], h, _ => by simp at h
  | l0, s :: segs, m :: ms, m' :: ms', h, hS => by
      simp only [List.map_cons, List.cons.injEq] at h
      exact ⟨h.1 ▸ hS.1, segsTyped_of_map_eq ev ev' _ segs ms ms' h.2 hS.2⟩

end Congr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (TL : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (outP : CExpr (routeRd X).signature → H)
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (sm : Fin (routeRd X).letters → Bool)
variable [RT.PrincipalReaders]

open scoped Notation.𝔭 Notation.𝔇 Notation.𝓷𝓽 Notation.𝒲 Notation.calP Notation.𝓢 Notation.𝓐 Notation.𝓔₀ Notation.𝓁
  Notation.«𝑒» Notation.«𝑠» Notation.𝒦 Notation.𝓈𝓉_2 Notation.𝓡_2 Notation.𝒜_2 Notation.𝒱 Notation.𝒞 Notation.𝓅𝓁
  Notation.𝒯𝒱 Notation.𝔩_3

include hr in
/-- **The coupon nodes of the route read the slots of their rows and their read layers at their
lifts** (Lemmas 14.24 and 14.34; the premise `hcoupon` of `compatZ_routeS`): at the twists of the frames
of the route and the start readers of its compiled state, at lifted letters whose dual letters permute by the inverse
and keep their sorts and on which the rails and the currents do not move the lifts, when the cups of the owners close
words off the rails, the coupons write their output letters at their lengths and the outputs of the coupon nodes are
unsummed. -/
theorem routeCoupon_flow {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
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
    (hout : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    (hletters : RunLettersL TL (routeEx X) 𝒲 𝒫 𝓡 outP 𝓅𝓁 ((routeDeco X p).segsOf 𝔭) 𝓐)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hsm : ∀ v ∈ (𝔭).1.2.2, ∀ l k, v.1 = .inl l → (𝓷𝓽).occNode l (rowWord 𝒲 (𝓐) v.2) = some k →
      ∀ a ∈ (routeRd X).signature.output k, sm a = false) :
    ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀ l,
      v.1 = .inl l → (𝓷𝓽).listOne l = false ∧
      ∃ k, (𝓷𝓽).occNode l (rowWord 𝒲 (𝓐) v.2) = some k ∧ (routeRd X).signature.input k = [] ∧
        (routeRd X).signature.output k = (rowWord 𝒲 (𝓐) v.2).map (routeEx X).letterOf ∧ 𝒦 k = false ∧
        (∀ ρ g (τ : TSel (routeRd X).readerCount), TSel.letters τ = (routeRd X).signature.input k →
          (couponOutL ρ k g τ).length = ((routeRd X).signature.output k).length) ∧
        (∀ a ∈ (routeRd X).signature.output k, sm a = false) ∧
        ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 →
          (AdmShift 𝓡 𝒜 b) ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) leaf fr →
          𝒱 ρ leaf (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y →
          (∀ e ∈ carriedAt 𝒫 1 (v.2.flatMap (portSegsAt (𝓢) (𝓐)))
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).flatten ++
              readsCarried 𝒫 (portSegsAt (𝓢) (𝓐)) 𝒲 𝓁 𝑒 𝓔₀ (𝓐) v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) 𝑠 (occExpr k),
            𝒞 ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) →
          ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
            y = (yk :: yo) ++ (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y ∧
            SlotsOf (ls := (routeRd X).signature.output k) yo
              (rowDenL 𝓡 𝒫 outP (𝓐) 𝓅𝓁 (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)) ∧
            ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) ((routeRd X).signature.output k)
                (rowDenL 𝓡 𝒫 outP (𝓐) 𝓅𝓁 (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                  (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)) := by
  intro b v hv hNB l hl
  obtain ⟨hL1, k, hk, hin, houtk, hcar⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
  refine ⟨hL1, k, hk, hin, houtk, hcar, fun ρ g τ' hτ' => ?_, hsm v hv l k hl hk, ?_⟩
  · have h := congrArg List.length (couponLettersL ρ k g τ' hτ')
    simpa [TSel.letters] using h
  intro ρ leaf fr y hρ hA hR hC
  subst hρ
  obtain ⟨fr0, hA0, rfl⟩ := hA
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  -- the node of the vertex among the instrumented nodes, at its frame base
  obtain ⟨i, hi, hvi, hb0⟩ := hNB
  obtain ⟨b', hb'⟩ : ∃ b', b' = nodeFrameBase (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt
      (routeDeco X p).memOf (routeDecoFlags X p)) (respellState p) 0 (respellState p).1.2.2 i := ⟨_, rfl⟩
  have hbase : b' = b :=
    (hb'.trans (nodeFrameBase_nodePortsDeco (routeDeco X p) _ (decoRd (routeTableSide X).NT (routeDeco X p)) _ _ _
      _)).trans hb0.symm
  have hmemS : (v.2, (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v),
      routeDecoNodeMarks X p (respellState p) v)) ∈ routeDecoNodes X hpos p := by
    rw [hb']
    exact mem_nodesFromM_at _ _ _ _ _ _ _ _ _ _ _ (respellState p) 0 _ i hi v hvi
  -- the ports of the node are typed at the lifts of its row, its members reading only its variables
  have hown := elimInv_routeOwners X hT hprobes typed hlabels hLC hshp hcups hpos TL 𝓈𝓉 (fun h => (pv h).right)
    hmate hdual hσ hstrand hcur
  have hPL := (portsTypedL_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL (routeTurnCoords X p)
    (fun h => (pv h).right) a₀ hmate hdual (routeDeco_slotsAt X hT hprobes TL)
    (routeTypingMarks_fst_nodup X hT hprobes typed hlabels hLC hshp _ _ _) hown).1 _ hmemS
  have hmv := (elimInv_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL (routeTurnCoords X p) 𝓈𝓉
    (fun h => (pv h).right) hmate hdual (routeDecoNodes_portsNodup X hT hprobes hpos)
    (routeDeco_slotsAt X hT hprobes TL) hown _ hmemS).2
  -- the lift of the row is the lift of the elimination
  have hNW := routeNodes_typingFlags X hT hprobes typed hlabels hLC hpos
  have hlift : 𝔩 = routeDecoLift X TL hpos p := by
    show _ = elimLift TL (routeEx X) _ _ _ _ _ _ ((routeDecoNodes X hpos p).map (mapSnd Prod.fst))
    rw [hNW]
    rfl
  rw [hlift] at hA0 hR hC ⊢
  -- the expression of the node
  have hx : (routeDecoNodeW X hpos p v).1 = withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k) := by
    show nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) 𝔭 v = _
    delta nodeExprReadsC
    erw [nodeExprC_coupon (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf 𝔭 v l k hl hL1 hk]
    rfl
  have hA1 : AdmTD hτ outP (routeDecoTwist X TL hpos p) (routeDecoLift X TL hpos p v.2)
      (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).1 leaf fr0 := by
    show AdmTD hτ outP _ _ (routeDecoNodeW X hpos p v).1 leaf fr0
    rw [hx]
    exact hA0
  have hseg := segsTyped_of_portsTypedL (tl := tl) (loT := loT) (D₀ := D₀) (untyped := untyped) (hcount := hcount)
    (κ := κ) (routeEx X) rfl hout 𝓐 𝓢 hPL hmv hA1
  -- the members of the node have the values of the unit members of the coupon
  have hvals : ((substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).2.1).map
      (List.map (AccTerm.eval leaf fr0)) =
      (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).map (List.map (AccTerm.eval leaf fun j => fr0 (j + b))) := by
    have e1 : (fun ms : List AccTerm => (ms.map (AccTerm.shiftFrame b')).map (AccTerm.eval leaf fr0)) =
        fun ms => ms.map (AccTerm.eval leaf fun j => fr0 (j + b)) := by
      funext ms
      rw [List.map_map]
      exact List.map_congr_left fun a _ => by rw [Function.comp_apply, AccTerm.eval_shiftFrame, hbase]
    have e2 := routeNodePorts_eval X hT hprobes typed hlabels v hv _ leaf (fun j => fr0 (j + b))
    simp only [nodePortsOf, hl] at e2
    show ((nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p)
      (respellState p) v).map (List.map (AccTerm.shiftFrame b'))).map (List.map (AccTerm.eval leaf fr0)) = _
    rw [List.map_map, show (List.map (AccTerm.eval leaf fr0) ∘ List.map (AccTerm.shiftFrame b')) =
      fun ms : List AccTerm => (ms.map (AccTerm.shiftFrame b')).map (AccTerm.eval leaf fr0) from rfl, e1,
      nodePortsDeco_routeFlags_reset X hT hprobes typed hlabels hLC hv]
    exact e2.symm
  refine couponFlowL_td TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ 𝓈𝓉 code hr I (routeEx X) hout 𝓐
    𝓢 (decoRd 𝓷𝓽 𝔇 𝔭) v.2 𝑠 𝓁 𝑒 𝓔₀ k hin houtk ?_ ?_ (fun st hst _ => routeDeco_readCuts X hT hprobes st hst) sm
    (hsm v hv l k hl hk)
    (routeDecoLift X TL hpos p v.2) leaf (fun j => fr0 (j + b)) y ?_ ?_ hR hC
  · -- the ports of the node occur once
    exact (List.nodup_flatMap.mp (ports_nodup_of_opposite _ hT'.wellFormed hT'.opposite)).1 v hv
  · -- the start pieces occur once
    exact ((startPieces_readLabels_nodup _ _ (respellState p) hT'.history.nodup).of_map _).filter _
  · intro q hq lam ms hms
    have h := hletters lam q (ms.map (AccTerm.eval leaf fun j => fr0 (j + b)))
      (by rw [List.length_map, ReplayDeco.segsOf_eq, ← hms]; simp [segPairs, length_portSegsAt])
    rw [show (routeDeco X p).segsOf (respellState p) = fun e => segPairs (𝓢 (𝓐 e)) from rfl,
      runSel_eq_segSel] at h
    rw [segSel_map]
    exact h
  · intro kk q ms hq hms
    have hl2 : (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).2.1.length =
        (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).length := by
      simpa using congrArg List.length hvals
    have hkk : kk < (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).length :=
      (List.getElem?_eq_some_iff.mp hms).1
    have hms' : (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).2.1[kk]? =
        some ((substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).2.1[kk]'(hl2 ▸ hkk)) :=
      List.getElem?_eq_getElem _
    refine segsTyped_of_map_eq TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ 𝓈𝓉 _ _ _ _ _ _ ?_
      (hseg kk q _ hq hms')
    have e := congrArg (fun l => l[kk]?) hvals
    simp only [List.getElem?_map, hms', hms, Option.map_some, Option.some.injEq] at e
    exact e

/-- **The outputs of the coupon nodes of the route are unsummed** (Lemma 14.34): the output of a coupon node is the word
of its row, its ports read letters of old names (`routeDeco_portsOld`), and the letters of old names are not rail
letters (`routeSm_of_readL`). -/
theorem routeCoupon_unsummed {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (𝔭).1.2.2, ∀ l k, v.1 = .inl l → (𝓷𝓽).occNode l (rowWord 𝒲 (𝓐) v.2) = some k →
      ∀ a ∈ (routeRd X).signature.output k, RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false := by
  intro v hv l k hl hk a ha
  obtain ⟨-, k', hk', -, houtk, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
  rw [hk] at hk'
  obtain rfl := Option.some.inj hk'
  rw [houtk] at ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
  exact routeSm_of_readL X (routeReadL_lo X (routeDeco_portsOld X hT hprobes v hv q hq x hxq))

end Route

end SymPlGH.Record.Direct
