module

public import SymPlGH.Even.Direct.Route.RouteTableFlowL
public import SymPlGH.Even.Direct.Lifted.LiftedTableTransportQ
public import SymPlGH.Even.Direct.StateTransportTyped
public import SymPlGH.Even.Direct.Typed.TypedRouteTableLinks
public import SymPlGH.Even.Direct.Route.RouteTDTransportFamily
public import SymPlGH.Even.Direct.Route.RouteTypedLift
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps
public import SymPlGH.Even.Direct.RouteStrip.RouteStripVisit
public import SymPlGH.Even.Direct.Typed.TypedCoreVanish
public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Even.Direct.Lifted.LiftedTDLetters
public import SymPlGH.Even.Direct.TD.TDFrameBridges
public import SymPlGH.Even.Direct.Elim.ElimTypedState
public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The transports of the owners of the route flow at their lifts

Section 14 and Lemmas 14.34 and 14.37, read at the typed datum of the route
(Lemma 14.24: the transports of currents are untwisted).

A transport of an owner of the respelled terminal state of the route takes the travelling word followed by one segment
of the current to one segment of the new current followed by the travelling word; its entry is the transport read of
the current through the word, an old word, and its typed image at a right lift is the transport read relative to the
current of the state at that lift (`typedImage_routeRead`), natural at the old letters. Its value is the segment of the
new current under its member, read by the typed oracle at the lift of its reader, the left lift of the target, where
the target reads it too (`den_typedSelL_eq_den`). The travelling letters of the target are read from the lift after the
new current, which is the lift of the source, the currents having permutation one, under the members of their
segments (`posOf_den_transportSegs`). So the transports of the owners flow at their lifts (`routeTransport_flowL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (I : (routeTL X).CouponImage (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)))
  (hI : I.coupon = routeTypedCoupon (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
    (routeTypedCouponsOf X (routeTyping X)))
  {hreaders : ∀ l a, (routeTDatum X).readerCount ((routeTL X).lo l a) = (routeRd X).readerCount a}
  (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter) (loT : Letter → Fin (routeTDatum X).letters)
  {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
  {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
  {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
  (hτ : SlotTwist (routeTL X) A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (D₀ : DecoReading (routeRd X)) (untyped : Fin (routeTDatum X).letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = (routeTDatum X).readerCount a)
  (κ : ℕ → Equiv.Perm (ClassVariant D DL DR C)) (st : ℕ × ℕ → Equiv.Perm (ClassVariant D DL DR C) × Fin (routeRd
      X).letters)
  {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (hr : ∀ a, (routeTDatum X).readerCount a ≤ d)
  (inProgram outP : CExpr (routeRd X).signature → Equiv.Perm (ClassVariant D DL DR C))
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeRd X).signature.coupons → (routeTDatum X).Perms →
    TSel (routeRd X).readerCount → TSel (routeRd X).readerCount)
  (carries : Fin (routeRd X).signature.coupons → Bool) (sm : Fin (routeRd X).letters → Bool)
  (ev : AccTerm → (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))
  (hpos : ∀ a, 0 < (routeRd X).readerCount a) (hposT : ∀ a, 0 < (routeTDatum X).readerCount a)

open scoped Notation.𝒲 Notation.calP Notation.𝓡𝓐 Notation.𝓢 Notation.𝓒 Notation.𝓜_𝓡_etc Notation.𝒸𝓌 Notation.𝒸𝓋 Notation.𝓣𝓥

include hI in
/-- **A transport of an owner of the route flows at its lift** (Section 14 and Lemmas 14.24, 14.34 and 14.37):
at a transport coupon of an owner of the respelled terminal state, under the members of its source segments, with the
creators of its target, the member of its new current typed at the left lift of the target, the turn coordinates of the
tables their reader slots and the output permutations those of the words. -/
theorem routeTransport_flowL {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (ITD : TDInputs (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped 𝒫 κ st)
    (hU : ∀ l u w (e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (w.map (routeEx X).letterOf)),
      (routeEx X).table l u w = some e → Expr.Untwisted (routeTL X).σ e)
    (hco : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      𝓣𝓒 (I.coupon ρ k) g ((routeTL X).selWord (routeRd X).readerCount hreaders tu
        (leftLift (routeTL X).σ ((routeRd X).signature.input k) ρ)) =
      (routeTL X).selWord (routeRd X).readerCount hreaders (couponOutL ρ k g tu)
        (leftLift (routeTL X).σ ((routeRd X).signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel (routeRd X).readerCount), TSel.letters tu = (routeRd X).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (routeRd X).signature.output k)
    (hout : ∀ c, outP c = wordPerm (routeTL X).σ (outLettersC (routeEx X) 𝒲 c))
    (hwp : ∀ l (s t : ℕ × Bool) (e : OExpr (routeRd X).signature ((portWordAt 𝒲 s).map (routeEx X).letterOf)
      ((portWordAt 𝒲 t).map (routeEx X).letterOf)), (routeEx X).table l (portWordAt 𝒲 s) (portWordAt 𝒲 t) = some e →
      wp (.table l s t) = readSlots e)
    (hruns : ∀ l u w (e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (w.map (routeEx X).letterOf)),
      (routeEx X).table l u w = some e → l = (routeTable X (routeTyping X)).transportLabel → ReadsInRunAt (routeTL X) e)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {recipe : Recipe} (hrc : v.1 = .inr recipe)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (l s t offW offV : ℕ) (ms : List AccTerm)
    (hl : l = (routeTable X (routeTyping X)).transportLabel) (hmem : (l, s, t) ∈ recipeTriples recipe)
    (hL : (routeTableSide X).NT.listOne l = true)
    (hlong : recipe.TransportsLong (respellState p).1.1 (routeTable X (routeTyping X)).transportLabel)
    (hC : CreatorsAt (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 𝓜 (𝒸𝓌 v) (𝒸𝓋 v) (.coupon l s t) offW offV)
    (hms : ms.map ev = ((𝓢 (𝓡𝓐 s)).map 𝓜).map ev)
    (hty : SegTyped (routeTL X) (routeEx X).letterOf st (fun h => (pv h).right) 𝒫 (segPairs (𝓢 (𝓡𝓐 t)))
      (leftLift (routeTL X).σ (((𝒲).word (𝓡𝓐 t)).map (routeEx X).letterOf) ρ) 0
      (ev (((𝓢 (𝓡𝓐 t)).map 𝓜).headD .one)).right) :
    (𝓕 v) ρ (.coupon l s t) offW offV ms := by
  intro l' s' t' heq _
  injection heq with e1 e2 e3
  subst e1 e2 e3
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  obtain ⟨hs, ht⟩ := recipeTriples_addresses recipe _ hmem
  have h1 : portWordAt 𝒲 (𝓡𝓐 s, false) = (respellState p).1.1.word s := routeDeco_word X hv hrc hs
  have h2 : portWordAt 𝒲 (𝓡𝓐 t, false) = (respellState p).1.1.word t := routeDeco_word X hv hrc ht
  have hex : ∃ e, (routeEx X).table l (portWordAt 𝒲 (𝓡𝓐 s, false)) (portWordAt 𝒲 (𝓡𝓐 t, false)) = some e := by
    rw [h1, h2]
    exact routeTableSide_entries_respell X hT hprobes typed v hv recipe hrc _ hmem hL
  obtain ⟨e, he⟩ := hex
  obtain ⟨Xw, M, hXw, hM, hsw, -⟩ := (typed'.2.2.2 v hv recipe hrc _ hmem).1 hl
  subst hl
  obtain ⟨Y, N, hu, hv', hHE⟩ := (routeTableSide X).transportTableShape _ _ e he
  have hYN : Y = Xw ∧ N = M := by
    rw [h1, hsw] at hu
    obtain ⟨hY, hN⟩ := List.append_inj' hu.symm rfl
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hN
    exact ⟨hY, hN⟩
  obtain ⟨hY, hN⟩ := hYN
  subst hY
  subst hN
  have hu' : (portWordAt 𝒲 (𝓡𝓐 s, false)).map (routeEx X).letterOf =
      Y.map (routeDatumAt X (routeTyping X)).lo ++ [(routeDatumAt X (routeTyping X)).lo (N, false)] := by
    rw [hu, List.map_append]
    rfl
  have hvv : (portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf =
      (routeDatumAt X (routeTyping X)).lo (trW (routeTr (routeKeyData X (routeTyping X))) Y N, false) ::
        Y.map (routeDatumAt X (routeTyping X)).lo := by
    rw [hv']
    rfl
  have hU₀ : Expr.Untwisted (routeTL X).σ ((routeCouponsAt X (routeTyping X)).trRead (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) Y N) := untwisted_of_heq hu' hvv hHE (hU _ _ _ e he)
  have hT1 := heq_typedImage I ρ hu' hvv hHE (hU _ _ _ e he) hU₀
  have hT2 := typedImage_routeRead (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (routePerm X)
    (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X) I hI Y N hM ρ hU₀
  have huT := (congrArg (fun w => (routeTL X).word w (leftLift (routeTL X).σ w ρ)) hu').trans
    (word_routeFoldIn (cur := RouteCurTD X) (m₀ := routeM₀ X) (routeTD X (routeTyping X)) (routePerm X)
        (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) Y N hM ρ)
  have hvT := (congrArg (fun w => (routeTL X).word w (leftLift (routeTL X).σ w ρ)) hvv).trans
    (word_routeFoldOut (cur := RouteCurTD X) (m₀ := routeM₀ X) (routeTD X (routeTyping X)) (routePerm X)
        (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) Y N hM ρ)
  -- the segments and the members of the transport
  have laws' := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨hW, -, -⟩ := laws'.owners v hv recipe hrc
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  obtain ⟨Xs, μ, ν, hsa, hsb⟩ := laws'.transports v hv recipe hrc _ hmem rfl
  have hshape := routeOwnerTables_shape X hT hprobes typed hlabels hLC v hv recipe hrc _ hmem hL
  have hlen1 : ∀ σ ∈ 𝓢 (𝓡𝓐 s) ++ 𝓢 (𝓡𝓐 t), (𝒫).len σ.1 = 1 := by
    intro σ hσ
    have h := hshape.segOne σ hσ
    unfold segWidth at h
    rw [← h, ← hws, List.length_map]
    rfl
  have hone : ∀ σ ∈ ν :: (Xs ++ [μ]), (𝒫).len σ.1 = 1 := by
    intro σ hσ
    refine hlen1 σ ?_
    rw [hsa, hsb]
    rcases List.mem_cons.mp hσ with rfl | h
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ h
  have hmo : (𝒸𝓌 v) (offW + inWords (routeTableSide X).NT 𝒲 (routeTable X (routeTyping X)).transportLabel (𝓡𝓐 s)
      (𝓡𝓐 t)) = (𝓢 (𝓡𝓐 t)).map 𝓜 := cw_coupon_of_creatorsAt 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 _ _ _ hL hC
  have hval : (𝓣𝓥 v) (routeTable X (routeTyping X)).transportLabel (𝓡𝓐 s) (𝓡𝓐 t) ms
      ((𝒸𝓌 v) (offW + inWords (routeTableSide X).NT 𝒲 (routeTable X (routeTyping X)).transportLabel (𝓡𝓐 s)
        (𝓡𝓐 t))) = some (segSel [ν] [𝓜 ν]) := by
    rw [routeTabVOf_transport (R := routeRd X) hpos (routeEx X) _ _ _ _ _ _ (respellState p) v rfl, hmo, hsb]
    rfl
  -- the words and the lifts of the two sides
  have hPt : segDecoWord 𝒫 (𝓢 (𝓡𝓐 t)) = (𝒫).word (𝓡𝓐 t) := wordsOK_atom recipe hW t ht
  have hdν : decoWordAt 𝒫 ν.1 ν.2.1 = [segDecoLetter 𝒫 ν] := decoWordAt_segDecoLetter (hone ν List.mem_cons_self)
  have hpl : ∀ q : ℕ × Bool, (permLift (outP (.identity q)) (permLift (rowPermL outP id []) ρ) :
      Equiv.Perm (ClassVariant D DL DR C)) =
      leftLift (routeTL X).σ ((portWordAt 𝒲 q).map (routeEx X).letterOf) ρ := by
    intro q
    rw [hout]
    simp [permLift, rowPermL, leftLift, outLettersC]
  have hBw : sideDenL 𝓡 𝒫 outP (fun (lam : Equiv.Perm (ClassVariant D DL DR C)) q =>
      (permLift (outP (.identity q)) lam : Equiv.Perm (ClassVariant D DL DR C))) 𝓢 ρ
      (tgtPorts 𝓡𝓐 (.coupon (routeTable X (routeTyping X)).transportLabel s t))
      (memOut (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (.coupon (routeTable X (routeTyping X)).transportLabel s t)
        offW offV ms) ev =
      (𝓡).den 𝒫 (leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ :
        Equiv.Perm (ClassVariant D DL DR C)) ((segSel (R := routeRd X) (ν :: Xs) ((ν :: Xs).map 𝓜)).map ev) := by
    simp only [tgtPorts, sideDenL, memOut, hL, List.append_nil, portSegsAt, id, Bool.false_eq_true,
      ↓reduceIte]
    rw [hmo, hpl, hsb, List.take_of_length_le (by simp)]
  have hAw : sideDenL 𝓡 𝒫 outP (fun (lam : Equiv.Perm (ClassVariant D DL DR C)) q =>
      (permLift (outP (.identity q)) lam : Equiv.Perm (ClassVariant D DL DR C))) 𝓢 ρ
      (srcPorts 𝓡𝓐 (.coupon (routeTable X (routeTyping X)).transportLabel s t)) ms ev =
      (𝓡).den 𝒫 (leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 s, false)).map (routeEx X).letterOf) ρ :
        Equiv.Perm (ClassVariant D DL DR C)) ((segSel (R := routeRd X) (Xs ++ [μ]) (ms.take (Xs ++
            [μ]).length)).map ev) := by
    simp only [srcPorts, sideDenL, List.append_nil, portSegsAt, id, Bool.false_eq_true, ↓reduceIte]
    rw [hpl, hsa]
  -- the typed transport is forced at the old letters of its word
  have natural : ∀ x : Letter, x.1 ∈ (routeTable X (routeTyping X)).oldLetters → ∀ M,
      (routeTDatum X).NaturalCoupon (routeTD_laws X (routeTyping X))
        (stateTp (κ := routeKeyData X (routeTyping X)) (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X))
          (routePerm X) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X) x M) :=
    fun x hx M => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X))
      (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx M
  have hT := hT1.trans hT2
  have hrs1 : (readSlots e).length = 1 :=
    (congrArg List.length (readSlots_typedImage (I := I) ρ e (hU _ _ _ e he))).symm.trans
      ((length_readSlots_of_heq huT hvT hT).trans
        (length_readSlots_transportReadS_of (laws := routeTD_laws X (routeTyping X)) natural Y _ hXw))
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, Expr.readLetters e = [a₀] :=
    List.length_eq_one_iff.mp ((length_readLetters e).trans hrs1)
  have hE : CExpr.expandVars (routeEx X) 𝒲 (.table (routeTable X (routeTyping X)).transportLabel (𝓡𝓐 s, false)
      (𝓡𝓐 t, false)) = some (⟨_, _, e⟩, []) := by
    simp only [CExpr.expandVars, he, Option.map_some]
  have hls : nodeSlotLifts (routeTL X) (routeEx X) 𝒲 wp ρ
      (.table (routeTable X (routeTyping X)).transportLabel (𝓡𝓐 s, false) (𝓡𝓐 t, false)) =
      [leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ] := by
    rw [nodeSlotLifts_eq_readLifts hE (hwp _ _ _ e he), hruns _ _ _ e he rfl ρ, ha₀]
    rfl
  -- the value: the new current under its member, read at the left lift of the target
  have hV : (𝓦) ρ (.table (routeTable X (routeTyping X)).transportLabel (𝓡𝓐 s, false) (𝓡𝓐 t, false))
      ((segSel (R := routeRd X) [ν] [𝓜 ν]).map ev) =
      (𝓡).den 𝒫 (leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ :
        Equiv.Perm (ClassVariant D DL DR C)) ((segSel (R := routeRd X) [ν] [𝓜 ν]).map ev) := by
    show DecoSel.den (typedDecoProgram (routeTL X) (routeEx X).letterOf tl 𝒫)
      (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ)
      (typedSelL (routeTL X) (routeEx X).letterOf hreaders 𝒫
        (((segSel (R := routeRd X) [ν] [𝓜 ν]).map ev).map fun x => x.left)
        (nodeSlotLifts (routeTL X) (routeEx X) 𝒲 wp ρ
          (.table (routeTable X (routeTyping X)).transportLabel (𝓡𝓐 s, false) (𝓡𝓐 t, false)))) = _
    rw [hls]
    refine den_typedSelL_eq_den (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ st ITD _ _ _
      ⟨trivial, trivial⟩ ⟨?_, trivial⟩ ?_
    · rw [hsb] at hty
      simpa [SegTyped, segPairs, segsLetters, portWordAt, TypedSelLM, DecoSel.map] using hty
    · intro i hi
      have hi0 : i = 0 := by
        simp [segSel, catSels, DecoSel.map, decoSelLetters, hdν] at hi
        omega
      subst hi0
      simp
  obtain ⟨x, hxdef⟩ : ∃ x, x = (𝓡).sel (leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx
      X).letterOf) ρ : Equiv.Perm (ClassVariant D DL DR C))
      (ev (𝓜 ν)) (segDecoLetter 𝒫 ν) := ⟨_, rfl⟩
  have hVx : (𝓡).den 𝒫 (leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ :
      Equiv.Perm (ClassVariant D DL DR C))
      ((segSel (R := routeRd X) [ν] [𝓜 ν]).map ev) = [x] := by
    refine (MemberReading.den_segSel_cons (𝓡) 𝒫 _ ν [] (𝓜 ν) [] ev).trans ?_
    rw [hdν, hxdef]
    rfl
  have hBx : (𝓡).den 𝒫 (leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ :
      Equiv.Perm (ClassVariant D DL DR C))
      ((segSel (R := routeRd X) (ν :: Xs) ((ν :: Xs).map 𝓜)).map ev) = x ::
        (𝓡).den 𝒫 ((𝓡).after (leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ :
            Equiv.Perm (ClassVariant D DL DR C))
          (((decoWordAt 𝒫 ν.1 ν.2.1).map Prod.fst).map (𝓡).lo)) ((segSel (R := routeRd X) Xs (Xs.map 𝓜)).map ev) := by
    rw [List.map_cons]
    refine (MemberReading.den_segSel_cons (𝓡) 𝒫 _ ν Xs (𝓜 ν) (Xs.map 𝓜) ev).trans ?_
    rw [hdν, hxdef]
    rfl
  have htv : tableValL 𝒲 (routeTableSide X).NT 𝓡𝓐 (𝒸𝓌 v) (𝓣𝓥 v) 𝓡 𝓦 ev ρ
      (routeTable X (routeTyping X)).transportLabel s t offW ms = [x] := by
    unfold tableValL
    erw [hval]
    exact hV.trans hVx
  -- the letters of the target and of the new current
  have hPw : ((𝒫).word (𝓡𝓐 t)).map Prod.fst = portWordAt 𝒲 (𝓡𝓐 t, false) := hws _
  have hlenT : (ν :: Xs).length = (portWordAt 𝒲 (𝓡𝓐 t, false)).length := by
    rw [← length_segDecoWord_of_single (fun σ hσ => hone σ (by
      rcases List.mem_cons.mp hσ with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h))), ← hsb, hPt, ← hPw, List.length_map]
  have hXY : Xs.length = Y.length := by
    have := hlenT
    rw [hv'] at this
    simpa using this
  have hlet := letters_den_rdTD (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ ITD.lo_tl
    (leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ : Equiv.Perm (ClassVariant D
        DL DR C)) (ν :: Xs) ((ν :: Xs).map 𝓜) ev (by simp)
  rw [hBx, ← hsb, hPt, hPw] at hlet
  have hx1 := List.head_eq_of_cons_eq (hlet.trans hvT)
  have hj : x.2.val < (routeTDatum X).readerCount (stateCl (routeTD X (routeTyping X)) (routePerm X) (RouteCurTD X)
      (routeM₀ X) (trW (stateTr (routeKeyData X (routeTyping X)) (routePerm X) (RouteCurTD X) (routeM₀ X)) Y
        (typedName (ClassVariant D DL DR C) N ρ))) := hx1 ▸ x.2.isLt
  -- the travelling letters
  have hhead : ∃ rest, (𝒫).word (𝓡𝓐 t) = segDecoLetter 𝒫 ν :: rest := by
    rw [← hPt, hsb, segDecoWord_cons, hdν]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ := hhead
  have hνl : (segDecoLetter 𝒫 ν).1 = (trW (routeTr (routeKeyData X (routeTyping X))) Y N, false) := by
    have h := hPw
    rw [hrest, hv'] at h
    exact List.head_eq_of_cons_eq h
  have hσN : (routeTL X).σ ((routeDatumAt X (routeTyping X)).lo (N, false)) = 1 :=
    routeLifted_σ_cur (routeTD X (routeTyping X)) (routePerm X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeCur_perm X (routeTyping X)) (C₀ := routeDatumAt X (routeTyping X)) hM
  have hlift : (𝓡).after (leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ :
      Equiv.Perm (ClassVariant D DL DR C)) (((decoWordAt 𝒫 ν.1 ν.2.1).map Prod.fst).map (𝓡).lo) = (leftLift
          (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 s, false)).map (routeEx X).letterOf) ρ : Equiv.Perm (ClassVariant D DL
              DR C)) := by
    rw [after_rdTD, hdν]
    simp only [List.map_cons, List.map_nil, hνl]
    show wordPerm (routeTL X).σ [(routeDatumAt X (routeTyping X)).lo
        (trW (routeTr (routeKeyData X (routeTyping X))) Y N, false)] *
        leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ =
      leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 s, false)).map (routeEx X).letterOf) ρ
    rw [hu', hvv]
    exact lift_after_newCurrent _ _ _ _ hσN ρ
  have hms' : (ms.take (Xs ++ [μ]).length).map ev = ((Xs ++ [μ]).map 𝓜).map ev := by
    rw [hsa] at hms
    have hl := congrArg List.length hms
    simp only [List.length_map] at hl
    rw [List.take_of_length_le (by omega), hms]
  -- the flow
  have hsrcL : sideLetters (routeEx X) 𝒲 (srcPorts 𝓡𝓐 (.coupon (routeTable X (routeTyping X)).transportLabel s t)) =
      (portWordAt 𝒲 (𝓡𝓐 s, false)).map (routeEx X).letterOf := by simp [sideLetters, srcPorts]
  have htgtL : sideLetters (routeEx X) 𝒲 (tgtPorts 𝓡𝓐 (.coupon (routeTable X (routeTyping X)).transportLabel s t)) =
      (portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf := by simp [sideLetters, tgtPorts]
  have hYne : Y ≠ [] := by
    intro h0
    have h2 := hlong _ hmem rfl
    rw [hsw, h0] at h2
    simp at h2
  erw [htv, hsrcL, htgtL, hAw, hBw]
  refine flowAtL_liftTab_transport_of (routeTL X) I (routeTD_laws X (routeTyping X)) hreaders act code (routeEx X) 𝒲
    (fun _ => false) 𝓣𝓒 𝓣𝓚 couponOutL letterCup carries inProgram outP sm hco couponLettersL
    (typedCouponOut_letters (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) hposT) natural
    (transportKeepsS_typedCouponOut (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (routePerm X)
      (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X) hposT
      (routeTD_currentCounts X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeM₀_mem X)))
    (typedCarries_stateTp (routeCouponsAt X (routeTyping X))) _ _ _ rfl he (hU _ _ _ e he) ρ []
    ⟨x.2.val, lt_of_lt_of_le x.2.isLt (hr x.1)⟩ _ _ Y _ hYne hXw huT hvT hT hj _ _ _ hu' hvv ?_ ?_ ?_
  · refine (MemberReading.length_den_segSel_reading _ _ _ _ _ _ (by simp)).trans ?_
    rw [length_segDecoWord_of_single (fun σ hσ => hone σ (by
      rcases List.mem_cons.mp hσ with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)))]
    exact hlenT
  · intro _
    rw [hBx]
    rfl
  · intro i a hi _
    have hiY : i < Y.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      exact lt_of_lt_of_eq this (List.length_map _)
    exact posOf_den_transportSegs (𝓡) 𝒫 ev ν μ Xs 𝓜 _ hone hms' _ _ hlift i (by omega)

end Route

end SymPlGH.Record.Direct
