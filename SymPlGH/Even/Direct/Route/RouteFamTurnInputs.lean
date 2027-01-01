module

public import SymPlGH.Even.Direct.Route.RouteTurnLetters
public import SymPlGH.Even.Direct.Route.RouteMergedTyping
public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.Route.RouteFamMarks
public import SymPlGH.Even.Direct.Route.RouteNormLetters
public import SymPlGH.Even.Direct.Route.RouteNormTyping

/-!
# The inputs of the turn tuples of the walks of the route at the data of a state

Lemmas 14.34, 14.36 and 14.37, with Lemma 14.24 and the cut graph of the walk.

At a state `p`, the walk of the route runs on the compact program of the cut graph of the respelled state over the
compressed program of a straight-line program of its keys, the expression of an entry with its ports moved by the
address map, the merged table split by the kinds of the word nodes, its group words extending the shared words, and
the start marks and the reading of the typing starts (`routeFamMarks`). There:

* the group words extend the shared words, which bound the decorations and start with the unit word
  (`routeFam_hext`, `routeFam_hdec`, `routeFam_hbase`);
* a label without a start mark starts at the slot `0` (`routeFam_hzero`);
* the letters read by the split table carry the names of their labels (`routeFam_hPcT`), so a reference datum off
  the rails has a label without a typing start (`routeFam_hunm`), and every reference slot on a label read by the
  rails starts at its start variable (`routeFam_hstart`), the expression being the compiled expression of the
  decorated replay with its ports moved (`routeExpr_decoFinalW`);
* the split table is typed at the lifts of the turn coordinates when the merged values are, the split values are
  along one path with aligned midpoints and the lifts run along their letters (`routeFam_htyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.KeyRuns

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel

set_option quotPrecheck false in
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "WF[" p ", " hpos "]" =>
  (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1

set_option quotPrecheck false in
set_option hygiene false in
local notation "PF[" p ", " S "]" =>
  compactProg cr.build PCW[p, S]

set_option quotPrecheck false in
local notation "CF[" p ", " hpos ", " S "]" => routeExpr WF[p, hpos] PHI[p, S]

set_option quotPrecheck false in
set_option hygiene false in
local notation "MX[" p ", " S ", " origs "]" =>
  routeMerged cr.build PCW[p, S] PHI[p, S] (routeRail X) cr.build.turns origs

set_option quotPrecheck false in
set_option hygiene false in
local notation "TM[" p ", " hpos ", " S ", " origs "]" =>
  normTurns (PF[p, S]).len (wordKinds (routeStripL X) (routeTable X (routeTyping X)).transportLabel
    CF[p, hpos, S]) (MX[p, S, origs]).1

variable (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (cr : CutGraph.CutReads (routeRd X))
  (S : KeySLP) (origs : List (ℕ × List (KeyPiece (routeRd X))))

/-! ## The group words -/

/-- **The group words of the merged table extend the shared words of the cut graph** (Lemma 14.37). -/
theorem routeFam_hext : ExtendsW cr.build.words (MX[p, S, origs]).2 :=
  extendsW_routeMerged _ _ _ _ _ _

/-- **The decorations of the compact program are addresses of the shared words.** -/
theorem routeFam_hdec : ∀ g ∈ (PF[p, S]).decos, g < cr.build.words.length :=
  routeDecos_lt _ (respellState p) S _

/-- **The group words of the merged table start with the unit word.** -/
theorem routeFam_hbase : (MX[p, S, origs]).2[0]? = some .one :=
  routeMerged_words_zero _ _ _ _ _ _ (build_words_zero _)

/-! ## The starts -/

/-- **A label without a start mark starts at the slot `0`** in the reading of the typing starts. -/
theorem routeFam_hzero {d : ℕ} : ∀ (Y : List (Fin d)) (lab : ℕ × ℕ) (a : Fin (routeRd X).letters),
    (routeFamMarks X p).find? (fun s => s.1 == lab) = none →
      (((marksReading (routeEx X).letterOf (routeFamSlot0 X hpos) (routeFamMarks X p) Y (routeFamVals X)).start lab a :
        Fin _) : ℕ) = 0 :=
  marksReading_start_zero _ _ (routeFamSlot0_val X hpos) _ _

/-- **The letters read by the split merged table carry the names of their labels**
(Lemmas 14.34 and 14.37): those read by
the merged table do (`routeTurnLettersNamed`), and the split keeps the letters read
(`turnLettersNamed_normTurns`). -/
theorem routeFam_hPcT (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hlabels : OwnerLabels LO TS p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) LO TS p)
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (hrun : ∀ off τ, cr.build.turns.lookup off = some τ →
      ∀ z ∈ expandM cr.build.extra τ,
      ∃ q : Letter × (ℕ × ℕ), DecoNode.letter q ∈ (routeDeco X p).prog (respellState p) ∧ z.1.1.1 = q.1.1 ∧
        z.1.2.1 = q.2)
    (horig : ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈ (origs.lookup off).getD [] →
      (∃ e', w = (routeDeco X p).addrOf (respellState p) e') ∨ ∃ t, w = (routeDeco X p).raOf (respellState p) t) :
    TurnLettersNamed (PF[p, S]) ((routeDeco X p).prog (respellState p))
      (TM[p, hpos, S, origs]) :=
  turnLettersNamed_normTurns _ _ (routeTurnLettersNamed X hT hprobes typed hlabels hLC hS cr hrun origs horig)

/-- **A reference datum of the walk off the rails has a label without a start mark** (Lemmas 14.34 and 14.37; the
hypothesis `hunm` of `rwRailSlots`): `routeRefOff_unmarked` at the split merged table. -/
theorem routeFam_hunm (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hlabels : OwnerLabels LO TS p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) LO TS p) (hshp : routeShapes X p)
    (hPcT : TurnLettersNamed (PF[p, S]) ((routeDeco X p).prog (respellState p))
      (TM[p, hpos, S, origs]))
    {RT : RecordDatum (routeLetters X).K} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
    (Tl : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter)
    (hreaders₀ : ∀ l a, RT.readerCount (Tl.lo l a) = (routeRd X).readerCount a)
    (hdual : ∀ x l, tl (dualLetter x) (Tl.σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (wp : CExpr (routeRd X).signature → List ℕ) :
    ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData Tl tl (routeEx X) (eraseDecorated (PF[p, S])) hreaders₀ (CF[p, hpos, S])
        (TM[p, hpos, S, origs]) (PF[p, S]) wp)[m]? = some (Sum.inl dl) →
      routeRefOff X (PF[p, S]) dl = false →
        (routeFamMarks X p).find? (fun s => s.1 == dl.2.2.1) = none :=
  routeRefOff_unmarked X hT hprobes typed hlabels hLC hshp (fun _ _ => []) (fun _ _ => []) (fun _ _ => []) Tl tl
    hreaders₀ hdual _ _ hPcT _ _ wp

/-- **The start of every reference slot of the walk on a label read by the rails is read at its start variable by the
start reader of its label** (Lemmas 14.34 and 14.37; the hypothesis `hstart` of
`rwTurnValues`): `routeStarts_compact` at the split merged table, the expression of the entry being the compiled
expression of the decorated replay with its ports moved by the address map (`routeExpr_decoFinalW`), to ports
carrying the same words (`hc`), so the expansion (`expandVars_mapAddr`) and the turn coordinates
(`turnCoords_mapAddr`) are those of the compiled expression. -/
theorem routeFam_hstart (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hlabels : OwnerLabels LO TS p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) LO TS p) (hshp : routeShapes X p)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    {RT : RecordDatum (routeLetters X).K} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
    (Tl : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter) {readers : Fin (routeRd X).letters → ℕ}
    (hreaders : ∀ l a, RT.readerCount (Tl.lo l a) = readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (Tl.lo l a) = (routeRd X).readerCount a)
    {loT : Letter → Fin RT.letters} (hlo : ∀ x l, loT (tl x l) = Tl.lo l ((routeEx X).letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (Tl.σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (untyped : Fin RT.letters → Fin (routeRd X).letters)
    (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a)
    (hPcT : TurnLettersNamed (PF[p, S]) ((routeDeco X p).prog (respellState p))
      (TM[p, hpos, S, origs]))
    (hc : (routeDecoExpr X p).PortsMoved (routeDecoWords X p) (eraseDecorated (PF[p, S]))
      fun q => (KeyRuns.phiOf PHI[p, S] q.1, q.2))
    {e : OExpr (routeRd X).signature [] []} {ps : List ℕ}
    (hEf : CExpr.expandVars (routeEx X) (eraseDecorated (PF[p, S])) (CF[p, hpos, S]) =
      some (⟨[], [], e⟩, ps))
    (hlive : ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData Tl tl (routeEx X) (routeDecoWords X p) hreaders₀ (routeDecoExpr X p)
        (TM[p, hpos, S, origs]) (PF[p, S])
        (turnCoords (routeEx X) letterCup (routeDecoWords X p)))[m]? =
        some (Sum.inl dl) → ∃ u : DecoLetter, u.2.1 = dl.2.2.1 ∧ RouteLiveLetter X p u)
    (hrecipe : ∀ (vi : ℕ) (r : SymPlGH.Record.Direct.Expr), (CutGraph.vertexAt (respellState p) vi).1 = .inr r →
      ∀ t ∈ r.addresses, ∀ b : Bool,
      ∀ u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) t) b,
        routeRail X u.1 = false →
        ∃ v' ∈ (respellState p).1.2.2, ∃ s ∈ (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X))
          (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt
          (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v').1, s.1 = u.2.1)
    {d : ℕ} {G : Type} [One G] (code : G ↪ Fin d) (natural : Fin (routeRd X).signature.coupons → H → Prop)
    (outP : CExpr (routeRd X).signature → H) (y : List (Fin d))
    (hy : RouteDom readers code natural outP (CF[p, hpos, S]) y) :
    ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData Tl tl (routeEx X) (eraseDecorated (PF[p, S])) hreaders₀ (CF[p, hpos, S])
        (TM[p, hpos, S, origs]) (PF[p, S])
        (turnCoords (routeEx X) letterCup (eraseDecorated (PF[p, S]))))[m]? =
        some (Sum.inl dl) → routeRefOff X (PF[p, S]) dl = true →
      (Tl.liftKinds 1 e).getD (ps.getD (turnStartVar (routeFamMarks X p)
          (routeTurnData Tl tl (routeEx X) (eraseDecorated (PF[p, S])) hreaders₀ (CF[p, hpos, S])
            (TM[p, hpos, S, origs]) (PF[p, S])
            (turnCoords (routeEx X) letterCup (eraseDecorated (PF[p, S])))) m) 0) .unit =
          .reader (Tl.lo (routeStart Tl (routeEx X) (eraseDecorated (PF[p, S])) (CF[p, hpos, S])
              (routeFamMarks X p, []) (labelDefault (routeEx X) (PF[p, S])) dl.2.2.1).1
            (routeStart Tl (routeEx X) (eraseDecorated (PF[p, S])) (CF[p, hpos, S])
              (routeFamMarks X p, []) (labelDefault (routeEx X) (PF[p, S])) dl.2.2.1).2) ∧
        (y[turnStartVar (routeFamMarks X p)
            (routeTurnData Tl tl (routeEx X) (eraseDecorated (PF[p, S])) hreaders₀ (CF[p, hpos, S])
              (TM[p, hpos, S, origs]) (PF[p, S])
              (turnCoords (routeEx X) letterCup (eraseDecorated (PF[p, S])))) m]?).map Fin.val =
          some ((marksReading (routeEx X).letterOf (routeFamSlot0 X hpos) (routeFamMarks X p) y
            (routeFamVals X)).start dl.2.2.1 (untyped (loT dl.2.1))).val := by
  rw [routeExpr_decoFinalW X p hpos] at hEf hy hPcT hlive ⊢
  exact routeStarts_compact X hT hprobes typed hlabels hLC hshp hpos letterCup (fun _ _ => []) (fun _ _ => [])
    (fun _ _ => []) Tl tl hreaders hreaders₀ hlo hdual untyped hcount (routeFamSlot0 X hpos) (routeFamSlot0_val X hpos)
    _ _ hPcT hc _ _ (fun e' he' => turnCoords_mapAddr (routeEx X) letterCup e' he')
    ((expandVars_mapAddr (routeEx X) _ hc).symm.trans hEf) hlive hrecipe code natural outP y hy (routeFamVals X)

/-! ## The typing of the split table -/

/-- **The split merged table is typed at the lifts of the turn coordinates with the twists of its group words**
(Lemmas 14.34 and 14.37; the hypothesis `htyped` of `rwTurnValues`): the merged
table is typed there when its merged values are at the leaves of a tuple (`typedRefsL_route_merged`), and the split
keeps the typing when the split values are along one path with their midpoints on reference boundaries and the lifts
run along their letters (`typedRefsL_normTurns_slotLifts`). -/
theorem routeFam_htyped {RT : RecordDatum (routeLetters X).K} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
    (Tl : LiftedLetters RT (routeRd X).letters H) {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
    {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (Tl.lo l a) = (routeRd X).readerCount a}
    {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist Tl A act (routeRd X).readerCount hreaders τ)
    (hmate : ∀ x, Tl.σ ((routeEx X).letterOf (dualLetter x)) = (Tl.σ ((routeEx X).letterOf x))⁻¹)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (st : ℕ × ℕ → H × Fin (routeRd X).letters) {d : ℕ} (code : RT.Perms ↪ Fin d) (y : List (Fin d))
    (htm : TypedMergedL hτ (pairValue hτ.act hτ.mul cr.build.words
        (liftLeaf Tl code (EvenProg.outPC Tl (routeEx X) (eraseDecorated (PF[p, S])))
          (CF[p, hpos, S]) y))
      (routeEx X).letterOf st (PF[p, S]) (routeRail X)
      (compactTurns cr.build (PCW[p, S]).length)
      (fun o => ((moveOrigins PHI[p, S] origs).lookup o).getD [])
      (slotLiftsC Tl (routeEx X) (eraseDecorated (PF[p, S]))
        (turnCoords (routeEx X) letterCup (eraseDecorated (PF[p, S])))
        (EvenProg.outPC Tl (routeEx X) (eraseDecorated (PF[p, S]))) 1 (CF[p, hpos, S]))
      (CF[p, hpos, S]))
    (hsplit : WordNodesFit Tl (routeEx X) (eraseDecorated (PF[p, S])) (fun _ J off =>
      ((wordKinds (routeStripL X) TLab J).getD 0 0 ≠ 0 →
        PathTerm (((MX[p, S, origs]).1.lookup off).getD (.lit []))) ∧
      ((wordKinds (routeStripL X) TLab J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) TLab J).getD 0 0 = 2 →
        2 * (((((MX[p, S, origs]).1.lookup off).getD (.lit [])).refs.take
          (midRefs (PF[p, S]).len
            (((MX[p, S, origs]).1.lookup off).getD (.lit [])))).map
          fun r => (PF[p, S]).len r.1).sum =
        ((((MX[p, S, origs]).1.lookup off).getD (.lit [])).refs.map
          fun r => (PF[p, S]).len r.1).sum)) 1 (CF[p, hpos, S]) 0)
    (hlifts : WordNodesFit Tl (routeEx X) (eraseDecorated (PF[p, S])) (fun ρ J off =>
      ∀ q, J = .cup q ∨ J = .cap q →
      (nodeSlotLifts Tl (routeEx X) (eraseDecorated (PF[p, S]))
          (turnCoords (routeEx X) letterCup (eraseDecorated (PF[p, S]))) ρ J).take
          (decoSelLetters (routeEx X).letterOf (PF[p, S])
            (normAt (PF[p, S]).len ((wordKinds (routeStripL X) TLab (CF[p, hpos, S])).getD off 0)
              (((MX[p, S, origs]).1.lookup off).getD (.lit [])))).length =
        runLifts (leftLift Tl.σ (outLettersC (routeEx X) (eraseDecorated (PF[p, S])) J) ρ)
          ((decoSelLetters (routeEx X).letterOf (PF[p, S])
            (normAt (PF[p, S]).len ((wordKinds (routeStripL X) TLab (CF[p, hpos, S])).getD off 0)
              (((MX[p, S, origs]).1.lookup off).getD (.lit [])))).map Tl.σ)) 1
      (CF[p, hpos, S]) 0) :
    TypedRefsL Tl (routeEx X).letterOf st
      (routeWordTw Tl (routeEx X) (eraseDecorated (PF[p, S])) (CF[p, hpos, S])
        (MX[p, S, origs]).2)
      (PF[p, S]) (TM[p, hpos, S, origs])
      (slotLiftsC Tl (routeEx X) (eraseDecorated (PF[p, S]))
        (turnCoords (routeEx X) letterCup (eraseDecorated (PF[p, S])))
        (EvenProg.outPC Tl (routeEx X) (eraseDecorated (PF[p, S]))) 1 (CF[p, hpos, S]))
      (CF[p, hpos, S]) := by
  have h0 := typedRefsL_route_merged hτ (routeEx X) (eraseDecorated (PF[p, S])) code
    (CF[p, hpos, S]) y cr.build (PCW[p, S])
    (turnCoords (routeEx X) letterCup (eraseDecorated (PF[p, S]))) st (routeRail X)
    (moveOrigins PHI[p, S] origs) (build_words_zero _) (routeDecos_lt _ (respellState p) S _) htm
  rw [← pairValue_right_route Tl (routeEx X) (eraseDecorated (PF[p, S])) hτ.act hτ.mul code
    (CF[p, hpos, S]) y] at h0
  rw [← pairValue_right_route Tl (routeEx X) (eraseDecorated (PF[p, S])) hτ.act hτ.mul code
    (CF[p, hpos, S]) y]
  exact typedRefsL_normTurns_slotLifts hτ _ (PF[p, S]) st (routeEx X)
    (eraseDecorated (PF[p, S])) (turnCoords (routeEx X) letterCup
      (eraseDecorated (PF[p, S]))) hmate (routeStripL X) TLab
    (MX[p, S, origs]).1 (CF[p, hpos, S]) h0 hsplit hlifts

end Route

end SymPlGH.Record.Direct
