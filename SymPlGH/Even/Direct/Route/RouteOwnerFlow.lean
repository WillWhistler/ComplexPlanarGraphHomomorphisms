module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerReadsTD
public import SymPlGH.Even.Direct.Lifted.LiftedOwnerTabReadsTD
public import SymPlGH.Even.Direct.RecipeOccUnsummed
public import SymPlGH.Even.Direct.Route.RouteCouponFlowSeg
public import SymPlGH.Even.Direct.Route.RouteTableFitL
public import SymPlGH.Even.Direct.Lifted.LiftedTableAtoms
public import SymPlGH.Even.Direct.Route.RouteSegWords
public import SymPlGH.Even.Direct.Route.RouteSidesTyped
public import SymPlGH.Even.Direct.Route.RouteDecoCaps
public import SymPlGH.Even.Direct.Lifted.LiftedRotMoveTD
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The owners of the route flow at their lifts

Lemmas 14.36 and 14.37, read at the typed datum at the lifts (Section 13 and Lemma 14.37).

At an owner of the respelled terminal state of the route the members of its runs (`nodePortsOf`) have the values of
the members threaded through its recipe, split by port (`routeOwner_members_eval`): the members threaded to its ports
are the decorations of their segments, an entering segment off a reset read is the frame of its run and the entering
segment of a reset read is the unit, as the runs of the owner put them. So the target of its recipe read word by word is
its row read port by port (`routeOwner_tgtRow`). The ports of every node of the route are typed from their left lifts at
its members (`routeNode_segsTyped`, as for the coupon nodes), so the reads of an owner read the positions of its row
(`routeOwner_readsY`). At its read caps off the rails the members of the two halves agree off the cuts, its caps read
letters that are not summed (`routeOwner_capFacts`). With the tables of list `1` fitting and flowing, these are the
facts of the atoms of the owner, and the owner flows off its cut pairs with its target its row
(`routeOwner_flowS`, the premise `hownerS` of `compatZ_routeS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

without_info_trees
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
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (TL : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr (routeRd X).signature → H)
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (sm : Fin (routeRd X).letters → Bool)

without_info_trees
open scoped Notation.𝔭
without_info_trees
open scoped Notation.𝔇
without_info_trees
open scoped Notation.𝓷𝓽
without_info_trees
open scoped Notation.𝒲
without_info_trees
open scoped Notation.calP
without_info_trees
open scoped Notation.𝓢
without_info_trees
open scoped Notation.𝓐
without_info_trees
open scoped Notation.𝓡𝓐
without_info_trees
open scoped Notation.𝓒
without_info_trees
open scoped Notation.𝓔₀
without_info_trees
open scoped Notation.𝓁
without_info_trees
open scoped Notation.«𝑒»
without_info_trees
open scoped Notation.«𝑠»
without_info_trees
open scoped Notation.𝒦
without_info_trees
open scoped Notation.𝓈𝓉_2
without_info_trees
open scoped Notation.𝓡_2
without_info_trees
open scoped Notation.𝓦
without_info_trees
open scoped Notation.𝒜_2
without_info_trees
open scoped Notation.𝒱
without_info_trees
open scoped Notation.𝒞
without_info_trees
open scoped Notation.𝓅𝓁
without_info_trees
open scoped Notation.𝒯𝒱
without_info_trees
open scoped Notation.𝒸𝓌
without_info_trees
open scoped Notation.𝒸𝓋
without_info_trees
open scoped Notation.𝔑_2
without_info_trees
open scoped Notation.𝔩_3
without_info_trees
open scoped Notation.ℛ𝒟
without_info_trees
open scoped Notation.ℭ

/-- **The runs of an owner of the route have the values of the members threaded through its recipe**
(Lemma 14.34): the members threaded to its ports are the decorations of their segments
(`DecoThread`), an entering segment
off a reset read is the frame of its run (`DecoEnterFrame`) and the entering segment of a reset read is the unit
(`DecoReadStart`), as the runs of the owner at the reset flags put them (`ownerMembers_eval_deco`). -/
theorem routeOwner_members_eval {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {v : MacroVertex} (hv : v ∈ (𝔭).1.2.2) {recipe : Recipe} (hrc : v.1 = .inr recipe)
    (G : Type) [Group G] (leaf fr : ℕ → G) :
    ((𝔑 v).2.1).map (List.map (AccTerm.eval leaf fr)) =
      (splitRuns (portSegsAt 𝓢 𝓐) v.2 (memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) recipe 0 0 [])).map
        (List.map (AccTerm.eval leaf fr)) := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨kind, row⟩ := v
  obtain rfl : kind = .inr recipe := hrc
  exact ownerMembers_eval_deco 𝓷𝓽 _ _ _ _ _ _ _ ((𝔇).memOf 𝔭 (.inr recipe, row)) (decoRd 𝓷𝓽 𝔇 𝔭) recipe row
    (fun leaf fr => routeDeco_thread_group X hT hprobes typed hlabels _ hv recipe rfl G leaf fr)
    (fun k q i s hq hs hd hrd => hL.enter _ hv k q i s hq hs hd fun hres => by
      have h := ((𝔇).resetFlags_getD 𝓷𝓽 𝔭 q i).mpr ⟨(List.getElem?_eq_some_iff.mp hs).1, hres⟩
      cases h.symm.trans hrd)
    (fun k q i s hq hs hd hrd => hL.readStart _ hv k q i s hq hs hd (((𝔇).resetFlags_getD 𝓷𝓽 𝔭 q i).mp hrd).2)
    leaf fr

/-- **The target of an owner of the route read word by word is its row read port by port** (Sections 13 and 14): its
target segments are those of its ports by key, and the runs of the owner have the values of the members threaded
through its recipe (`routeOwner_members_eval`). -/
theorem routeOwner_tgtRow [RT.PrincipalReaders] {p : MacroState}
    (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hout : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    {v : MacroVertex} (hv : v ∈ (𝔭).1.2.2) {recipe : Recipe} (hrc : v.1 = .inr recipe)
    (hkey : (recipe.segTgt 𝓢 𝓡𝓐).map segKey = (v.2.flatMap (portSegsAt 𝓢 𝓐)).map segKey)
    (ρ : H) (leaf fr : ℕ → (𝓡).M) :
    sideDenL 𝓡 𝒫 outP (addrLiftR outP) 𝓢 ρ (tgtPorts 𝓡𝓐 recipe) (memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) recipe 0 0 [])
        (AccTerm.eval leaf fr) =
      rowDenL 𝓡 𝒫 outP 𝓐 𝓅𝓁 (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1 (AccTerm.eval leaf fr) := by
  have hth := routeDeco_thread_group X hT hprobes typed hlabels v hv recipe hrc (𝓡).M leaf fr
  have hlen : (memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) recipe 0 0 []).length =
      (v.2.flatMap (portSegsAt 𝓢 𝓐)).length := by
    simpa using congrArg List.length hth
  have hPW : ∀ a, (segDecoWord 𝒫 (𝓢 a)).map Prod.fst = (𝒲).word a := fun a => by
    rw [routeSegWords X hT hprobes typed hlabels hLC a]
    exact word_eraseDecorated _ a
  refine (sideDenL_tgt_row_td (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv)
    (D₀ := D₀) (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ) (ws := 𝒲) (ra := 𝓡𝓐) (segs := 𝓢)
    (outP := outP) (X := routeEx X) (hout := hout) (hX := rfl) (hPW := hPW) (addr := 𝓐) (plR := 𝓅𝓁)
    (hpl := fun _ _ => rfl) (ev := AccTerm.eval leaf fr) (ρ := ρ) (r := recipe) (row := v.2)
    (ms := memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) recipe 0 0 []) (hkey := hkey) (hlen := hlen)).trans ?_
  exact rowDenL_congr (mr := 𝓡) (P := 𝒫) (outP := outP) (addr := 𝓐) (pl := 𝓅𝓁)
    (segs := fun e => segPairs (𝓢 (𝓐 e))) ρ (AccTerm.eval leaf fr) v.2 _ _
    (routeOwner_members_eval X hT hprobes typed hlabels hLC hpos hv hrc (𝓡).M leaf fr).symm

/-- **The ports of a node of the route are typed from their left lifts at its members** (Lemma 14.37): its node is an
initial node of the elimination at its frame base (`mem_nodesFromM_at`), typed at the lifts of its row
(`portsTypedL_routeNodes`) with its members reading only its variables (`elimInv_routeNodes`), and the members of its
runs have the values of the members read off the decorations at the typing flags (`routeNodePorts_eval`,
`nodePortsDeco_routeFlags_reset`). -/
theorem routeNode_segsTyped [RT.PrincipalReaders] {p : MacroState}
    (hT : TerminalState (routeTable X (routeTyping X)) p)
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
    (hout : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c)) :
    ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ∀ (leaf fr : ℕ → (𝓡).M), (AdmShift 𝓡 𝒜 b) (𝔩 v.2) (𝔑 v).1 leaf fr →
      ∀ (kk : ℕ) (q : ℕ × Bool) (ms : List AccTerm), v.2[kk]? = some q → ((𝔑 v).2.1)[kk]? = some ms →
        SegsTyped TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ 𝓈𝓉 (AccTerm.eval leaf fr)
          (permLift (portPermL outP 𝓐 q) (permLift (rowPermL outP 𝓐 (v.2.drop (kk + 1))) (𝔩 v.2)))
          (portSegsAt 𝓢 𝓐 q) ms := by
  intro b v hv hNB leaf fr hA kk q ms hq hms
  obtain ⟨fr0, hA0, rfl⟩ := hA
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
  rw [hlift] at hA0 ⊢
  have hA1 : AdmTD hτ outP (routeDecoTwist X TL hpos p) (routeDecoLift X TL hpos p v.2)
      (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).1 leaf fr0 := by
    show AdmTD hτ outP _ _ (routeDecoNodeW X hpos p v).1 leaf fr0
    exact hA0
  have hseg := segsTyped_of_portsTypedL (tl := tl) (loT := loT) (D₀ := D₀) (untyped := untyped) (hcount := hcount)
    (κ := κ) (routeEx X) rfl hout 𝓐 𝓢 hPL hmv hA1
  -- the members of the node have the values of the members of its runs
  have hvals : ((substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).2.1).map
      (List.map (AccTerm.eval leaf fr0)) =
      ((𝔑 v).2.1).map (List.map (AccTerm.eval leaf fun j => fr0 (j + b))) := by
    have e1 : (fun ms : List AccTerm => (ms.map (AccTerm.shiftFrame b')).map (AccTerm.eval leaf fr0)) =
        fun ms => ms.map (AccTerm.eval leaf fun j => fr0 (j + b)) := by
      funext ms
      rw [List.map_map]
      exact List.map_congr_left fun a _ => by rw [Function.comp_apply, AccTerm.eval_shiftFrame, hbase]
    have e2 := routeNodePorts_eval X hT hprobes typed hlabels v hv _ leaf (fun j => fr0 (j + b))
    show ((nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p)
      (respellState p) v).map (List.map (AccTerm.shiftFrame b'))).map (List.map (AccTerm.eval leaf fr0)) = _
    rw [List.map_map, show (List.map (AccTerm.eval leaf fr0) ∘ List.map (AccTerm.shiftFrame b')) =
      fun ms : List AccTerm => (ms.map (AccTerm.shiftFrame b')).map (AccTerm.eval leaf fr0) from rfl, e1,
      nodePortsDeco_routeFlags_reset X hT hprobes typed hlabels hLC hv]
    exact e2.symm
  have hl2 : (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).2.1.length = ((𝔑 v).2.1).length := by
    simpa using congrArg List.length hvals
  have hkk : kk < ((𝔑 v).2.1).length := (List.getElem?_eq_some_iff.mp hms).1
  have hms' : (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).2.1[kk]? =
      some ((substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).2.1[kk]'(hl2 ▸ hkk)) :=
    List.getElem?_eq_getElem _
  refine segsTyped_of_map_eq TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ 𝓈𝓉 _ _ _ _ _ _ ?_
    (hseg kk q _ hq hms')
  have e := congrArg (fun l => l[kk]?) hvals
  simp only [List.getElem?_map, hms', hms, Option.map_some, Option.some.injEq] at e
  exact e

/-- **The reads of an owner of the route read the positions of its row at its lift** (Section 13 and Lemma 14.37): its
ports are typed from their left lifts at its members (`routeNode_segsTyped`), they occur once, its start pieces at
most once, every read is read at a cut of its port, its row letters are letters of old names and so unsummed, and the
reads of its strand starts read their letters at the positions of the row (`nodeReadsL_td`). -/
theorem routeOwner_readsY [RT.PrincipalReaders] {p : MacroState}
    (hT : TerminalState (routeTable X (routeTyping X)) p)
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
    (hsmR : ∀ a, RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false → sm a = false) :
    ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 →
        (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr → 𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
          y = y.take (nVars (ℭ recipe)) ++ (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y ∧
          ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
            (Y st).length =
              nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st) (readPieceOf 𝓁 𝑒 st) v.2) ∧
            ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st) (readPieceOf 𝓁 𝑒 st) v.2)
              (Y st) ((rowWord 𝒲 𝓐 v.2).map (routeEx X).letterOf)
              (rowDenL 𝓡 𝒫 outP 𝓐 𝓅𝓁 (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1 (AccTerm.eval leaf fr)) := by
  intro b v hv hNB recipe hrc ρ leaf fr y hρ hA hR hC
  subst hρ
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hTyp := routeNode_segsTyped (X := X) (TL := TL) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
    (untyped := untyped) (hcount := hcount) (κ := κ) (outP := outP) hT hprobes typed hlabels hLC hshp hcups hpos a₀
    hmate hdual hσ hstrand hcur hout b v hv hNB leaf fr hA
  have hth := routeDeco_thread_group X hT hprobes typed hlabels v hv recipe hrc (𝓡).M leaf fr
  have hlenM : (memOut 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) recipe 0 0 []).length =
      (v.2.flatMap (portSegsAt 𝓢 𝓐)).length := by
    simpa using congrArg List.length hth
  have hsm : ∀ a ∈ (rowWord 𝒲 𝓐 v.2).map (routeEx X).letterOf, sm a = false := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
    exact hsmR _ (routeSm_of_readL X (routeReadL_lo X (routeDeco_portsOld X hT hprobes v hv q hq x hxq)))
  have hnd : v.2.Nodup := (List.nodup_flatMap.mp (ports_nodup_of_opposite _ hT'.wellFormed hT'.opposite)).1 v hv
  have hSL : ∀ q ∈ v.2, ∀ (lam : H) (ms : List AccTerm), (portSegsAt 𝓢 𝓐 q).length = ms.length →
      SelWord.letters ((𝓡).den 𝒫 ((permLift (portPermL outP 𝓐 q) lam : H))
        ((segSel (R := routeRd X) (portSegsAt 𝓢 𝓐 q) ms).map (AccTerm.eval leaf fr))) =
        TL.word ((portWordAt 𝒲 (portAt 𝓐 q)).map (routeEx X).letterOf) (permLift (portPermL outP 𝓐 q) lam) := by
    intro q hq lam ms hms
    have h := hletters lam q (ms.map (AccTerm.eval leaf fr))
      (by rw [List.length_map, ReplayDeco.segsOf_eq, ← hms]; simp [segPairs, length_portSegsAt])
    rw [show (routeDeco X p).segsOf (respellState p) = fun e => segPairs (𝓢 (𝓐 e)) from rfl,
      runSel_eq_segSel] at h
    rw [segSel_map]
    exact h
  obtain ⟨kind, row⟩ := v
  obtain rfl : kind = .inr recipe := hrc
  have hl : List.Forall₂ (fun q ms => (portSegsAt 𝓢 𝓐 q).length = ms.length) row
      (ownerMembers 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 (.inr recipe, row)) (𝒸𝓋 (.inr recipe, row)) 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) recipe row) :=
    forall₂_flip_length (forall₂_enterFrames (portSegsAt 𝓢 𝓐) (decoRd 𝓷𝓽 𝔇 𝔭) 0 row _
      (forall₂_splitRuns (portSegsAt 𝓢 𝓐) row _ hlenM))
  exact nodeReadsL_td TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ 𝓈𝓉 code I (routeEx X) hout 𝓐 𝓢
    row 𝑠 𝓁 𝑒 𝓔₀ (ℭ recipe) _ hl hnd
    (((startPieces_readLabels_nodup _ _ (respellState p) hT'.history.nodup).of_map _).filter _)
    (fun st hst _ => routeDeco_readCuts X hT hprobes st hst) sm hsm (𝔩 row) leaf fr y hSL hTyp hR hC

/-- **The atoms of an owner of the route have their facts at its occurrences and read caps** (Lemmas 14.36 and 14.37):
its occurrences of list `0` read unsummed inputs and its decoders pass summed legs (`hocc`, `hdec`); a read cap with a
cut or off the rail words is off the rail words (`routeDeco_cutRail`), reads unsummed letters
(`routeDecoCap_unsummed`), and the members of its two halves agree off its cuts: the members threaded to its legs are
the decorations of its segments and of their duals (`DecoThreadIn`), which agree off the cuts (`CapsDual`), its word
being pure and off the rails (`capMirror_atom`). -/
theorem routeOwner_atomFacts {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p)
    (hsmR : ∀ a, RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false → sm a = false)
    {v : MacroVertex} (hv : v ∈ (𝔭).1.2.2) {recipe : Recipe} (hrc : v.1 = .inr recipe)
    (hW : WordsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 recipe)
    (hocc : ∀ c ∈ recipeTriples recipe, (𝓷𝓽).listOne c.1 = false → ∀ k,
      (𝓷𝓽).occOf c.1 ((𝒲).word (𝓡𝓐 c.2.1)) ((𝒲).word (𝓡𝓐 c.2.2)) = some k →
        ∀ a ∈ (routeRd X).signature.input k, sm a = false)
    (hdec : ∀ c ∈ recipeTriples recipe, ∀ k r', (𝓷𝓽).occOf c.1 ((𝒲).word (𝓡𝓐 c.2.1)) ((𝒲).word (𝓡𝓐 c.2.2)) = some k →
      decoderLeg 𝓷𝓽 𝒲 c.1 (𝓡𝓐 c.2.2) k = some r' →
        ∀ a ∈ ((routeRd X).signature.output k).drop ((routeRd X).signature.output k).dropLast.length, sm a = true)
    (ρ : H) (leaf fr : ℕ → (𝓡).M) :
    AtAtomsL outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
      (fun _ r _ _ ms =>
        (∀ l s t k, r = .coupon l s t → (𝓷𝓽).listOne l = false →
          (𝓷𝓽).occOf l ((𝒲).word (𝓡𝓐 s)) ((𝒲).word (𝓡𝓐 t)) = some k →
            ∀ a ∈ (routeRd X).signature.input k, sm a = false) ∧
        (∀ l s t k r', r = .coupon l s t → (𝓷𝓽).occOf l ((𝒲).word (𝓡𝓐 s)) ((𝒲).word (𝓡𝓐 t)) = some k →
          decoderLeg 𝓷𝓽 𝒲 l (𝓡𝓐 t) k = some r' →
            ∀ a ∈ ((routeRd X).signature.output k).drop ((routeRd X).signature.output k).dropLast.length,
              sm a = true) ∧
        (∀ w, r = .cap w → (𝓒 w ≠ [] ∨ railWord (routeRail X) (portWordAt 𝒲 (𝓡𝓐 w, false)) = false) →
          railWord (routeRail X) (portWordAt 𝒲 (𝓡𝓐 w, false)) = false ∧
            (∀ a ∈ (WordNode.dualWord (portWordAt 𝒲 (𝓡𝓐 w, false)) ++ portWordAt 𝒲 (𝓡𝓐 w, false)).map
              (routeEx X).letterOf, sm a = false) ∧
            ∀ i < (𝓢 (𝓡𝓐 w)).length, i ∉ (𝓒 w).map Prod.fst →
              AccTerm.eval leaf fr ((ms.take (𝓢 (𝓡𝓐 w)).length).getD ((𝓢 (𝓡𝓐 w)).length - 1 - i) .one) =
                AccTerm.eval leaf fr ((ms.drop (𝓢 (𝓡𝓐 w)).length).getD i .one)))
      ρ recipe 0 0 [] := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  refine atAtomsL_of_inv outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun _ r _ _ ms =>
          (∀ l s t k, r = .coupon l s t → (𝓷𝓽).listOne l = false →
            (𝓷𝓽).occOf l ((𝒲).word (𝓡𝓐 s)) ((𝒲).word (𝓡𝓐 t)) = some k →
              ∀ a ∈ (routeRd X).signature.input k, sm a = false) ∧
          (∀ l s t k r', r = .coupon l s t → (𝓷𝓽).occOf l ((𝒲).word (𝓡𝓐 s)) ((𝒲).word (𝓡𝓐 t)) = some k →
            decoderLeg 𝓷𝓽 𝒲 l (𝓡𝓐 t) k = some r' →
              ∀ a ∈ ((routeRd X).signature.output k).drop ((routeRd X).signature.output k).dropLast.length,
                sm a = true) ∧
          (∀ w, r = .cap w → (𝓒 w ≠ [] ∨ railWord (routeRail X) (portWordAt 𝒲 (𝓡𝓐 w, false)) = false) →
            railWord (routeRail X) (portWordAt 𝒲 (𝓡𝓐 w, false)) = false ∧
              (∀ a ∈ (WordNode.dualWord (portWordAt 𝒲 (𝓡𝓐 w, false)) ++ portWordAt 𝒲 (𝓡𝓐 w, false)).map
                (routeEx X).letterOf, sm a = false) ∧
              ∀ i < (𝓢 (𝓡𝓐 w)).length, i ∉ (𝓒 w).map Prod.fst →
                AccTerm.eval leaf fr ((ms.take (𝓢 (𝓡𝓐 w)).length).getD ((𝓢 (𝓡𝓐 w)).length - 1 - i) .one) =
                  AccTerm.eval leaf fr ((ms.drop (𝓢 (𝓡𝓐 w)).length).getD i .one)))
    (fun _ r offW offV ms => DecoThreadIn 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 ((𝔇).memOf 𝔭 v) (𝒸𝓌 v) (𝒸𝓋 v) (routeRail X) r offW offV ms ∧
      CapsDual 𝒲 𝓡𝓐 𝓒 𝓢 ((𝔇).memOf 𝔭 v) (routeRail X) r ∧ WordsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 r ∧
      (∀ w ∈ Expr.capAddrs r, w ∈ Expr.capAddrs recipe) ∧ ∀ c ∈ recipeTriples r, c ∈ recipeTriples recipe)
    (fun _ f g _ _ _ h => ⟨⟨h.1.1, h.2.1.1, h.2.2.1.1, fun w hw => h.2.2.2.1 w (List.mem_append_left _ hw),
        fun c hc => h.2.2.2.2 c (List.mem_append_left _ hc)⟩,
      ⟨h.1.2, h.2.1.2, h.2.2.1.2.1, fun w hw => h.2.2.2.1 w (List.mem_append_right _ hw),
        fun c hc => h.2.2.2.2 c (List.mem_append_right _ hc)⟩⟩)
    (fun _ f g _ _ _ h => ⟨⟨h.1.1, h.2.1.1, h.2.2.1.1, fun w hw => h.2.2.2.1 w (List.mem_append_left _ hw),
        fun c hc => h.2.2.2.2 c (List.mem_append_left _ hc)⟩,
      ⟨h.1.2, h.2.1.2, h.2.2.1.2, fun w hw => h.2.2.2.1 w (List.mem_append_right _ hw),
        fun c hc => h.2.2.2.2 c (List.mem_append_right _ hc)⟩⟩)
    (fun _ r _ _ ms _ _ h => ?_) ρ recipe 0 0 []
    ⟨hL.threadIn v hv recipe hrc, hL.dual v hv recipe hrc, hW, fun _ hw => hw, fun _ hc => hc⟩
  obtain ⟨ht, hd, hw, hca, htr⟩ := h
  refine ⟨fun l s t k hr hL0 hk => ?_, fun l s t k r' hr hk hdl => ?_, fun w hr hdisj => ?_⟩
  · subst hr
    exact hocc (l, s, t) (htr _ (List.mem_singleton_self _)) hL0 k hk
  · subst hr
    exact hdec (l, s, t) (htr _ (List.mem_singleton_self _)) k r' hk hdl
  · subst hr
    have hw0 : w ∈ Expr.capAddrs recipe := hca w (List.mem_singleton_self w)
    have hrail : railWord (routeRail X) (portWordAt 𝒲 (𝓡𝓐 w, false)) = false := by
      rcases hdisj with h | h
      · exact routeDeco_cutRail X p w h
      · exact h
    have hun := routeDecoCap_unsummed X hT hshp v hv recipe hrc w hw0 hrail
    refine ⟨hrail, fun a ha => hsmR a (hun a ha), ?_⟩
    have hpure := RouteOwnerShapes.pureCaps_respell hshp hT.wellFormed.recipes v hv recipe hrc
    have hwa : w ∈ recipeAddrs (respellState p) := recipeAddrs_of_owner hv hrc (Expr.capAddrs_sub recipe w hw0)
    have hword : portWordAt 𝒲 (𝓡𝓐 w, false) = (respellState p).1.1.word w := by
      unfold portWordAt
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact words_derivedRa _ _ hwa
    have hoff0 := PureWord.off_of_railWord (Expr.pureCaps_iff.mp hpure w hw0) (by rw [← hword]; exact hrail)
    have hoff : ∀ x ∈ (𝒲).word (𝓡𝓐 w), routeRail X x = false := fun x hx =>
      hoff0 x (by rw [← hword]; simpa [portWordAt] using hx)
    exact capMirror_atom 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 hws hw (routeRail X) hoff ((𝔇).memOf 𝔭 v) ms leaf fr
      (fun i hi hr => ht leaf fr i hi hr) (fun i hi hc hr => hd i hi hc hr leaf fr)

without_info_trees
open scoped Notation.𝒫ℛ

/-- **The owners of the route flow off their cut pairs at their lifts with their targets their rows** (Section 13 and
Lemmas 14.36 and 14.37; the premise `hownerS` of `compatZ_routeS`): the oracle of an owner fits its node
(`oracleFitsL_ownerTD`); its target letters are letters of old names, unsummed; its recipe flows off its cut pairs
(`recipeFlowsFL_owner_td`) under the invariant of its permutations and leaves (`permsL_of_withReads`,
`leavesL_of_withReads`, `leavesL_td`) and the invariant `OwnerJL`: the oracle reads the recipe
(`recipeOracleL_owner`), its carried positions hold their slots (`carriedSlotsYL_of_carried` at its sides typed,
`sidesTypedLL_at`), the tuple reaches past its variables (`nVars_recipe_le`), its cut pairs are its own, and its atoms
have their facts (`routeOwner_atomFacts`, the tables fitting by `routeOwner_tableFitL`, flowing, and reading their
read and fresh pieces at the positions of their sides by `atAtomsL_tableReadsL`, the segments of the recipe words
being one letter each); its source is empty (`src_empty_td`), its target is its row (`routeOwner_tgtRow`) and its
reads read the positions of its row (`routeOwner_readsY`). -/
theorem routeOwner_flowS [RT.PrincipalReaders] {p : MacroState}
    (hT : TerminalState (routeTable X (routeTyping X)) p)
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
    (hin : ∀ c, inProgram c = wordPerm TL.σ (inLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    (hout : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) ((routeDeco X p).words (respellState p)) c))
    (hletters : RunLettersL TL (routeEx X) 𝒲 𝒫 𝓡 outP 𝓅𝓁 ((routeDeco X p).segsOf 𝔭) 𝓐)
    (hsmR : ∀ a, RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false → sm a = false)
    (hact1 : ∀ t, act t 1 = 1) (hlt : ∀ x l, loT (tl x l) = TL.lo l ((routeEx X).letterOf x))
    (hunlo : ∀ l a, untyped (TL.lo l a) = a) (hrl : ∀ a, (𝓷𝓽).readLetter a = (routeEx X).letterOf a)
    (hD : (𝓡).DualLaw) (hS : (𝓡).StepDual) (hw0 : ∀ lam J, 𝓦 lam J (.lit []) = [])
    (hwcup : ∀ lam q σ, 𝓦 lam (.cup q) σ = (𝓡).den 𝒫 (cupCapLift outP lam (.cup q) : H) σ)
    (hwcap : ∀ lam q σ, 𝓦 lam (.cap q) σ = (𝓡).den 𝒫 (cupCapLift outP lam (.cap q) : H) σ)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) (𝒯𝒱 𝔭 v) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (hperm : ∀ v ∈ (respellState p).1.2.2, PermsL inProgram outP (nodeExprReadsC (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) v))
    (hsideH : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH TL (routeEx X).letterOf 𝓈𝓉 (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [])
    (hdec : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, ∀ k r',
      (𝓷𝓽).occOf c.1 ((𝒲).word (𝓡𝓐 c.2.1)) ((𝒲).word (𝓡𝓐 c.2.2)) = some k →
      decoderLeg 𝓷𝓽 𝒲 c.1 (𝓡𝓐 c.2.2) k = some r' →
        ∀ a ∈ ((routeRd X).signature.output k).drop ((routeRd X).signature.output k).dropLast.length, sm a = true)
    (htabFlow : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M), AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      AtAtomsL outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (TableFlowAtL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm 𝓷𝓽 𝓡𝓐 𝓒 𝓢
          (𝒸𝓌 v) (𝒸𝓋 v) (𝒯𝒱 𝔭 v) 𝓡 𝒫 (addrLiftR outP) 𝓦 (AccTerm.eval leaf fr)) (𝔩 v.2) recipe 0 0 [])
    (hRU : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → CExpr.ReadsUnsummed (routeEx X) 𝒲 sm (ℭ recipe)) :
    ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (ℭ recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) 𝓅𝓁 (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) 𝓅𝓁 (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (ℭ recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y) := by
  intro b v hv hNB recipe hrc
  obtain ⟨hW, hA, hsrc, hkey⟩ := howner v hv recipe hrc
  have hcr := hcapR v hv recipe hrc
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hPW : ∀ a, (segDecoWord 𝒫 (𝓢 a)).map Prod.fst = (𝒲).word a := fun a => by
    rw [routeSegWords X hT hprobes typed hlabels hLC a]
    exact hws a
  have hlet : sideLetters (routeEx X) 𝒲 (tgtPorts 𝓡𝓐 recipe) = (rowWord 𝒲 𝓐 v.2).map (routeEx X).letterOf :=
    sideLetters_tgt_row 𝒫 𝓢 (routeEx X) 𝒲 𝓡𝓐 hPW 𝓐 recipe v.2 hkey
  have hsmRow : ∀ a ∈ (rowWord 𝒲 𝓐 v.2).map (routeEx X).letterOf, sm a = false := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
    exact hsmR _ (routeSm_of_readL X (routeReadL_lo X (routeDeco_portsOld X hT hprobes v hv q hq x hxq)))
  have hx : (𝔑 v).1 = withReads 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 (ℭ recipe) :=
    congrArg (withReads 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠) (nodeExprC_owner 𝓷𝓽 (routeTable X (routeTyping X)) (𝔇).progOf (𝔇).addrOf
      (𝔇).raOf (𝔇).cutsAt 𝔭 v recipe hrc)
  have hx2 : (𝔑 v).2.2.1 = passTurns 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (𝒯𝒱 𝔭 v) (routeRail X) recipe 0 0 [] := by
    obtain ⟨kind, row⟩ := v
    obtain rfl : kind = .inr recipe := hrc
    rfl
  have hcp : routeCutPairs X letterCup p v =
      passCuts 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (routeEx X) letterCup recipe 0 0 0 [] := by
    obtain ⟨kind, row⟩ := v
    obtain rfl : kind = .inr recipe := hrc
    rfl
  have hone := (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes.oneLetter
  have h1 : ∀ c ∈ recipeTriples recipe,
      (∀ σ ∈ 𝓢 (𝓡𝓐 c.2.1), (𝒫).len σ.1 = 1) ∧ ∀ σ ∈ 𝓢 (𝓡𝓐 c.2.2), (𝒫).len σ.1 = 1 := by
    intro c hc
    obtain ⟨hs, ht⟩ := recipeTriples_addresses recipe c hc
    refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
    · obtain ⟨u, hu⟩ := hone v hv recipe hrc _ hs σ hσ
      exact (congrArg List.length (word_of_node_letter hu)).trans rfl
    · obtain ⟨u, hu⟩ := hone v hv recipe hrc _ ht σ hσ
      exact (congrArg List.length (word_of_node_letter hu)).trans rfl
  have htabFit := fun (ev : AccTerm → (𝓡).M) (ρ : H) => routeOwner_tableFitL (X := X) (TL := TL) (tl := tl)
    (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (outP := outP)
    (wp := wp) (letterCup := letterCup) hT hprobes typed hlabels hLC hpos hv hrc ev ρ
  refine ⟨fun ρ leaf fr _ _ => ?_, fun a ha => ?_, fun ρ leaf fr y hρ hA' hR hC => ?_⟩
  · -- the oracle fits the node
    exact oracleFitsL_ownerTD
      (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
      (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
      (inProgram := inProgram) (outP := outP) (X := routeEx X) (ws := 𝒲) (letterCup := letterCup) (NT := 𝓷𝓽) (ra := 𝓡𝓐)
      (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v) (cv := 𝒸𝓋 v) (tabV := 𝒯𝒱 𝔭 v) (rail := routeRail X) (carries := 𝒦)
      (TableOK := TableOK) (wv := 𝓦) hlt rfl hws hin hout hw0 hwcup hwcap 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 recipe (𝔑 v) hx hx2 hsrc
      hW hA hcr ρ leaf fr (htabFit _ ρ)
  · -- the target letters are unsummed
    rw [hlet] at ha
    exact hsmRow a ha
  · subst hρ
    have hA2 := hA'
    obtain ⟨fr0, hA0, -⟩ := hA2
    have hRy : y.length = nVars (withReads 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 (ℭ recipe)) := by
      rw [← hx]
      exact hR.1
    -- the invariant of the permutations and the leaves
    have hlv := leavesL_td hτ code (routeDecoTwist X TL hpos p) hin hout hR hA0
    have hI : OwnerInvL inProgram outP 𝒲 𝓷𝓽 𝓡𝓐 𝓒 code leaf y (𝔩 v.2) recipe 0 0 0 [] :=
      And.intro (permsL_of_withReads inProgram outP 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 (ℭ recipe) (by erw [← hx]; exact hperm v hv))
        (by
          rw [List.drop_zero]
          exact leavesL_of_withReads inProgram outP code leaf 𝓁 𝑒 𝓔₀ 𝓐 v.2 0 (𝔩 v.2) 𝑠 (ℭ recipe) y hRy
            (by erw [← hx]; exact hlv))
    -- the node is in order
    have hN := recipeNodeOKL_ownerTD
      (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
      (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
      (inProgram := inProgram) (outP := outP) (X := routeEx X) (ws := 𝒲) (letterCup := letterCup) (NT := 𝓷𝓽) (ra := 𝓡𝓐)
      (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v) (cv := 𝒸𝓋 v) (tabV := 𝒯𝒱 𝔭 v) (rail := routeRail X) (carries := 𝒦)
      (TableOK := TableOK) (wv := 𝓦) hlt rfl hws hin hout hw0 hwcup hwcap 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 recipe (𝔑 v) hx hx2 hsrc
      hW hA hcr (𝔩 v.2) leaf fr (htabFit _ _)
    -- the oracle reads the recipe and the carried positions hold their slots
    have hO := recipeOracleL_owner
      (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
      (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
      (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐) (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v) (cv := 𝒸𝓋 v) (outP := outP)
      (tabV := 𝒯𝒱 𝔭 v) (rail := routeRail X) 𝓦 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 recipe (𝔑 v) hx hx2 (𝔩 v.2) leaf fr
    have hside := sidesTypedLL_at
      (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
      (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
      (st := 𝓈𝓉) (X := routeEx X) (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐) (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v)
      (cv := 𝒸𝓋 v) (outP := outP) rfl hout leaf fr recipe (𝔩 v.2) 0 0 []
      (hsideH b v hv hNB recipe hrc leaf fr hA')
    have hCS := carriedSlotsYL_of_carried
      (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
      (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
      (st := 𝓈𝓉) (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐) (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v) (cv := 𝒸𝓋 v)
      (outP := outP) (pl := capLiftR outP) (tabV := 𝒯𝒱 𝔭 v) (rail := routeRail X) (X := routeEx X) (carries := 𝒦)
      (TableOK := TableOK) I (fun _ _ => rfl) (AccTerm.eval leaf fr) y (𝔩 v.2) (𝔑 v).1 recipe hW hA
      (by rw [hsrc]; rfl) hside (fun e he => hC e (List.mem_append_left _ he))
    have hlen := nVars_recipe_le (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐) (cutsAt := 𝓒) 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 recipe y hRy
    -- the facts of the atoms
    have hAll := atAtomsL_and outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) _ _ (𝔩 v.2) recipe 0 0 []
      (routeOwner_atomFacts (X := X) (TL := TL) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
        (untyped := untyped) (hcount := hcount) (κ := κ) (outP := outP) (sm := sm) hT hprobes typed hlabels hLC
        hshp hsmR hv hrc hW (fun c hc hL0 k hk a ha =>
          occInputs_unsummed (routeEx X) 𝒲 sm 𝓷𝓽 𝓡𝓐 𝓒 recipe (hRU v hv recipe hrc) c hc hL0 k hk a ha)
        (hdec v hv recipe hrc) (𝔩 v.2) leaf fr)
      (atAtomsL_and outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) _ _ (𝔩 v.2) recipe 0 0 []
        (atAtomsL_and outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) _ _ (𝔩 v.2) recipe 0 0 [] (htabFit (AccTerm.eval leaf fr) _)
          (htabFlow b v hv hNB recipe hrc leaf fr hA'))
        (atAtomsL_tableReadsL (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv)
          (D₀ := D₀) (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ) (NT := 𝓷𝓽) (ws := 𝒲) (ra := 𝓡𝓐)
          (cutsAt := 𝓒) (segs := 𝓢) (cw := 𝒸𝓌 v) (cv := 𝒸𝓋 v) (outP := outP) (X := routeEx X) (sm := sm) hrl y
          (AccTerm.eval leaf fr) letterCup 𝒦 (nodeOL 𝓡 outP 𝓦 (𝔩 v.2) leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) (𝒯𝒱 𝔭 v) (routeRail X) TableOK recipe h1 (𝔩 v.2) recipe
          0 0 [] (fun _ hc => hc) hN hCS hlen (hRU v hv recipe hrc)))
    have hflows : RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
        ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP)
        (AccTerm.eval leaf fr) y (nodeOL 𝓡 outP 𝓦 (𝔩 v.2) leaf fr (𝔑 v)) (𝔩 v.2) recipe 0 0 0 [] := by
      refine recipeFlowsFL_owner_td
        (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
        (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
        (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (X := routeEx X) (ws := 𝒲) (letterCup := letterCup)
        (couponOutL := couponOutL) (carries := 𝒦) (tabC := tabC) (tabF := tabF) (sm := sm)
        (free := (routeCutPairs X letterCup p v).map Prod.snd) (NT := 𝓷𝓽) (ra := 𝓡𝓐) (cutsAt := 𝓒) (segs := 𝓢)
        (cw := 𝒸𝓌 v) (cv := 𝒸𝓋 v) (tabV := 𝒯𝒱 𝔭 v) (rail := routeRail X) (TableOK := TableOK) (wv := 𝓦) (y := y)
        (O := nodeOL 𝓡 outP 𝓦 (𝔩 v.2) leaf fr (𝔑 v)) hact1 hlt hunlo hin hout rfl hws hrl hPW hD hS hw0 hwcup hwcap
        couponLettersL leaf fr (𝔩 v.2) recipe hN hI hcr ?_
      show _ ∧ _ ∧ _ ∧ _ ∧ _
      refine ⟨hO, hCS, hlen, fun p' hp' => by rw [hcp]; exact List.mem_map_of_mem hp', ?_⟩
      refine atAtomsL_mono outP 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) _ _ ?_ (𝔩 v.2) recipe 0 0 [] hAll
      intro _ _ _ _ _ _ _ h
      show _ ∧ _ ∧ _ ∧ _
      exact ⟨h.1.1, h.1.2.1, h.1.2.2, fun l s t hr hL => ⟨h.2.1.1, h.2.1.2, h.2.2 l s t hr hL⟩⟩
    -- the reads of the owner
    obtain ⟨Y, hy, hY⟩ := routeOwner_readsY (X := X) (TL := TL) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv)
      (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (code := code) (outP := outP) (sm := sm) hT hprobes
      typed hlabels hLC hshp hcups hpos a₀ hmate hdual hσ hstrand hcur I hout hletters hsmR b v hv hNB recipe hrc
      (𝔩 v.2) leaf fr y rfl hA' hR (fun e he => hC e (List.mem_append_right _ he))
    have hsrc2 := src_empty_td
      (T := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
      (untyped := untyped) (hcount := hcount) (P := 𝒫) (κ := κ)
      (ws := 𝒲) (ra := 𝓡𝓐) (segs := 𝓢) (outP := outP) (X := routeEx X) hPW recipe hsrc (AccTerm.eval leaf fr) (𝔩 v.2)
    refine ⟨hflows, by omega, hsrc2.1, hsrc2.2, ?_, Y, fun st hst hin' => ?_, hy⟩
    · exact routeOwner_tgtRow (X := X) (TL := TL) (tl := tl) (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀)
        (untyped := untyped) (hcount := hcount) (κ := κ) (outP := outP) hT hprobes typed hlabels hLC hpos hout hv
        hrc hkey (𝔩 v.2) leaf fr
    · rw [hlet]
      exact hY st hst hin'

end Route

end SymPlGH.Record.Direct
