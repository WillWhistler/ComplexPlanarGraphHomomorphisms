module

public import SymPlGH.Even.Direct.Elim.ElimOwnerSidesTerminal
public import SymPlGH.Even.Direct.Cut.CutStartInner
public import SymPlGH.Even.Direct.Lifted.LiftedLiveFinal
public import SymPlGH.Even.Direct.Lifted.LiftedRouteReads
public import SymPlGH.Even.Direct.Lifted.LiftedLiveRouteInstance
public import SymPlGH.Even.Direct.TD.TDCarriedTyping
public import SymPlGH.Even.Direct.Route.RouteTypingNodup
public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The sides of the atoms of the owners of the route typed at the lifts of the elimination

Lemma 12.1 and Section 14, at the typed datum (Lemma 14.37).

The vertex `i` of a state has its instrumented node among the instrumented nodes, its frames placed after the frames of
the vertices before it (`mem_nodesFromM_at`); the members of the runs of the decorated replay have one member per
segment at all flags, so the frames before a vertex do not depend on the flags (`nodeFrameBase_nodePortsDeco`).

At an owner of the respelled terminal state of the route, read at the right lift of its row in the elimination, at
leaves at the twists of their occurrences and at the frames of the elimination placed after the frames of the earlier
vertices, the sides of the atoms are typed (`routeOwner_sidesTypedH`): the owner values are carried along its strands
(`sidesTypedH_terminal`), the anchors of its cut strands are entering targets or inner starts
(`ownerAnchors_terminal`); an inner start reads its start reader at the lift of the node (`readsAt_routeNodes`,
`endTyped_ownerInner`); an entering target is typed by the run of its port (`portsTypedL_routeNodes`), whose member is
the owner value of the target (`routeOwner_members`); and a letter on the rails is typed at every lift by the start
reader of its label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The node of a vertex at its frame base -/

section Nodes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks)

/-- **The vertex `i` of a list has its instrumented node among the instrumented nodes**, its frames placed after the
frames of the vertices before it. -/
theorem mem_nodesFromM_at (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex) (i : ℕ) (hi : i < vs.length)
    (v : MacroVertex), vs[i] = v →
    (v.2, (substW (AccTerm.shiftFrame (nodeFrameBase nodePorts p base vs i))
        (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v), nodeMarks p v)) ∈
      nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks p base vs
  | _, [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | base, u :: vs, 0, _, v, hv => by
      have hb : nodeFrameBase nodePorts p base (u :: vs) 0 = base := by simp [nodeFrameBase]
      have hu : u = v := hv
      subst hu
      rw [hb]
      simp only [nodesFromM, nodesFrom, List.zipWith_cons_cons]
      exact List.mem_cons_self
  | base, u :: vs, i + 1, hi, v, hv => by
      have h := mem_nodesFromM_at p (base + ((nodePorts p u).map List.length).sum) vs i
        (Nat.lt_of_succ_lt_succ hi) v hv
      have hb : nodeFrameBase nodePorts p (base + ((nodePorts p u).map List.length).sum) vs i =
          nodeFrameBase nodePorts p base (u :: vs) (i + 1) := by
        simp [nodeFrameBase, List.take_succ_cons, Nat.add_assoc]
      rw [hb] at h
      simp only [nodesFromM, nodesFrom, List.zipWith_cons_cons] at h ⊢
      exact List.mem_cons_of_mem _ h

end Nodes

section Bases

/-- Lists of lists related to a list by their lengths have the lengths of the list. -/
theorem map_length_of_forall₂ {α β : Type} (f : α → ℕ) {l : List α} {m : List (List β)}
    (h : List.Forall₂ (fun q ms => ms.length = f q) l m) : m.map List.length = l.map f := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, show _ = f _ from h]

/-- **The frames before a vertex do not depend on the flags of the read runs**: the runs of the ports of the decorated
replay have one member per segment at all flags. -/
theorem nodeFrameBase_nodePortsDeco (Dd : ReplayDeco) (rd rd' : MacroState → ℕ × Bool → List Bool) (p : MacroState)
    (base : ℕ) (vs : List MacroVertex) (i : ℕ) :
    nodeFrameBase (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rd) p base vs i =
      nodeFrameBase (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rd') p base vs i := by
  have h : ∀ (r : MacroState → ℕ × Bool → List Bool) (w : MacroVertex),
      (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf r p w).map List.length =
        w.2.map fun q => (Dd.segsOf p q.1).length :=
    fun r w => map_length_of_forall₂ (fun (q : ℕ × Bool) => (Dd.segsOf p q.1).length) (lens_nodePortsDecoF Dd r p w)
  simp only [nodeFrameBase, h]

end Bases

/-! ## The sides of the owners of the route -/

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
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))
  (TL : LiftedLetters RT (routeRd X).letters H) (lo : Letter → Fin (routeRd X).letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
  {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (st : ℕ × ℕ → H × Fin (routeRd X).letters) (outP : CExpr (routeRd X).signature → H) (ν : ℕ → H)

open scoped Notation.𝔇 Notation.𝔭 Notation.𝓷𝓽 Notation.𝒲 Notation.calP Notation.𝓢 Notation.𝓐 Notation.𝓡𝓐 Notation.𝓒
  Notation.𝒸𝓌 Notation.𝒸𝓋 Notation.𝓡 Notation.𝒜 Notation.𝔑 Notation.𝔩 Notation.𝓈𝓉_2
set_option hygiene false in
local notation "𝓡𝓓" => CutGraph.termDeco (routeTableSide X).NT (routeTableSide X).NT.listOne
  (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
  (respellState p)
set_option hygiene false in
local notation "𝓃𝓅" => nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf
  (routeDecoFlags X p) (respellState p)

/-- **The sides of the atoms of an owner of the route are typed at the lift of its row in the elimination**
(Lemmas 12.1 and 14.37; the hypothesis `hsideH` of the route): at a vertex
`v` of the respelled terminal state with the base `b` of its frames, read at the leaves at the twists of their
occurrences and the frames at their twists in the elimination placed after `b`, with the start readers of the compiled
state of the decorated replay. The owner values are carried along the strands of the owner from the anchors of its cut
strands; an inner start reads its start reader at the lift of the node; an entering target is typed by the run of its
port, whose member is the owner value of the target; a letter on the rails is typed at every lift by the start reader
of its label, which reads the sort of the letter at every lift (`hrailSt`). -/
theorem routeOwner_sidesTypedH {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hlo : lo = (routeEx X).letterOf) (hst : st = 𝓈𝓉) (hν : ν = routeDecoTwist X TL hpos p)
    (houtP : ∀ c, outP c = wordPerm TL.σ (outLettersC (routeEx X) 𝒲 c))
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → TL.σ j = 1)
    (hstrand : ∀ s b, TL.σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand s, b)) = 1)
    (hcur : ∀ M, (routeTyping X).cur M → TL.σ ((routeEx X).letterOf (M, false)) = 1)
    (hrailSt : ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt 𝒫 j b, routeRail X u.1 = true → ∀ m w : H,
      RT.letterSort (TL.lo w (st u.2.1).2) = RT.letterSort (TL.lo m ((routeEx X).letterOf u.1))) :
    ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH TL lo st (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [] := by
  subst hlo
  subst hst
  subst hν
  intro b v hv hNB recipe hrc leaf fr hA
  obtain ⟨i, hi, hvi, hb0⟩ := hNB
  obtain ⟨fr0, ⟨htw, hfr0⟩, rfl⟩ := hA
  -- the facts of the respelled terminal state and of the owner
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hOnce := hB.once v hv recipe hrc
  have hws : ∀ a, ((routeDecoProg X p).word a).map Prod.fst = (routeDecoWords X p).word a :=
    fun a => word_eraseDecorated _ a
  have F := (ownerLiveFacts_route X hT hprobes typed hlabels hLC hshp (routeLetterCup X) (fun _ _ _ _ _ _ => none)
    (fun _ => rfl) (fun v' _ r' _ => recipeCapsRead_datumExpansionAt _ _ _ _ _ _ _ r')
    (routeOccTarget_offRail X hT hprobes typed hlabels hshp)
    (routeDeco_inputUnit X hT hprobes typed hlabels hLC) v hv recipe hrc).start
  have hS := ownerWalkShape_route X hT hprobes typed hlabels hLC hshp TL hv hrc
    (routeOwner_tabJoined X hT hprobes typed hlabels hLC hshp TL hmate hcur hstrand hv hrc)
    (leavesUntwisted_recipeC TL (routeEx X) (routeDecoWords X p) (routeTableSide X).NT
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) hmate recipe
      (routeOwner_tablesUntwisted X hT typed TL hmate hcur hstrand hv hrc))
  have houtPC : outP = outPC TL (routeEx X) 𝒲 := funext fun c => houtP c
  -- the lift of the elimination of the route is that of the instrumented nodes of the decorated replay
  have hlift : 𝔩 = routeDecoLift X TL hpos p :=
    elimLift_congr TL (routeEx X) _ _ _ _ _ _ (by
      dsimp only [decoNodesW]; erw [decoNodesM_map, stateNodesW_map, stateNodesW_map])
  have hl2 : 𝔩 v.2 = routeDecoLift X TL hpos p v.2 := congrFun hlift v.2
  -- the node of the vertex among the instrumented nodes, at its frame base
  obtain ⟨b', hb'⟩ : ∃ b', b' = nodeFrameBase (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt
      (routeDeco X p).memOf (routeDecoFlags X p)) (respellState p) 0 (respellState p).1.2.2 i := ⟨_, rfl⟩
  have hbase : b' = b :=
    (hb'.trans (nodeFrameBase_nodePortsDeco (routeDeco X p) _ (decoRd (routeTableSide X).NT (routeDeco X p)) _ _ _
      _)).trans hb0.symm
  have hmemS : (v.2, (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v),
      routeDecoNodeMarks X p (respellState p) v)) ∈ routeDecoNodes X hpos p := by
    rw [hb']
    exact mem_nodesFromM_at _ _ _ _ _ _ _ _ _ _ _ (respellState p) 0 _ i hi v hvi
  have hexpr : (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).1 = routeOwnerExpr X p v recipe := by
    erw [substW_nodeW_owner (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (routeDecoFlags X p) (respellState p) _ hrc b']
    rfl
  have hc : (𝔑 v).1 = routeOwnerExpr X p v recipe := hexpr
  -- every owner node is in order; the runs of the initial nodes are typed; the starts read their readers
  have hown := elimInv_routeOwners X hT hprobes typed hlabels hLC hshp hcups hpos TL 𝓈𝓉 (fun h => (pv h).right)
    hmate hdual hσ hstrand hcur
  have hPL := (portsTypedL_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL (routeTurnCoords X p)
    (fun h => (pv h).right) a₀ hmate hdual (routeDeco_slotsAt X hT hprobes TL)
    (routeTypingMarks_fst_nodup X hT hprobes typed hlabels hLC hshp _ _ _) hown).1
  have hRA := readsAt_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL (routeTurnCoords X p)
    (fun h => (pv h).right) a₀ hmate hdual (routeDeco_slotsAt X hT hprobes TL)
    (routeTypingMarks_fst_nodup X hT hprobes typed hlabels hLC hshp _ _ _) hown
  -- the leaves at the twists of their occurrences
  have hLeafAt : LeafAt TL (routeEx X) (routeDecoWords X p) (routeOwnerExpr X p v recipe) (𝔩 v.2)
      (fun i => (leaf i).right) := by
    intro j hj
    have hj' : j < nVars (𝔑 v).1 := by rw [hc]; exact hj
    have h := htw j hj'
    rw [houtPC, hc] at h
    exact h
  have hleaf : ∀ j < (CExpr.varKinds (recipeC (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 recipe)).length,
      (fun i => (leaf i).right) j =
        varTwist TL ((CExpr.occLifts (outPC TL (routeEx X) 𝒲) (𝔩 v.2)
          (recipeC (routeTableSide X).NT 𝒲 𝓡𝓐 𝓒 recipe)).getD j none) := by
    intro j hj
    have h := leafAt_recipe_of_withReads (T := TL) (X := routeEx X) (ws := routeDecoWords X p)
      _ _ _ _ _ _ _ _ _ hLeafAt j hj
    simpa only [Nat.zero_add] using h
  have hL : ∀ j < nVars (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).1,
      leafTwAt TL (routeEx X) (routeDecoWords X p) (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).1
        (routeDecoLift X TL hpos p v.2) j = (fun i => (leaf i).right) j := by
    intro j hj
    have h := htw j hj
    rw [houtPC, hl2] at h
    exact h.symm
  -- the start variables of the owner read their start readers at the lift of its row
  have hReads : ReadsAt TL (routeEx X) (routeDecoWords X p) 𝓈𝓉 (routeDecoNodeMarks X p (respellState p) v)
      (routeOwnerExpr X p v recipe) (𝔩 v.2) := by
    rw [hl2, ← hexpr]
    exact hRA _ hmemS
  -- the inner starts
  have hinner : ∀ a, OwnerInner (respellState p).1.1 (routeTableSide X).NT.listOne (CutGraph.routeTsrc X)
      (routeRail X) (routeTable X (routeTyping X)).transportLabel
      (ownerLab (routeTableSide X).NT.listOne (CutGraph.routeTsrc X) (respellState p) v) recipe a →
      EndTyped TL (routeEx X) 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓈𝓉 (fun h => (pv h).right) 𝒫 𝓢 recipe (𝔩 v.2)
        ((routeOwnerVal X p v recipe a).eval (fun i => (leaf i).right) (fun j => (fr0 (j + b)).right)) a := by
    intro a ha
    refine endTyped_ownerInner hdual hws (fun _ => rfl) F
      (segs_letterNode_route X hT hprobes typed hlabels hLC hv hrc) (circleCut_mem_cutsAt_route X hv hrc) ?_ _ _ _ _
      _ _ (𝔩 v.2) (fun i => (leaf i).right) (fun j => (fr0 (j + b)).right) hReads a ha
    have hsub := startMarks_sub_ownerMarksF (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
      (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v
      recipe
    refine ownStarts_typingMarks hws F _ (le_of_eq ?_) (mk := nodeMarksOfF (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v) ?_
    · simp [nodeReadsBaseF, hrc]
      rfl
    · simp only [nodeMarksOfF, hrc, cwDecoOf, cvDecoOf] at hsub ⊢
      exact hsub
  -- the entering targets
  have hMV : ∀ ms ∈ (𝓃𝓅 v).map (List.map (AccTerm.shiftFrame b')), ∀ m ∈ ms,
      m.VarsBelow (CExpr.varKinds (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).1).length :=
    And.right (hown v hv recipe hrc b')
  have hent : ∀ k j (hk : k < v.2.length), j < (portSegsAt 𝓢 𝓐 v.2[k]).length →
      RunEnt ((routeDeco X p).entOf (respellState p)) v.2 k j →
      EndTyped TL (routeEx X) 𝒲 (routeTableSide X).NT 𝓡𝓐 𝓒 𝓈𝓉 (fun h => (pv h).right) 𝒫 𝓢 recipe (𝔩 v.2)
        ((routeOwnerVal X p v recipe (runEnd 𝓐 𝓢 (respellState p).1.1 recipe v.2 k j)).eval
          (fun i => (leaf i).right) (fun j => (fr0 (j + b)).right))
        (runEnd 𝓐 𝓢 (respellState p).1.1 recipe v.2 k j) := by
    intro k j hk hj _
    have hseg : ((routeDeco X p).segsOf (respellState p) v.2[k].1).length = (portSegsAt 𝓢 𝓐 v.2[k]).length := by
      simp [ReplayDeco.segsOf, segPairs, length_portSegsAt]
    have hF : ((𝓃𝓅 v).getD k []).length = ((routeDeco X p).segsOf (respellState p) (v.2.getD k (0, false)).1).length :=
      forall₂_getD_both (lens_nodePortsDecoF (routeDeco X p) (routeDecoFlags X p) (respellState p) v) (0, false) [] hk
    have hlen : j < (((𝓃𝓅 v).map (List.map (AccTerm.shiftFrame b'))).getD k []).length := by
      rw [length_getD_map_shiftFrame, hF, List.getD_eq_getElem _ _ hk, hseg]
      exact hj
    have hrun : SegTyped TL (routeEx X).letterOf 𝓈𝓉 (fun h => (pv h).right) (routeDecoProg X p)
        (portSegsW ((routeDeco X p).segsOf (respellState p)) (v.2.getD k (0, false)))
        (rowPortLift TL (routeEx X) (routeDecoWords X p) 𝓐 v.2 (routeDecoLift X TL hpos p v.2) k) j
        (((((𝓃𝓅 v).map (List.map (AccTerm.shiftFrame b'))).getD k []).getD j .one).eval
          (leafTwAt TL (routeEx X) (routeDecoWords X p) (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).1
            (routeDecoLift X TL hpos p v.2)) (routeDecoTwist X TL hpos p)) :=
      hPL _ hmemS k j ⟨hk, hlen⟩
    have hval : ((((𝓃𝓅 v).map (List.map (AccTerm.shiftFrame b'))).getD k []).getD j .one).eval
          (leafTwAt TL (routeEx X) (routeDecoWords X p) (substW (AccTerm.shiftFrame b') (routeDecoNodeW X hpos p v)).1
            (routeDecoLift X TL hpos p v.2)) (routeDecoTwist X TL hpos p) =
        (routeOwnerVal X p v recipe (runEnd 𝓐 𝓢 (respellState p).1.1 recipe v.2 k j)).eval
          (fun i => (leaf i).right) (fun j => (fr0 (j + b)).right) := by
      rw [AccTerm.eval_congr_leaves (l' := fun i => (leaf i).right) hL _ _ (AccTerm.varsBelow_getD_getD hMV k j),
        getD_map_shiftFrame, AccTerm.eval_shiftFrame,
        routeOwner_members X hT hprobes typed hlabels hLC hshp hv hrc k j hk hj]
      congr 1
      funext f
      rw [hfr0 (f + _), hbase]
    rw [hval, List.getD_eq_getElem _ _ hk, ← hl2] at hrun
    exact (segTyped_iff_endTyped TL (routeEx X) (routeDecoWords X p) (routeDecoProg X p) 𝓐 𝓢
      (routeTableSide X).NT 𝓡𝓐 𝓒 𝓈𝓉 (fun h => (pv h).right) 𝓢 (respellState p).1.1 hS.nodup hS.len hS.segLen
      hS.words v.2 hS.out hS.keys hS.spell hS.one hk hj (𝔩 v.2) _).mpr hrun
  -- the letters on the rails
  have hrail : ∀ (x : ℕ × ℕ) (bb : Bool), x.1 ∈ recipe.addresses → x.2 < ((respellState p).1.1.word x.1).length →
      routeRail X (((𝒲).word (𝓡𝓐 x.1)).getD x.2 (0, false)) = true → ∀ u : H,
        TypesPort TL (routeEx X).letterOf 𝓈𝓉 (fun h => (pv h).right) 𝒫 (endPort 𝓡𝓐 𝓢 recipe (x, bb)) u := by
    intro x bb hxa hxl hrl u
    have hPF := CutGraph.portFacts_terminal hB.segs hB.opp hB.ports hB.once
    have hvi' : CutGraph.vertexAt (respellState p) i = v := (CutGraph.vertexAt_eq (respellState p) hi).trans hvi
    have hown' : CutGraph.ownerOf (respellState p) x.1 = some (i, recipe) :=
      CutGraph.ownerOf_vertex hPF.addrs hi (by rw [hvi']; exact hrc) hxa
    have hx : x ∈ Expr.positions (respellState p).1.1 recipe :=
      List.mem_flatMap.mpr ⟨x.1, hxa, (Expr.mem_posWord _).mpr ⟨rfl, hxl⟩⟩
    obtain ⟨l, o, hE, hmem, hnode, -, hxw, hwx⟩ := CutGraph.ownerPiece_start hB hown' hx bb
    have hrl' : routeRail X (if o then l.1 else dualLetter l.1) = true := by
      rw [← hwx, ← List.getD_eq_getElem _ (0, false) hxw]
      exact hrl
    have hrlE : routeRail X (CutGraph.endLetter 𝓡𝓓 (respellState p) (.own x bb)).1 = true := by
      erw [hE]
      exact hrl'
    refine typesPort_letterNode_of_sorts (T := TL) (lo := (routeEx X).letterOf) (st := 𝓈𝓉)
      (tw := fun h => (pv h).right) hnode (fun w => ?_) (endPort 𝓡𝓐 𝓢 recipe (x, bb)).2 u
    cases o
    · have h := hrailSt _ true _ hmem hrlE (TL.σ ((routeEx X).letterOf l.1)) w
      rw [hE] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [h]
      exact hdual l.1
    · have h := hrailSt _ true _ hmem hrlE 1 w
      rw [hE] at h
      simp only [↓reduceIte] at h
      exact h
  exact sidesTypedH_terminal hB.segs (routeEx X) _ hB.coupons hv hrc hOnce TL 𝓈𝓉 (fun h => (pv h).right) hmate hS
    ((routeDeco X p).entOf (respellState p)) (fun j => (fr0 (j + b)).right) (fun i => (leaf i).right) (𝔩 v.2) hleaf
    _ (ownerAnchors_terminal hB.segs (routeEx X) _ hB.coupons hv hrc hOnce (routeRail_dualLetter X)
      (routeTable X (routeTyping X)).transportLabel
      (fun s hs hoff => anchorEnd_of_freeEnd_route X hT typed hv hrc F
        (hshp.occEmpty_respell hT.wellFormed.recipes v hv recipe hrc) hs hoff)) hinner hent hrail

end Route

end SymPlGH.Record.Direct
