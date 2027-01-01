module

public import SymPlGH.Even.Direct.Cut.CutStartsList
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase
public import SymPlGH.Even.Direct.Route.RouteShapesFinal

/-!
# The facts of the listed starts at a terminal state and at the route

Lemma 14.23 (each segment references a ribbon interval forward or in
reversed dual order; the replay retains only old letters; in the forward calculation a letter at the entrance
carries its start variable).

At a terminal state the decorated replay of the terminal datum (`termDeco`) has the facts the listed starts read
(`startsFacts_terminal`): the segments of a port are its letters, one each; the direction of the run of a port position
is the orientation of the letter of the replay of the starts there (`leavesAt_terminal`: a segment of a ribbon is a
leaf occurrence of the replayed program, forward exactly when the replayed letter is not dualized); joined letters of
an owner are equal or dual, so the rails are closed along the strands (`railFacts_terminal`). At the respelled terminal
state of the route the ports carry old letters only, off the rails (`portsOff_route`), and the facts hold for the
decorated replay of the route (`startsFacts_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}

/-- **The facts of the rails at a terminal state** (Lemma 14.34): joined letters of an owner are equal or dual, and the
target of an owner is the words of its ports, so with rails closed under the dual the rails are closed along the
strands and the letter at a target end has the rail of its port letter. -/
theorem railFacts_terminal (hF : SegFacts listOne tsrc p) (hrd : ∀ a, rail (dualLetter a) = rail a) :
    RailFacts listOne tsrc rail p where
  dual := hrd
  linked := fun v hv r hr x y hxy => by
    have hvm := vertexAt_mem p hv
    obtain ⟨hLT, -, -⟩ := ownerLab_spec hF hvm hr
    obtain ⟨φ, -, hlet⟩ := Expr.labLetter_of_linked p.1.1 listOne tsrc _ hLT (hF.words _ hvm r hr).1
      (hF.tables _ hvm r hr) hxy
    rw [hlet]
    cases φ
    · rfl
    · exact (hrd _).symm
  tgt := fun v hv r hr k hk i hi hlt => by
    have hvm := vertexAt_mem p hv
    have hty := (hF.words _ hvm r hr).2.2
    rw [Expr.tgt_eq p.1.1 r] at hty
    have hK : portOffset p v k + i < (r.tgtPos p.1.1).length := by simpa [Expr.tgtEnds] using hlt
    obtain ⟨⟨x, b⟩, hxb⟩ : ∃ xb, (r.tgtPos p.1.1)[portOffset p v k + i]? = some xb :=
      ⟨_, List.getElem?_eq_getElem hK⟩
    have hte : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] = (x, !b) := by
      have h : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i]? = some (x, !b) := by
        simp [Expr.tgtEnds, List.getElem?_map, hxb]
      rw [List.getElem?_eq_getElem hlt] at h
      exact Option.some.inj h
    rw [hte]
    have hq : (vertexAt p v).2[k]? = some (portOf p v k) := by
      rw [portOf_eq p hk]
      exact List.getElem?_eq_getElem hk
    have hpw : (portWord (macroWord p.1) (portOf p v k))[i]? =
        some (letterFlip (portOf p v k).2 (portLetter p (portOf p v k) i)) := by
      have hil : i < (macroWord p.1 (portOf p v k).1).length := hi
      unfold portWord portLetter ribbonPos portLen
      cases hb : (portOf p v k).2
      · simp only [Bool.false_eq_true, ↓reduceIte, letterFlip]
        rw [List.getD_eq_getElem _ _ hil]
        exact List.getElem?_eq_getElem hil
      · simp only [↓reduceIte, letterFlip, WordNode.dualWord]
        rw [List.getElem?_map, List.getElem?_reverse hil, List.getD_eq_getElem _ _ (by omega),
          List.getElem?_eq_getElem (by omega)]
        rfl
    have hflat := getElem?_flatMap_runIndex (portWord (macroWord p.1)) (vertexAt p v).2 k i _ hq hpw
    have hoff : (((vertexAt p v).2.take k).map fun a => (portWord (macroWord p.1) a).length).sum =
        portOffset p v k := by
      unfold portOffset
      congr 1
      refine List.map_congr_left fun a _ => ?_
      unfold portWord portLen
      split_ifs <;> simp [WordNode.dualWord]
    rw [hoff, ← hty, List.getElem?_map, hxb, Option.map_some, Option.some.injEq] at hflat
    have h2 : rail (letterFlip b (Expr.letterOf p.1.1 x)) = rail (Expr.letterOf p.1.1 x) := by
      cases b
      · rfl
      · exact hrd _
    have h3 : rail (letterFlip (portOf p v k).2 (portLetter p (portOf p v k) i)) =
        rail (portLetter p (portOf p v k) i) := by
      cases (portOf p v k).2
      · rfl
      · exact hrd _
    rw [← h2, hflat, h3]

/-- **The direction of a segment of a ribbon is read off the replay of the starts**: the segments of the ribbon of a
port are the leaf occurrences of its word in the replayed program, each forward exactly when its replayed letter is
not dualized. -/
theorem segDir_terminal {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) {j : ℕ}
    (hj : j < ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).addrOf p e)).length) :
    j < (replayWord p e).length ∧
      (((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).addrOf p e))[j]'hj).2.2.1 =
        !((replayWord p e).getD j ((0, false), (0, 0))).1.2 := by
  have hocc : ((ribbonProgram p).occs (wrapperAddr p e)).map
      (fun x => ((some (nodeLabel p x.1), x.2, x.2) : LabelSeg)) =
      (replayWord p e).map fun t => ((some t.2, !t.1.2, !t.1.2) : LabelSeg) := occs_ribbon_labels p he
  have hseg : (termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).addrOf p e) =
      ((ribbonProgram p).occs (wrapperAddr p e)).mapIdx fun i x =>
        (x.1, x.2, x.2, ribbonRank NT (fun _ => terminalDatum listOne tsrc rail NT p) p (ribbonOf p (wrapperAddr p e),
          i)) := by
    show derivedSegs NT _ p (wrapperAddr p e) = _
    rw [derivedSegs_wrapperAddr, occSegs, occs_compressDeco_wrapperAddr]
  have hlenO : ((ribbonProgram p).occs (wrapperAddr p e)).length = (replayWord p e).length := by
    simpa using congrArg List.length hocc
  have hjO : j < ((ribbonProgram p).occs (wrapperAddr p e)).length := by
    have := hj
    rw [hseg, List.length_mapIdx] at this
    exact this
  have hjR : j < (replayWord p e).length := by rw [← hlenO]; exact hjO
  refine ⟨hjR, ?_⟩
  have hk := congrArg (fun l => l[j]?) hocc
  simp only [List.getElem?_map, List.getElem?_eq_getElem hjO, List.getElem?_eq_getElem hjR, Option.map_some,
    Option.some.injEq] at hk
  have h2 := congrArg (fun z : LabelSeg => z.2.1) hk
  simp only at h2
  simp only [hseg, List.getElem_mapIdx, List.getD_eq_getElem _ _ hjR]
  exact h2

/-- **The direction of the run of a port position is the direction read off the replay of the starts**
(Lemma 14.34), at a terminal state. -/
theorem leavesAt_terminal (hF : SegFacts listOne tsrc p) {v k : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) {i : ℕ} (hi : i < portLen p (portOf p v k)) :
    leavesAt (termDeco NT listOne tsrc rail p) p (portOf p v k) i = portDir p (portOf p v k) i := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  have hrib := port_mem_ribbons hF hv hk
  have hl1 : (Dd.portSegs p (portOf p v k)).length = portLen p (portOf p v k) := length_portSegs_terminal' hF hrib
  have hseg : (Dd.segsAt p (Dd.addrOf p (portOf p v k).1)).length = portLen p (portOf p v k) := by
    rw [← Dd.length_portSegs p (portOf p v k)]
    exact hl1
  have hi1 : i < (Dd.portSegs p (portOf p v k)).length := by rw [hl1]; exact hi
  rw [leavesAt_of_unit Dd p (len_portSegs_terminal _) hi1, List.getD_eq_getElem _ _ hi1]
  unfold portDir
  cases hb : (portOf p v k).2
  · have e1 : Dd.portSegs p (portOf p v k) = Dd.segsAt p (Dd.addrOf p (portOf p v k).1) := by
      simp only [ReplayDeco.portSegs, portSegsAt, hb, Bool.false_eq_true, ↓reduceIte]
    have hi2 : i < (Dd.segsAt p (Dd.addrOf p (portOf p v k).1)).length := by rw [hseg]; exact hi
    obtain ⟨-, hd⟩ := segDir_terminal (NT := NT) (rail := rail) hrib hi2
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hd]
    exact congrArg (fun s : ℕ × Bool × Bool × ℕ => s.2.2.1) (List.getElem_of_eq e1 hi1)
  · have hi2 : portLen p (portOf p v k) - 1 - i < (Dd.segsAt p (Dd.addrOf p (portOf p v k).1)).length := by
      rw [hseg]; omega
    obtain ⟨-, hd⟩ := segDir_terminal (NT := NT) (rail := rail) hrib hi2
    have hj : (Dd.segsAt p (Dd.addrOf p (portOf p v k).1)).length - 1 - (portLen p (portOf p v k) - 1 - i) = i := by
      rw [hseg]; omega
    have hdual := Dd.portSegs_dual p (portOf p v k).1 true (portLen p (portOf p v k) - 1 - i) hi2
    rw [hj] at hdual
    have hq : ((portOf p v k).1, true) = portOf p v k := Prod.ext rfl hb.symm
    have hfalse : Dd.portSegs p ((portOf p v k).1, !true) = Dd.segsAt p (Dd.addrOf p (portOf p v k).1) := by
      simp only [ReplayDeco.portSegs, portSegsAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hq, hfalse, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.map_some,
      Option.some.injEq] at hdual
    have hd' : (Dd.segsAt p (Dd.addrOf p (portOf p v k).1))[portLen p (portOf p v k) - 1 - i].2.2.1 =
        !((replayWord p (portOf p v k).1).getD (portLen p (portOf p v k) - 1 - i) ((0, false), (0, 0))).1.2 := hd
    simp only [↓reduceIte]
    rw [hdual]
    simp only [hd', Bool.not_not]

variable {X' : CompressedExpansion R.signature} {carries : Fin R.signature.coupons → Bool} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}

/-- **The facts the listed starts read hold at a terminal state** (Lemma 14.34), for the decorated
replay of its terminal
datum, when the rails are closed under the dual and the ports are off the rails. -/
theorem startsFacts_terminal (hF : SegFacts listOne tsrc p)
    (hC : CouponFacts listOne X' NT carries transportLabel coreOf chartL p) (hopp : p.1.OppositeEnds)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hrd : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) :
    StartsFacts (termDeco NT listOne tsrc rail p) listOne tsrc rail p where
  ports := portFacts_terminal hF hopp hports hOnce
  rails := railFacts_terminal hF hrd
  off := hpr
  typed := fun _ hv r hr => ⟨(ownerLab_spec hF (vertexAt_mem p hv) hr).1, (hF.words _ (vertexAt_mem p hv) r hr).1,
    hF.tables _ (vertexAt_mem p hv) r hr⟩
  outOwner := fun _ hv _ hr _ hk _ hi h => outOwner_terminal hF hC hv hr hk hi h
  unit := fun _ _ _ _ => len_portSegs_terminal _
  len := fun _ hv _ hk => length_portSegs_terminal' hF (port_mem_ribbons hF hv hk)
  dir := fun _ hv _ hk _ hi => leavesAt_terminal hF hv hk hi

end Terminal

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The ports of a terminal state of the route are off the rails** (Lemma 14.23: the replay retains only
old letters): the ports are ribbons of old letters. -/
theorem portsOff_route {P : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) P) :
    PortsOff (routeRail X) P := by
  intro v hv k hk i hi
  refine routeRail_old X _ ?_
  have hq : (portOf P v k).1 ∈ P.1.ribbonNames := hT.wellFormed.ports _ (vertexAt_mem P hv) _ (portOf_mem P hk)
  refine hT.oldLetters _ hq _ ?_
  have hlt : ribbonPos P (portOf P v k) i < (macroWord P.1 (portOf P v k).1).length := by
    have h' : i < (macroWord P.1 (portOf P v k).1).length := hi
    unfold ribbonPos portLen
    split_ifs <;> omega
  unfold portLetter
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem _

/-- **The facts the listed starts read hold at the route** (Lemma 14.34): at the respelled terminal state, for the
decorated replay of the route, under the hypotheses of `routeDeco_laws`. -/
theorem startsFacts_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    StartsFacts (routeDeco X p) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (respellState p) := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  exact startsFacts_terminal hB.segs hB.coupons hB.opp hB.ports hB.once (routeRail_dual X)
    (portsOff_route X (respellState_terminal (routeTable X (routeTyping X)) p hT hprobes))

end Route

end CutGraph

end SymPlGH.Record.Direct
