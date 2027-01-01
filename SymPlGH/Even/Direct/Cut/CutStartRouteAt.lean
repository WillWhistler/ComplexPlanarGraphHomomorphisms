module

public import SymPlGH.Even.Direct.Cut.CutStartRoute
public import SymPlGH.Even.Direct.Elim.ElimReadsDeco
public import SymPlGH.Even.Direct.Route.RouteElimNodes
public import SymPlGH.Even.Direct.Route.RouteOwnerFlags
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase
public import SymPlGH.Even.Direct.Cut.Notation

/-!
# The starting ends of the cut graph of the route typed by the runs of its elimination

Lemmas 14.23 and 14.34 (multiple starts and bends), at the typed datum (Lemmas 14.24 and 14.37).

At the respelled terminal state of the route the ports are written by segments of one letter each, as many as the
letters of their ribbons (`route_portOne`, `route_portLen`), so on the entering runs of every node the typing flags of
the decorated replay are its reset flags (`route_typingFlags_reset`) and every entering reset read is a read of the
elimination (`route_hrd`). With the runs of the initial nodes of the elimination typed at the lifts of their rows
(`portsTypedL_routeNodes`), the runs of the coupon nodes at their starting ends are typed from the lifts of their
ports under the unit (`hcoup_route`) and the starting ends of the owners at the targets of entering runs are typed in
their recipes by the unit (`hown_route`). The start variables of the initial nodes read the start readers of their
labels at the lifts of the elimination (`readsAt_routeNodes`), the reading of the inner starts of the owners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record.EvenProg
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

/-- **The ports of the respelled state of the route are written by segments of one letter each** (Lemma 14.34). -/
theorem route_portOne (p : MacroState) (q : ℕ × Bool) :
    ∀ s ∈ portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q,
      ((routeDeco X p).prog (respellState p)).len s.1 = 1 := by
  intro s hs
  rw [CutGraph.routeDeco_eq_termDeco X p] at hs ⊢
  exact CutGraph.len_portSegs_terminal q s hs

/-- **The ports of the respelled state of the route have as many segments as the words of their ribbons have
letters** (Lemma 14.34): the segments of one letter each spell the words. -/
theorem route_portLen (p : MacroState) (q : ℕ × Bool) :
    (((routeDeco X p).words (respellState p)).word ((routeDeco X p).addrOf (respellState p) q.1)).length =
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).addrOf (respellState p) q.1)).length := by
  have hone := route_portOne X p q
  have h := congrArg List.length (routeDeco_segLetters X p q)
  have hS := length_segsLetters_take (routeEx X) (routeDecoProg X p) ((routeDeco X p).addrOf (respellState p))
    ((routeDeco X p).segsAt (respellState p)) q
    (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q).length
  rw [List.take_length, List.take_of_length_le (by rw [portSegsW_segPairs]; simp [segPairs])] at hS
  have hsum : ((portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q).map
      fun s => (routeDecoProg X p).len s.1).sum =
      (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q).length := by
    generalize portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q = l
      at hone
    induction l with
    | nil => rfl
    | cons s l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hone s List.mem_cons_self, ih fun s' hs' => hone s' (List.mem_cons_of_mem _ hs')]
        omega
  have hP := length_portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) q
  rw [hsum, hP] at hS
  have h1 : (portWordLetters (routeEx X) (routeDecoWords X p) ((routeDeco X p).addrOf (respellState p)) q).length =
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).addrOf (respellState p) q.1)).length :=
    h.symm.trans hS
  rw [← h1]
  obtain ⟨a, b⟩ := q
  cases b <;> simp [portWordLetters, portWordAt, portAt, length_dualWord]

/-- **On the entering runs of every node of the route the typing flags are the reset flags**
(Lemma 14.34): a read run entering the node is read at the representative start at its place, whose letter piece carries
the label of the place; so its letter carries the label of its place. -/
theorem route_typingFlags_reset {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) :
    ∀ q ∈ v.2, ∀ i < ((routeDeco X p).portSegs (respellState p) q).length,
      ((routeDeco X p).entOf (respellState p) q).getD i false = true →
      (routeDecoFlags X p (respellState p) q).getD i false =
        ((routeDeco X p).resetFlags (routeTableSide X).NT (respellState p) q).getD i false := by
  intro q hq i hi hent
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hone : ∀ q ∈ v.2, ∀ s ∈ portSegsAt ((routeDeco X p).segsAt (respellState p))
      ((routeDeco X p).addrOf (respellState p)) q, ((routeDeco X p).prog (respellState p)).len s.1 = 1 :=
    fun q _ => route_portOne X p q
  have hW : ∀ q ∈ v.2, (((routeDeco X p).words (respellState p)).word
      ((routeDeco X p).addrOf (respellState p) q.1)).length =
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).addrOf (respellState p) q.1)).length :=
    fun q _ => route_portLen X p q
  have starts : ∀ s ∈ labelStarts (respellState p), (routeDeco X p).addrOf (respellState p) s.1 <
      ((routeDeco X p).progOf (respellState p)).length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) s.1
  have inWord : ∀ s ∈ labelStarts (respellState p),
      s.2 < ((eraseDecorated ((routeDeco X p).progOf (respellState p))).word
        ((routeDeco X p).addrOf (respellState p) s.1)).length := by
    intro s hs
    have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
    obtain ⟨he, hlt⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
    rw [← compressWords_word _ _ _ starts (starts s hs), routeDeco_ribbonWord X p hT'.history he]
    exact hlt
  -- the two flags as statements
  have htyp : (routeDecoFlags X p (respellState p) q).getD i false = true ↔
      (routeDeco X p).readRun (respellState p) q i ∧
        ¬ (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p)
          ((decoWordAt ((routeDeco X p).prog (respellState p))
            (((routeDeco X p).portSegs (respellState p) q).getD i (0, false, false, 0)).1
            (((routeDeco X p).portSegs (respellState p) q).getD i (0, false, false, 0)).2.1).headD default).2.1 := by
    unfold routeDecoFlags typingFlags
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, (routeDeco X p).readFlags_getD, hi, true_and]
  have hres := (routeDeco X p).resetFlags_getD (routeTableSide X).NT (respellState p) q i
  by_cases hrd : (routeDeco X p).readRun (respellState p) q i
  · obtain ⟨st, hst, hport, hn, t, ht, -, hlab⟩ := hL.readRuns v hv q hq i hi hent
      (((routeDeco X p).readFlags_getD (respellState p) q i).mpr ⟨hi, hrd⟩)
    have hq1 : st.1.1 = q.1 := congrArg Prod.fst hport
    have hq2 : readEnd ((routeDeco X p).prog (respellState p)) st.2.2.1 = q.2 := congrArg Prod.snd hport
    have hplace := startPieces_place (routeDeco X p).progOf (routeDeco X p).addrOf
      ((routeDeco X p).segsAt (respellState p)) (respellState p) starts inWord st hst
      (by rw [hport]; exact hone q hq) (by rw [hq1]; exact hW q hq) i (by rw [hport]; exact hi)
      (by rw [hn, hport])
    rw [hq2, hq1] at hplace
    have hs : st.1 ∈ labelStarts (respellState p) := (List.of_mem_zip hst).1
    obtain ⟨ℓ, -, hℓ⟩ := labelStarts_label hs
    have hpl : (((routeDeco X p).prog (respellState p)).word st.2.2.1).headD ((0, false), (0, 0), []) |>.2.1 = ℓ :=
      pieceLabel_startPieces (progOf := (routeDeco X p).progOf)
        (fun p' => derivedProg_eq (fun _ => routeRecipeDatum X p) p') (respellState p) hst hℓ
    have hletter : ((decoWordAt ((routeDeco X p).prog (respellState p))
        (((routeDeco X p).portSegs (respellState p) q).getD i (0, false, false, 0)).1
        (((routeDeco X p).portSegs (respellState p) q).getD i (0, false, false, 0)).2.1).headD default).2.1 = ℓ := by
      rw [List.getD_eq_getElem _ _ hi, ht, List.headD_cons, hlab, hpl]
    have hpos : positionLabel (respellState p)
        (q.1, if q.2 then ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).addrOf (respellState p)
          q.1)).length - 1 - i else i) = some ℓ := by
      rw [← hplace]
      exact hℓ
    rw [hletter] at htyp
    cases h1 : (routeDecoFlags X p (respellState p) q).getD i false <;>
      cases h2 : ((routeDeco X p).resetFlags (routeTableSide X).NT (respellState p) q).getD i false
    · rfl
    · exfalso
      obtain ⟨-, -, hns⟩ := hres.mp h2
      have := htyp.mpr ⟨hrd, hns ℓ (by rw [hpos]; rfl)⟩
      rw [h1] at this
      exact absurd this (by simp)
    · exfalso
      obtain ⟨-, hns⟩ := htyp.mp h1
      have := hres.mpr ⟨hi, hrd, fun lab hlab' => by
        rw [hpos, Option.mem_some_iff] at hlab'
        rw [← hlab']
        exact hns⟩
      rw [h2] at this
      exact absurd this (by simp)
    · rfl
  · have h1 : (routeDecoFlags X p (respellState p) q).getD i false = false := by
      cases h : (routeDecoFlags X p (respellState p) q).getD i false
      · rfl
      · exact absurd (htyp.mp h).1 hrd
    have h2 : ((routeDeco X p).resetFlags (routeTableSide X).NT (respellState p) q).getD i false = false := by
      cases h : ((routeDeco X p).resetFlags (routeTableSide X).NT (respellState p) q).getD i false
      · rfl
      · exact absurd (hres.mp h).2.1 hrd
    rw [h1, h2]


/-- **Every entering reset read of the route is a read of the elimination** (Lemma 14.34): the typing flags of the
decorated replay of the route are its reset flags on the entering runs. -/
theorem route_hrd {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v < (respellState p).1.2.2.length, ∀ k < (CutGraph.vertexAt (respellState p) v).2.length,
      ∀ i < CutGraph.portLen (respellState p) (CutGraph.portOf (respellState p) v k),
        CutGraph.readAt (routeTableSide X).NT (routeDeco X p) (respellState p)
            (CutGraph.portOf (respellState p) v k) i = true →
          CutGraph.leavesAt (routeDeco X p) (respellState p) (CutGraph.portOf (respellState p) v k) i = false →
            (routeDecoFlags X p (respellState p) (CutGraph.portOf (respellState p) v k)).getD i false = true := by
  intro v hv k hk i hi hread hleave
  have hF := (CutGraph.baseFacts_route X hT hprobes typed hlabels hLC).segs
  have hl1 : ((routeDeco X p).portSegs (respellState p) (CutGraph.portOf (respellState p) v k)).length =
      CutGraph.portLen (respellState p) (CutGraph.portOf (respellState p) v k) :=
    CutGraph.length_portSegs_terminal' hF (CutGraph.port_mem_ribbons hF hv hk)
  have hil : i < ((routeDeco X p).portSegs (respellState p) (CutGraph.portOf (respellState p) v k)).length := by
    rw [hl1]
    exact hi
  have hunit := route_portOne X p (CutGraph.portOf (respellState p) v k)
  have hent : ((routeDeco X p).entOf (respellState p) (CutGraph.portOf (respellState p) v k)).getD i false = true := by
    have h' := hleave
    rw [CutGraph.leavesAt_of_unit _ _ hunit hil, List.getD_eq_getElem _ _ hil] at h'
    show (((routeDeco X p).portSegs (respellState p) (CutGraph.portOf (respellState p) v k)).map
      fun s => !s.2.2.1).getD i false = true
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hil]
    simp [h']
  rw [route_typingFlags_reset X hT hprobes typed hlabels hLC (CutGraph.vertexAt_mem _ hv) _
    (CutGraph.portOf_mem _ hk) i hil hent]
  rw [CutGraph.readAt_of_unit _ _ _ hunit hil] at hread
  exact hread

open Classical in
/-- **The start variables of the initial nodes of the elimination of the route read the start readers of their
labels at the lifts of the elimination** (Lemmas 14.24 and 14.37); Lemma 14.34, under the hypotheses of
`portsTypedL_routeNodes`. -/
theorem readsAt_routeNodes {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (wp : CExpr (routeRd X).signature → List ℕ) (tw : ℕ → H) (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hslots : ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2,
      SlotsAt TL (routeEx X) (routeDecoWords X p) wp (portAt ((routeDeco X p).addrOf (respellState p)) q))
    (hlab : ((routeTypingMarks X p
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
      (nodeTurnsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (stripLetterVal (routeDeco X p).segsAt)) (routeRail X))
      (nodeCarriedOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        ((routeDeco X p).resetFlags (routeTableSide X).NT))).1.map
        Prod.fst).Nodup)
    (hown : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ b,
      ElimInv TL (routeEx X) (routeDecoWords X p) wp
        (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀) tw
        (routeDecoProg X p) ((routeDeco X p).segsOf (respellState p))
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
        ((routeDeco X p).rrOf (respellState p))
        (v.2, (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v), routeDecoNodeMarks X p (respellState p) v))) :
    ∀ s ∈ routeDecoNodes X hpos p,
      ReadsAt TL (routeEx X) (routeDecoWords X p)
        (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀)
        s.2.2 s.2.1.1 (routeDecoLift X TL hpos p s.1) :=
  readsAt_decoNodesL (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) TL wp tw a₀ (respellState p)
    (respellState_terminal (routeTable X (routeTyping X)) p hT hprobes)
    (routeDeco_laws X hT hprobes typed hlabels hLC).passage hmate (routeDeco_segLetters X p)
    (derivedDeco_empty _ _ _) hlab
    (elimInv_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL wp _ tw hmate hdual (routeDecoNodes_portsNodup X hT
      hprobes hpos) hslots hown) (routeDecoNodes_portsNodup X hT hprobes hpos)



open scoped Notation.RD

/-- **The runs of the coupon nodes of the route at their starting ends are typed from the lifts of their ports under
the unit** (Lemma 14.34; the hypothesis `hcoup` of `hstart_terminal` at the route), when the runs of
the initial nodes of
the elimination are typed at the lifts of their rows (`portsTypedL_routeNodes`). -/
theorem hcoup_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] {TL : LiftedLetters RT (routeRd X).letters H}
    {st : ℕ × ℕ → H × Fin (routeRd X).letters} {tw ν : ℕ → H}
    (hPTr : ∀ s ∈ routeDecoNodes X hpos p,
      PortsTypedL TL (routeEx X) (routeDecoWords X p) st tw (routeDecoProg X p)
        ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).addrOf (respellState p)) ν
        (routeDecoLift X TL hpos p s.1) (mapSnd Prod.fst s)) :
    ∀ v < (respellState p).1.2.2.length, (∃ l, (CutGraph.vertexAt (respellState p) v).1 = .inl l) →
      ∀ k < (CutGraph.vertexAt (respellState p) v).2.length,
      ∀ i < CutGraph.portLen (respellState p) (CutGraph.portOf (respellState p) v k),
        CutGraph.CutStart (routeTableSide X).NT RD (routeRail X) (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (respellState p) (.term v k i) →
        SegTyped TL (routeEx X).letterOf st tw ((RD).prog (respellState p))
          (portSegsW ((RD).segsOf (respellState p)) (CutGraph.portOf (respellState p) v k))
          (CutGraph.vertexPortLift (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) RD hpos
            (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
            (respellState p) TL (CutGraph.portOf (respellState p) v k)) i 1 := by
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  exact CutGraph.hcoup_of_portsTyped (nodeMarks := routeDecoNodeMarks X p) (rdF := routeDecoFlags X p) hB.segs
    hB.ports (fun z hz => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
      exact hPTr s hs)
    (route_hrd X hT hprobes typed hlabels hLC)

/-- **The starting ends of the owners of the route off the rails are typed in their recipes by the unit**
(Lemma 14.34; the hypothesis `hown` of `hstart_terminal` at the route), when the runs of the initial nodes of the
elimination are typed at the lifts of their rows (`portsTypedL_routeNodes`) and every starting end of an owner off
the rails is the target end of an entering run or is typed in its recipe by the unit. -/
theorem hown_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] {TL : LiftedLetters RT (routeRd X).letters H}
    {st : ℕ × ℕ → H × Fin (routeRd X).letters} {tw ν : ℕ → H}
    (hS : ∀ v < (respellState p).1.2.2.length, ∀ r, (CutGraph.vertexAt (respellState p) v).1 = .inr r →
      OwnerWalkShape TL (routeEx X) ((RD).words (respellState p)) (routeTableSide X).NT ((RD).raOf (respellState p))
        ((RD).cutsAt (respellState p)) ((RD).prog (respellState p)) ((RD).segsAt (respellState p))
        ((RD).addrOf (respellState p)) ((RD).segsAt (respellState p)) (respellState p).1.1 (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X) r
        (CutGraph.vertexAt (respellState p) v).2)
    (hPTr : ∀ s ∈ routeDecoNodes X hpos p,
      PortsTypedL TL (routeEx X) (routeDecoWords X p) st tw (routeDecoProg X p)
        ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).addrOf (respellState p)) ν
        (routeDecoLift X TL hpos p s.1) (mapSnd Prod.fst s))
    (hanc : ∀ x b v r, CutGraph.ownerOf (respellState p) x.1 = some (v, r) → x ∈ Expr.positions (respellState p).1.1 r →
      routeRail X (CutGraph.endLetter RD (respellState p) (.own x b)).1 = false →
      CutGraph.CutStart (routeTableSide X).NT RD (routeRail X) (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
        (respellState p) (.own x b) →
      (∃ k i, ∃ _ : k < (CutGraph.vertexAt (respellState p) v).2.length,
        i < (portSegsAt ((RD).segsAt (respellState p)) ((RD).addrOf (respellState p))
          (CutGraph.vertexAt (respellState p) v).2[k]).length ∧
        RunEnt ((RD).entOf (respellState p)) (CutGraph.vertexAt (respellState p) v).2 k i ∧
        (x, b) = runEnd ((RD).addrOf (respellState p)) ((RD).segsAt (respellState p)) (respellState p).1.1 r
          (CutGraph.vertexAt (respellState p) v).2 k i) ∨
      EndTyped TL (routeEx X) ((RD).words (respellState p)) (routeTableSide X).NT ((RD).raOf (respellState p))
        ((RD).cutsAt (respellState p)) st tw ((RD).prog (respellState p)) ((RD).segsAt (respellState p)) r
        (CutGraph.vertexLift (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) RD hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p) TL v) 1 (x, b)) :
    ∀ x b v r, CutGraph.ownerOf (respellState p) x.1 = some (v, r) → x ∈ Expr.positions (respellState p).1.1 r →
      routeRail X (CutGraph.endLetter RD (respellState p) (.own x b)).1 = false →
      CutGraph.CutStart (routeTableSide X).NT RD (routeRail X) (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
        (respellState p) (.own x b) →
      EndTyped TL (routeEx X) ((RD).words (respellState p)) (routeTableSide X).NT ((RD).raOf (respellState p))
        ((RD).cutsAt (respellState p)) st tw ((RD).prog (respellState p)) ((RD).segsAt (respellState p)) r
        (CutGraph.vertexLift (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) RD hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p) TL v) 1 (x, b) :=
  CutGraph.hown_of_portsTyped (nodeMarks := routeDecoNodeMarks X p) (rdF := routeDecoFlags X p)
    (CutGraph.baseFacts_route X hT hprobes typed hlabels hLC) hS
    (fun z hz => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
      exact hPTr s hs)
    (route_hrd X hT hprobes typed hlabels hLC) hanc

end Route

end SymPlGH.Record.Direct
