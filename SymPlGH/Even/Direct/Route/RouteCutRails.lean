module

public import SymPlGH.Even.Direct.Cut.CutGraphTerminal
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.Route.RouteDecoReads
public import SymPlGH.Even.Direct.TerminalCutFresh
public import SymPlGH.Even.Direct.Route.RouteCutRailCongr
public import SymPlGH.Even.Direct.Cut.CutGraphEnds
public import SymPlGH.Even.Direct.Cut.CutGraphCap
public import SymPlGH.Even.Direct.Cut.CutGraphCarriedNode
public import SymPlGH.Even.Direct.Cut.CutGraphCarriedIn

/-!
# The rails of the cut graph of the route

For Lemmas 14.34, 14.35 and 14.37: in the replay only old letters are retained, the physical rails have no starts of
their own, and the rails are never selected at a block.

At a terminal state the ports are ribbons of old letters, off the rails (`routeCut_portLetter`). So at the respelled
terminal state of the route, in the decorated replay of the route, an end of the cut graph off the ends of the letters
off the rails is the end of an owner letter on the rails, and the decorated letter there is that letter
(`routeCut_endLetter_rail`). No port carries a word of rails, so the cap of every port is read, with two turns per
letter (`capsRead_route`).

The carried positions of the tracking elimination read ends of a set `E` when the runs of the ports and the
carried positions of the nodes of the state do (`carriedIn_finalKt`). At the route the runs of the ports are read at
their ribbon letters, old (`routeCut_runsIn`); an owner reads the empty source and the old letters of the target
of an occurrence, the strand leg of a decoder being unread, the new current of a transport, a bank letter, and the
cut letters of its caps (`routeCut_passCarried`); so every carried position reads ends off the rails
(`routeCut_carriedEnds`), in particular every carried position whose letter is off the rails
(`routeCut_carriedOff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle

namespace CutGraph

/-! ## Letters of words -/

/-- **The position of a port position in its ribbon word lies in the word.** -/
theorem ribbonPos_lt (p : MacroState) (q : ℕ × Bool) {i : ℕ} (hi : i < portLen p q) :
    ribbonPos p q i < portLen p q := by
  unfold ribbonPos
  split_ifs <;> omega

/-- The letter of a decorated word read at a position, its letter part: the letter of the erased word there. -/
theorem fst_getD_decoWord (w : DecoWord) (j : ℕ) :
    (w.getD j ((0, false), (0, 0), [])).1 = (w.map Prod.fst).getD j (0, false) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? <;> rfl

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A port position of a terminal state reads a letter off the rails** (Lemma 14.34): the ports are ribbons of old
letters. -/
theorem routeCut_portLetter {P : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) P) {v k i : ℕ}
    (hv : v < P.1.2.2.length) (hk : k < (vertexAt P v).2.length) (hi : i < portLen P (portOf P v k)) :
    routeRail X (portLetter P (portOf P v k) i) = false := by
  refine routeRail_old X _ ?_
  have hq : (portOf P v k).1 ∈ P.1.ribbonNames :=
    hT.wellFormed.ports _ (vertexAt_mem P hv) _ (portOf_mem P hk)
  refine hT.oldLetters _ hq _ ?_
  unfold portLetter
  rw [List.getD_eq_getElem _ _ (ribbonPos_lt P _ hi)]
  exact List.getElem_mem _

/-- **Every port of the respelled terminal state of the route reads its cap** (Lemma 14.37): in the decorated replay
of the route the word at a port is the word of its ribbon or its dual, of old letters, so no port carries a word of
rails, and the cap of every port has two turns per letter. -/
theorem capsRead_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (laws : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Laws)
    (letterCup : ∀ a : Letter, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature [] [(routeCompileX X).letterOf a,
        (routeCompileX X).letterOf (dualLetter a)]) :
    CapsRead (routeCompileX X) ((routeDeco X p).words (respellState p)) letterCup
      ((routeDeco X p).addrOf (respellState p)) ((respellState p).1.2.2.flatMap (·.2)) := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  intro q hq
  obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
  have he : q.1 ∈ (respellState p).1.ribbonNames := hT'.wellFormed.ports v hv q hqv
  set dd : MacroState → RecipeDatum := fun _ => routeRecipeDatum X p with hdd
  have hw : ((routeDeco X p).words (respellState p)).word (wrapperAddr (respellState p) q.1) =
      macroWord (respellState p).1 q.1 := by
    change (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr (respellState p))).word
      (wrapperAddr (respellState p) q.1) = _
    rw [← word_eraseDecorated, word_compressDeco_derived dd _ (wrapperAddr_lt_derivedProg dd _ q.1),
      word_extends (derivedProg_eq dd _) (wrapperAddr_lt _ q.1)]
    exact ribbonLetters_of_history hT'.history he
  have hoff : ∀ a ∈ portWordAt ((routeDeco X p).words (respellState p))
      (SymPlGH.Record.Direct.portAt ((routeDeco X p).addrOf (respellState p)) q), routeRail X a = false := by
    intro a ha
    change a ∈ portWordAt ((routeDeco X p).words (respellState p)) (wrapperAddr (respellState p) q.1, q.2) at ha
    unfold portWordAt at ha
    split_ifs at ha
    · simp only [hw, WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      rw [routeRail_dual]
      exact routeRail_old X b (hT'.oldLetters _ he b hb)
    · rw [hw] at ha
      exact routeRail_old X a (hT'.oldLetters _ he a ha)
  have hr : railWord (routeRail X) (portWordAt ((routeDeco X p).words (respellState p))
      (SymPlGH.Record.Direct.portAt ((routeDeco X p).addrOf (respellState p)) q)) = false := by
    cases hwq : portWordAt ((routeDeco X p).words (respellState p))
        (SymPlGH.Record.Direct.portAt ((routeDeco X p).addrOf (respellState p)) q) with
    | nil => rfl
    | cons a w => exact railWord_eq_false List.mem_cons_self (hoff a (by rw [hwq]; exact List.mem_cons_self))
  have hcap : (routeCompileX X).cap (portWordAt ((routeDeco X p).words (respellState p))
      (SymPlGH.Record.Direct.portAt ((routeDeco X p).addrOf (respellState p)) q)) =
        some (readCap (routeCompileX X).letterOf (letterCapOf (R := (routeDatumAt X (routeTyping X)).datum
          (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
          ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
            (conj := starRingEnd (routeLetters X).K.K)))
          (portWordAt ((routeDeco X p).words (respellState p))
            (SymPlGH.Record.Direct.portAt ((routeDeco X p).addrOf (respellState p)) q))) := by
    show some (wordCapAt _ _ (routeRail X) _) = _
    exact congrArg some (wordCapAt_of_not_railWord hr)
  exact nTurns_cap_of_read (laws := laws) (letterCup := letterCup) hcap (forced_letterCapOf (laws := laws) _ _)

/-- **An end of the cut graph of the route off the ends off the rails reads a rail letter** (Section 12): at the
respelled terminal state the ends at the ports of the coupon nodes are off the rails, and the decorated letter at the
end of an owner letter is that letter, on the rails. -/
theorem routeCut_endLetter_rail {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) :
    ∀ e ∈ endsOf (fun _ => false) (respellState p), e ∉ endsOf (routeRail X) (respellState p) →
      routeRail X (endLetter (routeDeco X p) (respellState p) e).1 = true := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  intro e he hne
  cases e with
  | own x b =>
      obtain ⟨v, r, hv, hr, hx, -⟩ := mem_endsOf_own.mp he
      have hrail : routeRail X (Expr.letterOf (respellState p).1.1 x) = true := by
        by_contra h
        exact hne (mem_endsOf_own.mpr ⟨v, r, hv, hr, hx, by simpa using h⟩)
      have hxa : x.1 ∈ r.addresses := by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        rw [(Expr.mem_posWord _ ).mp hxa |>.1]
        exact ha
      have hwa : x.1 ∈ recipeAddrs (respellState p) := recipeAddrs_of_owner (vertexAt_mem _ hv) hr hxa
      have hword : (((routeDeco X p).prog (respellState p)).word
          ((routeDeco X p).raOf (respellState p) x.1)).map Prod.fst = (respellState p).1.1.word x.1 := by
        rw [word_eraseDecorated]
        exact words_derivedRa _ _ hwa
      simp only [endLetter, decoWordAt, ↓reduceIte]
      rw [fst_getD_decoWord, hword]
      exact hrail
  | term v k i =>
      obtain ⟨hv, hl, hk, hi, -⟩ := mem_endsOf_term.mp he
      exact absurd (mem_endsOf_term.mpr ⟨hv, hl, hk, hi, routeCut_portLetter X hT' hv hk hi⟩) hne

/-! ## The ends read by the carried positions at the route -/

/-- The decorated replay of the route is the decorated replay of the terminal datum of the respelled state. -/
theorem routeDeco_eq_termDeco (p : MacroState) :
    routeDeco X p = termDeco (routeTableSide X).NT (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (respellState p) := rfl

variable {X}

section Facts

variable {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
  (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
  (hSeg : SegFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
  (hF : PortFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
  (hR : RailFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
    (respellState p))

include hT hprobes hSeg hF hR in
/-- **The runs of the ports of the respelled terminal state read ends off the rails** (Lemma 14.34): the runs are the
letters of the ribbons, as many at both ends of a ribbon, and the member of a run is read at the exposed end of its
letter, whose ribbon letter is old. -/
theorem routeCut_runsIn :
    RunsIn (routeDeco X p) (respellState p) ((respellState p).1.2.2.flatMap Prod.snd)
      (endsOf (routeRail X) (respellState p)) := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hrib : ∀ q ∈ (respellState p).1.2.2.flatMap Prod.snd, q.1 ∈ (respellState p).1.2.1.map Prod.fst := by
    intro q hq
    obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
    exact hSeg.wf.ports v hv q hqv
  rw [routeDeco_eq_termDeco]
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq j hj P e he => ?_⟩
  · obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
    exact hF.dual v hv q hqv
  · rw [length_portSegs_terminal' (q := (q.1, !q.2)) hSeg (hrib q hq), length_portSegs_terminal' hSeg (hrib q hq)]
    rfl
  · obtain ⟨v₀, hv₀, hqv⟩ := List.mem_flatMap.mp hq
    obtain ⟨v, hv, rfl⟩ := exists_index_of_mem _ hv₀
    obtain ⟨k, hk, rfl⟩ := exists_port_index _ hqv
    have hvk := portVertex_eq hF.ports hv hk
    simp only [runMember, hvk, MemberRead.ends, List.mem_singleton] at he
    subst he
    rw [runStart_of_unit _ _ (len_portSegs_terminal _) hj.le]
    have hi : j < portLen (respellState p) (portOf (respellState p) v k) := by
      rwa [length_portSegs_terminal' hSeg (hrib _ hq)] at hj
    exact exposedEnd_mem hF hR hv hk hi (routeCut_portLetter X hT' hv hk hi)

variable (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p)

include hT hSeg typed hs in
/-- **The carried positions of an owner of the respelled terminal state read ends off the rails**
(Lemmas 14.34 and 14.37): an occurrence reads the empty source and the letters of its target, old letters but the
strand leg of a decoder, which is not read; a table of list `1` reads a fresh output and an input only at the
transport, its new and old currents, bank letters; a cap reads its cut letters, off the rails. -/
theorem routeCut_passCarried {v : ℕ} (hv : v < (respellState p).1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt (respellState p) v).1 = .inr r) :
    ∀ r' : SymPlGH.Record.Direct.Expr, (∀ c ∈ recipeTriples r', c ∈ recipeTriples r) →
      (∀ a ∈ r'.addresses, a ∈ r.addresses) →
      ∀ m ∈ passCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) r', ∀ e ∈ m.ends,
        e ∈ endsOf (routeRail X) (respellState p) := by
  have hvm := vertexAt_mem _ hv
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have occE := RouteOwnerShapes.occEmpty_respell hs hT.wellFormed.recipes _ hvm r hr
  have legsP := RouteOwnerShapes.legs_respell hs hT.wellFormed.recipes
  have hwa : ∀ a ∈ r.addresses, a ∈ recipeAddrs (respellState p) := fun a ha => recipeAddrs_of_owner hvm hr ha
  have hwords : ∀ a ∈ r.addresses, ((routeDeco X p).words (respellState p)).word
      ((routeDeco X p).raOf (respellState p) a) = (respellState p).1.1.word a :=
    fun a ha => words_derivedRa _ _ (hwa a ha)
  have hlenA : ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p)
      ((routeDeco X p).raOf (respellState p) a)).length = ((respellState p).1.1.word a).length := by
    intro a ha
    rw [routeDeco_eq_termDeco, segsAt_terminal (rail := routeRail X) hSeg hvm hr ha, List.length_map,
      Expr.length_posWord]
  have hend : ∀ a ∈ r.addresses, ∀ j < ((respellState p).1.1.word a).length,
      routeRail X (Expr.letterOf (respellState p).1.1 (a, j)) = false → ∀ b,
        CEnd.own (a, j) b ∈ endsOf (routeRail X) (respellState p) :=
    fun a ha j hj hrl b => mem_endsOf_own.mpr ⟨v, r, hv, hr,
      List.mem_flatMap.mpr ⟨a, ha, (Expr.mem_posWord _).mpr ⟨rfl, hj⟩⟩, hrl⟩
  have hlet : ∀ a j (hj : j < ((respellState p).1.1.word a).length),
      Expr.letterOf (respellState p).1.1 (a, j) = ((respellState p).1.1.word a)[j] := by
    intro a j hj
    unfold Expr.letterOf
    exact List.getD_eq_getElem _ _ hj
  intro r'
  induction r' with
  | coupon l s t =>
      intro hTr hAd m hm e he
      have hc : (l, s, t) ∈ recipeTriples r := hTr _ (by simp [recipeTriples])
      have hs' : s ∈ r.addresses := hAd s (by simp [Expr.addresses])
      have ht' : t ∈ r.addresses := hAd t (by simp [Expr.addresses])
      simp only [passCarriedReads] at hm
      split_ifs at hm with hl1
      · rcases List.mem_append.mp hm with hm | hm
        · -- a read input: the old current of a transport, the last letter of its source, a bank letter
          split at hm
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
            obtain ⟨hjr, hjf⟩ := List.mem_filter.mp hj
            simp only [MemberRead.ends, List.mem_singleton] at he
            subst he
            have hjs := List.mem_range.mp hjr
            have hflag := hjf
            simp only [segInFresh, segInFlags, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hjs, Option.map_some, Option.getD_some] at hflag
            change (routeInFlags (routeTable X (routeTyping X)).transportLabel l _
              ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t)).length).getD j
                false = true at hflag
            obtain ⟨htl, hjl⟩ := routeInFlags_spec hflag
            obtain ⟨htr, -, -, -, -, -, -⟩ := typed'.2.2.2 _ hvm r hr _ hc
            obtain ⟨Y, M, -, hM, hsrc, -⟩ := htr htl
            have hls := hlenA s hs'
            have hjw : j < ((respellState p).1.1.word s).length := by omega
            have hjY : j = Y.length := by
              have := congrArg List.length hsrc
              simp only [List.length_append, List.length_singleton] at this
              omega
            refine hend s hs' j hjw ?_ false
            rw [hlet s j hjw]
            simp only [show ((respellState p).1.1.word s) = _ from hsrc, hjY, List.getElem_concat_length]
            refine routeRail_old X _ ?_
            have hMb : M ∈ (routeLetters X).bankLetterList := hM
            obtain ⟨s', A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hMb
            change M ∈ (routeLetters X).oldLetters
            rw [← hA]
            exact (routeLetters X).bankKey_mem s' A
          · simp at hm
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hjr, hjf⟩ := List.mem_filter.mp hj
        simp only [MemberRead.ends, List.mem_singleton] at he
        subst he
        change (routeFreshFlags (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (routeChartL (routeTable X (routeTyping X))) l _ _).getD j false = true at hjf
        rw [getD_routeFreshFlags] at hjf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hjf
        obtain ⟨⟨rfl, -⟩, hf⟩ := hjf
        obtain ⟨htr, -, -, -, -, nochart, -⟩ := typed'.2.2.2 _ hvm r hr _ hc
        have htl : l = (routeTable X (routeTyping X)).transportLabel := by
          rcases eq_or_chart_of_headFresh hf with e | e
          · exact e
          · simp only [routeChartL, decide_eq_true_eq] at e
            rcases e with e | e
            · exact absurd e (nochart false)
            · exact absurd e (nochart true)
        obtain ⟨Y, M, -, hM, -, htgt⟩ := htr htl
        have h0 : 0 < ((respellState p).1.1.word t).length := by
          rw [show ((respellState p).1.1.word t) = _ from htgt]
          simp
        refine hend t ht' 0 h0 ?_ true
        rw [hlet t 0 h0]
        simp only [show ((respellState p).1.1.word t) = _ from htgt, List.getElem_cons_zero]
        refine routeRail_old X _ ?_
        have hbank := TransportLabel.trW_mem (routeLetters X).letterTr {N | N ∈ (routeLetters X).bankLetterList}
          (fun y N hN => (routeLetters X).letterTr_mem_bankLetterList y hN) Y M hM
        obtain ⟨s', A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hbank
        change trW (routeLetters X).letterTr Y M ∈ (routeLetters X).oldLetters
        rw [← hA]
        exact (routeLetters X).bankKey_mem s' A
      · have hl1' : (routeTableSide X).NT.listOne l = false := by simpa using hl1
        split at hm
        · rename_i k hk
          rw [hwords s hs', hwords t ht'] at hk
          obtain ⟨-, -, hlab, hty⟩ := routeNT_occOf X hk
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨j, -, hj, -⟩ := mem_layerReads hm
            rw [hlenA s hs', occE _ hc hl1'] at hj
            exact absurd hj (Nat.not_lt_zero _)
          · split at hm
            · obtain ⟨j, hjn, hj, rfl⟩ := mem_layerReads hm
              simp only [MemberRead.ends, List.mem_singleton] at he
              subst he
              rw [hlenA t ht'] at hj hjn
              refine hend t ht' j hj ?_ true
              rw [hlet t j hj]
              refine routeRail_old X _ ?_
              rcases hlab with hold | hext
              · exact (routeOldType X hold hty).2 _ (List.getElem_mem hj)
              · obtain ⟨s', hd⟩ := routeExtra_decoder X hext hl1'
                refine (routeDecoderType X hd hty).2 _ ?_
                rw [List.mem_iff_getElem]
                exact ⟨j, by rw [List.length_dropLast]; omega, by rw [List.getElem_dropLast]⟩
            · rename_i hnone
              obtain ⟨j, -, hj, rfl⟩ := mem_layerReads hm
              simp only [MemberRead.ends, List.mem_singleton] at he
              subst he
              rw [hlenA t ht'] at hj
              rcases hlab with hold | hext
              · refine hend t ht' j hj ?_ true
                rw [hlet t j hj]
                exact routeRail_old X _ ((routeOldType X hold hty).2 _ (List.getElem_mem hj))
              · exfalso
                obtain ⟨s', hd⟩ := routeExtra_decoder X hext hl1'
                have hrel := decoderLeg_copyRel (routeTableSide X).NT
                  (copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) (hwa t ht')) l k
                have hst := routeDecoderLeg_state X legsP hvm hr hc hd hk
                cases hl : decoderLeg (routeTableSide X).NT (respellState p).1.1 l t k with
                | none => exact hst hl
                | some b =>
                    rw [hl] at hrel
                    have hnone' : decoderLeg (routeTableSide X).NT
                        (compressWords (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)) l
                        (derivedRa (fun _ => routeRecipeDatum X p) (respellState p) t) k = none := hnone
                    rw [hnone'] at hrel
                    cases hrel
        · simp at hm
  | identity _ => intro _ _ m hm; simp [passCarriedReads] at hm
  | cup _ => intro _ _ m hm; simp [passCarriedReads] at hm
  | cap w =>
      intro _ hAd m hm e he
      have hw : w ∈ r.addresses := hAd w (by simp [Expr.addresses])
      simp only [passCarriedReads, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
      obtain ⟨c, hc, hmc⟩ := hm
      have hcut : (w, c.1) ∈ circleCuts (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (routeRail X) (respellState p) := derivedCuts_of_mem_cutsAt (dd := fun _ => routeRecipeDatum X p) hc
      have hrl := rail_eq_false_of_mem_circleCuts _ _ hcut
      have hlt := lt_of_mem_circleCuts _ _ _ hcut
      rcases hmc with rfl | rfl <;> simp only [MemberRead.ends, List.mem_singleton] at he <;> subst he <;>
        exact hend w hw c.1 hlt hrl _
  | comp f g ihf ihg =>
      intro hTr hAd m hm e he
      rcases List.mem_append.mp hm with hm | hm
      · exact ihf (fun c hc => hTr c (List.mem_append_left _ hc))
          (fun a ha => hAd a (List.mem_append_left _ ha)) m hm e he
      · exact ihg (fun c hc => hTr c (List.mem_append_right _ hc))
          (fun a ha => hAd a (List.mem_append_right _ ha)) m hm e he
  | tensor f g ihf ihg =>
      intro hTr hAd m hm e he
      rcases List.mem_append.mp hm with hm | hm
      · exact ihf (fun c hc => hTr c (List.mem_append_left _ hc))
          (fun a ha => hAd a (List.mem_append_left _ ha)) m hm e he
      · exact ihg (fun c hc => hTr c (List.mem_append_right _ hc))
          (fun a ha => hAd a (List.mem_append_right _ ha)) m hm e he

include hT hprobes hSeg hF hR typed hs in
/-- **The carried positions of every node of the respelled terminal state read ends off the rails**
(Lemma 14.34): at a coupon node the exposed ends of its ports, at an owner those of its recipe, at a read layer the
exposed end of the letter of its start, inside its port. -/
theorem routeCut_nodeCarried :
    ∀ v < (respellState p).1.2.2.length,
      ∀ m ∈ nodeCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) v, ∀ e ∈ m.ends,
        e ∈ endsOf (routeRail X) (respellState p) := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  intro v hv m hm e he
  simp only [nodeCarriedReads] at hm
  rcases List.mem_append.mp hm with hm | hm
  · split at hm
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hm
      obtain ⟨k, hk, i, hi, rfl⟩ := hm
      simp only [MemberRead.ends, List.mem_singleton] at he
      subst he
      exact exposedEnd_mem hF hR hv hk hi (routeCut_portLetter X hT' hv hk hi)
    · rename_i r hr
      exact routeCut_passCarried hT hSeg typed hs hv hr r (fun c hc => hc) (fun a ha => ha) m hm e he
  · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hst1, hst2⟩ := List.mem_filter.mp hst
    simp only [MemberRead.ends, List.mem_singleton] at he
    subst he
    have hrp := of_decide_eq_true hst2
    have hk := List.idxOf_lt_length_of_mem hrp
    have hpo : portOf (respellState p) v ((vertexAt (respellState p) v).2.idxOf
        (readPort (readEnd ((routeDeco X p).prog (respellState p))) st)) =
          readPort (readEnd ((routeDeco X p).prog (respellState p))) st := by
      rw [portOf_eq _ hk, List.getElem_idxOf]
    have hi : (portWordAt ((routeDeco X p).words (respellState p))
        (readPorts st.2 (readEnd ((routeDeco X p).prog (respellState p)) st.2.2.1)).1).length <
          portLen (respellState p) (portOf (respellState p) v ((vertexAt (respellState p) v).2.idxOf
            (readPort (readEnd ((routeDeco X p).prog (respellState p))) st))) := by
      rw [hpo]
      exact readPos_lt_terminal (NT := (routeTableSide X).NT) (rail := routeRail X) hSeg hst1 _
    exact exposedEnd_mem hF hR hv hk hi (routeCut_portLetter X hT' hv hk hi)

include hT hprobes hSeg hF hR typed hs in
/-- **Every carried position of the tracking elimination of the route reads ends off the rails**
(Lemmas 14.34 and 14.37):
the carried positions of the nodes do, and the elimination only moves them and reads, at a
cap, the members of the runs of its two ports, whose ribbon letters are old. -/
theorem routeCut_carriedEnds {K' : Type} [Field K'] [StarRing K']
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K')
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a) (tl : ℕ) (coreOf : ℕ → Option CoreKind) :
    ∀ c ∈ (finalKt X' (routeTableSide X).NT T' (routeDeco X p) hpos tl coreOf (routeRail X)
        (respellState p)).2.2.2.1, ∀ e ∈ c.1.ends, e ∈ endsOf (routeRail X) (respellState p) :=
  carriedIn_finalKt X' (routeTableSide X).NT T' hpos tl coreOf (routeRail X)
    (routeCut_runsIn hT hprobes hSeg hF hR)
    (fun _ hv _ hq => List.mem_flatMap.mpr ⟨_, vertexAt_mem _ hv, hq⟩)
    (routeCut_nodeCarried hT hprobes hSeg hF hR typed hs)

include hT hprobes hSeg hF hR typed hs in
/-- **A carried position of the tracking elimination of the route whose letter is off the rails reads ends off the
rails** (the hypothesis of the shared positions on the carried entries): every carried position does. -/
theorem routeCut_carriedOff {K' : Type} [Field K'] [StarRing K']
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K')
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a) (tl : ℕ) (coreOf : ℕ → Option CoreKind) :
    ∀ c ∈ (finalKt X' (routeTableSide X).NT T' (routeDeco X p) hpos tl coreOf (routeRail X)
        (respellState p)).2.2.2.1,
      ((decoWordAt ((routeDeco X p).prog (respellState p)) c.2.1.1 c.2.1.2.2)[c.2.1.2.1]?).all
          (fun t => !routeRail X t.1) = true →
        ∀ e ∈ c.1.ends, e ∈ endsOf (routeRail X) (respellState p) :=
  fun c hc _ => routeCut_carriedEnds hT hprobes hSeg hF hR typed hs X' T' hpos tl coreOf c hc

end Facts

end Route

end CutGraph

end SymPlGH.Record.Direct
