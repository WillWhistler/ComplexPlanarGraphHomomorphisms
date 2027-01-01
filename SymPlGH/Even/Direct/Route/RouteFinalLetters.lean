module

public import SymPlGH.Even.Direct.Route.RouteCutCarriedOff
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase

/-!
# The carried positions of the route are at one-letter words

Lemma 14.34 (every segment of a recipe word is one letter; the
ports read leaf occurrences of their ribbons).

At the respelled terminal state of the route, in the decorated replay of the route, the word at every carried position
of the tracking elimination has at most one letter (`OneLetterAt`, `oneLetter_finalKt`): a segment of a port is a leaf
occurrence of the word of its ribbon (`oneLetter_port`), a segment of a recipe word reads one letter of the word
(`oneLetter_seg`), and the address `0` reads the empty word (`oneLetter_zero`); the carried positions of the nodes are
of these kinds (`oneLetter_passCarried`, `oneLetter_nodeCarried`), and so are the first letters of the runs of the
ports (`oneLetter_runsPos`), which the elimination carries to every position (`posIn_finalKt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A position at a word of at most one letter** in the decorated replay of the route. -/
def OneLetterAt (p : MacroState) (pos : ℕ × ℕ × Bool) : Prop :=
  (((routeDeco X p).prog (respellState p)).word pos.1).length ≤ 1

/-- **A word read as one letter in some orientation is a one-letter word.** -/
theorem oneLetter_of_decoWordAt {p : MacroState} {a : ℕ} {b : Bool} {t₀ : DecoLetter}
    (h : decoWordAt ((routeDeco X p).prog (respellState p)) a b = [t₀]) (i : ℕ) (b' : Bool) :
    OneLetterAt X p (a, i, b') := by
  have hl := congrArg List.length h
  rw [length_decoWordAt] at hl
  show (((routeDeco X p).prog (respellState p)).word a).length ≤ 1
  have : ((routeDeco X p).prog (respellState p)).len a = (((routeDeco X p).prog (respellState p)).word a).length :=
    rfl
  simp only [List.length_singleton] at hl
  omega

/-- **The address `0` reads the empty word.** -/
theorem oneLetter_zero (p : MacroState) (i : ℕ) (b : Bool) : OneLetterAt X p (0, i, b) := by
  show (((routeDeco X p).prog (respellState p)).word 0).length ≤ 1
  have h0 : ((routeDeco X p).prog (respellState p)).word 0 = [] := word_compressDeco_zero _ _
  rw [h0]
  simp

variable {X}

section Facts

variable {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
  (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
  (hSeg : SegFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
  (hF : PortFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))

include hT hprobes in
/-- **A segment of a port of the respelled terminal state is a one-letter word** (Lemma 14.34): a leaf occurrence of the
word of its ribbon. -/
theorem oneLetter_port {qp : ℕ × Bool} (hq : qp ∈ (respellState p).1.2.2.flatMap Prod.snd)
    {s : ℕ × Bool × Bool × ℕ} (hs : s ∈ (routeDeco X p).portSegs (respellState p) qp) (i : ℕ) (b : Bool) :
    OneLetterAt X p (s.1, i, b) := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
  set dd : MacroState → RecipeDatum := fun _ => routeRecipeDatum X p with hdd
  rw [routeDeco_eq_termDeco] at hs
  obtain ⟨x, hx, hsx⟩ := mem_portSegs_terminal hs
  have hplain : ((routeDeco X p).prog (respellState p)).Plain := plain_compressDeco (plain_derivedProg dd _)
  obtain ⟨t₀, -, hxt⟩ := exists_of_forall₂_mem (forall₂_occs_word hplain (wrapperAddr (respellState p) qp.1)) hx
  rw [hsx]
  exact oneLetter_of_decoWordAt X hxt i b

include hSeg in
/-- **A segment of a recipe word of an owner is a one-letter word**, the letter of the word at its place. The rail fact
of the letter is not used. -/
theorem oneLetter_seg {v : ℕ} (hv : v < (respellState p).1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt (respellState p) v).1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) {j : ℕ}
    (hj : j < ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length)
    (_hrail : routeRail X (Expr.letterOf (respellState p).1.1 (a, j)) = false) (i : ℕ) (b : Bool) :
    OneLetterAt X p
      (((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a))[j].1, i, b) := by
  have h := segLetter_route hSeg hv hr ha
  have hj' : j < ((respellState p).1.1.word a).length := h.length_eq ▸ hj
  have hs : SegLetter ((routeDeco X p).prog (respellState p)) (respellState p)
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a))[j]
      ((respellState p).1.1.word a)[j] := by
    simpa using h.get hj hj'
  exact oneLetter_of_decoWordAt X hs i b

variable (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p)

include hT hSeg typed hs in
/-- **The carried positions of an owner of the respelled terminal state read letters off the rails**
(Lemmas 14.34 and 14.37): an occurrence carries the empty source and the letters of its target, old letters but the
strand leg of a decoder, which it drops; a table of list `1` carries a read input and a fresh output only at the
transport, its old and new currents, bank letters (Lemma 14.24); a cap carries both readings of its cut letters, off
the
rails. -/
theorem oneLetter_passCarried {v : ℕ} (hv : v < (respellState p).1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt (respellState p) v).1 = .inr r) (cw cv : ℕ → List AccTerm) :
    ∀ r' : SymPlGH.Record.Direct.Expr, (∀ c ∈ recipeTriples r', c ∈ recipeTriples r) →
      (∀ a ∈ r'.addresses, a ∈ r.addresses) → ∀ (offW offV : ℕ) (ms : List AccTerm),
      ∀ c ∈ passCarried (routeTableSide X).NT ((routeDeco X p).words (respellState p))
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
        ((routeDeco X p).segsAt (respellState p)) cw cv ((routeDeco X p).prog (respellState p)) r' offW offV ms,
        OneLetterAt X p c.2.1 := by
  have hvm := vertexAt_mem _ hv
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have occE := RouteOwnerShapes.occEmpty_respell hs hT.wellFormed.recipes _ hvm r hr
  have legsP := RouteOwnerShapes.legs_respell hs hT.wellFormed.recipes
  have hwa : ∀ a ∈ r.addresses, a ∈ recipeAddrs (respellState p) := fun a ha => recipeAddrs_of_owner hvm hr ha
  have hwords : ∀ a ∈ r.addresses, ((routeDeco X p).words (respellState p)).word
      ((routeDeco X p).raOf (respellState p) a) = (respellState p).1.1.word a :=
    fun a ha => words_derivedRa _ _ (hwa a ha)
  have hlenA : ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p)
      ((routeDeco X p).raOf (respellState p) a)).length = ((respellState p).1.1.word a).length :=
    fun a ha => (segLetter_route hSeg hv hr ha).length_eq
  have hlet : ∀ a j (hj : j < ((respellState p).1.1.word a).length),
      Expr.letterOf (respellState p).1.1 (a, j) = ((respellState p).1.1.word a)[j] := by
    intro a j hj
    unfold Expr.letterOf
    exact List.getD_eq_getElem _ _ hj
  intro r'
  induction r' with
  | coupon l s t =>
      intro hTr hAd offW offV ms c hc
      have hc' : (l, s, t) ∈ recipeTriples r := hTr _ (by simp [recipeTriples])
      have hs' : s ∈ r.addresses := hAd s (by simp [Expr.addresses])
      have ht' : t ∈ r.addresses := hAd t (by simp [Expr.addresses])
      simp only [passCarried] at hc
      split_ifs at hc with hl1
      · rcases List.mem_append.mp hc with hc | hc
        · unfold inCarried at hc
          split at hc
          · obtain ⟨j, hj, hjf, hpos⟩ := mem_freshCarried_pos hc
            rw [hpos]
            simp only [segInFresh, segInFlags, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
              Option.map_some, Option.getD_some] at hjf
            change (routeInFlags (routeTable X (routeTyping X)).transportLabel l _
              ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t)).length).getD j
                false = true at hjf
            obtain ⟨htl, hjl⟩ := routeInFlags_spec hjf
            obtain ⟨htr, -, -, -, -, -, -⟩ := typed'.2.2.2 _ hvm r hr _ hc'
            obtain ⟨Y, M, -, hM, hsrc, -⟩ := htr htl
            have hls := hlenA s hs'
            have hjw : j < ((respellState p).1.1.word s).length := by omega
            have hjY : j = Y.length := by
              have := congrArg List.length hsrc
              simp only [List.length_append, List.length_singleton] at this
              omega
            refine oneLetter_seg hSeg hv hr hs' hj ?_ 0 _
            rw [hlet s j hjw]
            simp only [show ((respellState p).1.1.word s) = _ from hsrc, hjY, List.getElem_concat_length]
            refine routeRail_old X _ ?_
            have hMb : M ∈ (routeLetters X).bankLetterList := hM
            obtain ⟨s'', A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hMb
            change M ∈ (routeLetters X).oldLetters
            rw [← hA]
            exact (routeLetters X).bankKey_mem s'' A
          · simp at hc
        obtain ⟨j, hj, hjf, hpos⟩ := mem_freshCarried_pos hc
        rw [hpos]
        change (routeFreshFlags (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (routeChartL (routeTable X (routeTyping X))) l _ _).getD j false = true at hjf
        rw [getD_routeFreshFlags] at hjf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hjf
        obtain ⟨⟨rfl, -⟩, hf⟩ := hjf
        obtain ⟨htr, -, -, -, -, nochart, -⟩ := typed'.2.2.2 _ hvm r hr _ hc'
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
        refine oneLetter_seg hSeg hv hr ht' hj ?_ 0 _
        rw [hlet t 0 h0]
        simp only [show ((respellState p).1.1.word t) = _ from htgt, List.getElem_cons_zero]
        refine routeRail_old X _ ?_
        have hbank := TransportLabel.trW_mem (routeLetters X).letterTr {N | N ∈ (routeLetters X).bankLetterList}
          (fun y N hN => (routeLetters X).letterTr_mem_bankLetterList y hN) Y M hM
        obtain ⟨s'', A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hbank
        change trW (routeLetters X).letterTr Y M ∈ (routeLetters X).oldLetters
        rw [← hA]
        exact (routeLetters X).bankKey_mem s'' A
      · have hl1' : (routeTableSide X).NT.listOne l = false := by simpa using hl1
        split at hc
        · rename_i k hk
          rw [hwords s hs', hwords t ht'] at hk
          obtain ⟨-, -, hlab, hty⟩ := routeNT_occOf X hk
          rcases List.mem_append.mp hc with hc | hc
          · obtain ⟨j, hj, -, -⟩ := mem_carriedAt_pos hc
            rw [hlenA s hs', occE _ hc' hl1'] at hj
            exact absurd hj (Nat.not_lt_zero _)
          · split at hc
            · obtain ⟨j, hj, i, hpos⟩ := mem_carriedAt_pos hc
              rw [hpos, List.getElem_dropLast]
              rw [List.length_dropLast] at hj
              have hjw : j < ((respellState p).1.1.word t).length := by rw [← hlenA t ht']; omega
              refine oneLetter_seg hSeg hv hr ht' (by omega) ?_ i _
              rw [hlet t j hjw]
              refine routeRail_old X _ ?_
              rcases hlab with hold | hext
              · exact (routeOldType X hold hty).2 _ (List.getElem_mem hjw)
              · obtain ⟨s'', hd⟩ := routeExtra_decoder X hext hl1'
                refine (routeDecoderType X hd hty).2 _ ?_
                rw [List.mem_iff_getElem]
                refine ⟨j, ?_, by rw [List.getElem_dropLast]⟩
                rw [List.length_dropLast, ← hlenA t ht']
                omega
            · rename_i hnone
              obtain ⟨j, hj, i, hpos⟩ := mem_carriedAt_pos hc
              rw [hpos]
              have hjw : j < ((respellState p).1.1.word t).length := by rw [← hlenA t ht']; exact hj
              rcases hlab with hold | hext
              · refine oneLetter_seg hSeg hv hr ht' hj ?_ i _
                rw [hlet t j hjw]
                exact routeRail_old X _ ((routeOldType X hold hty).2 _ (List.getElem_mem hjw))
              · exfalso
                obtain ⟨s'', hd⟩ := routeExtra_decoder X hext hl1'
                have hrel := decoderLeg_copyRel (routeTableSide X).NT
                  (copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) (hwa t ht')) l k
                have hst := routeDecoderLeg_state X legsP hvm hr hc' hd hk
                cases hl : decoderLeg (routeTableSide X).NT (respellState p).1.1 l t k with
                | none => exact hst hl
                | some b =>
                    rw [hl] at hrel
                    have hnone' : decoderLeg (routeTableSide X).NT
                        (compressWords (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)) l
                        (derivedRa (fun _ => routeRecipeDatum X p) (respellState p) t) k = none := hnone
                    rw [hnone'] at hrel
                    cases hrel
        · simp at hc
  | identity _ => intro _ _ _ _ _ c hc; simp [passCarried] at hc
  | cup _ => intro _ _ _ _ _ c hc; simp [passCarried] at hc
  | cap w =>
      intro _ hAd offW offV ms c hc
      have hw : w ∈ r.addresses := hAd w (by simp [Expr.addresses])
      simp only [passCarried, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨ci, hci, hcc⟩ := hc
      have hcm : ci.1 ∈ (routeDeco X p).cutsAt (respellState p) w := by
        rw [List.mem_zipIdx_iff_getElem?] at hci
        exact List.mem_of_getElem? hci
      have hcut := derivedCuts_of_mem_cutsAt (dd := fun _ => routeRecipeDatum X p) hcm
      have hrl := rail_eq_false_of_mem_circleCuts _ _ hcut
      have hlt := lt_of_mem_circleCuts _ _ _ hcut
      have hlt' : ci.1.1 < ((routeDeco X p).segsAt (respellState p)
          ((routeDeco X p).raOf (respellState p) w)).length := by rw [hlenA w hw]; exact hlt
      have hseg : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) w)).getD ci.1.1
          (0, false, false, 0) = ((routeDeco X p).segsAt (respellState p)
            ((routeDeco X p).raOf (respellState p) w))[ci.1.1] := List.getD_eq_getElem _ _ hlt'
      rcases hcc with rfl | rfl <;> (dsimp only; rw [hseg]; exact oneLetter_seg hSeg hv hr hw hlt' hrl _ _)
  | comp f g ihf ihg =>
      intro hTr hAd offW offV ms c hc
      simp only [passCarried] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ihf (fun c hc => hTr c (List.mem_append_left _ hc))
          (fun a ha => hAd a (List.mem_append_left _ ha)) _ _ _ c hc
      · exact ihg (fun c hc => hTr c (List.mem_append_right _ hc))
          (fun a ha => hAd a (List.mem_append_right _ ha)) _ _ _ c hc
  | tensor f g ihf ihg =>
      intro hTr hAd offW offV ms c hc
      simp only [passCarried] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ihf (fun c hc => hTr c (List.mem_append_left _ hc))
          (fun a ha => hAd a (List.mem_append_left _ ha)) _ _ _ c hc
      · exact ihg (fun c hc => hTr c (List.mem_append_right _ hc))
          (fun a ha => hAd a (List.mem_append_right _ ha)) _ _ _ c hc

include hT hprobes hSeg typed hs in
/-- **The carried positions of every node of the respelled terminal state read letters off the
rails** (Lemma 14.34): at a coupon node the letters of its ports, at an owner those of its recipe,
at a read layer the letter of
its start in its port, or the address `0`. -/
theorem oneLetter_nodeCarried {K' : Type} [Field K'] [StarRing K']
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K') {v : ℕ}
    (hv : v < (respellState p).1.2.2.length) :
    ∀ c ∈ decoCarriedOf X' (routeTableSide X).NT T' (routeDeco X p) (respellState p) (vertexAt (respellState p) v),
      OneLetterAt X p c.2.1 := by
  intro c hc
  simp only [decoCarriedOf, nodeCarriedOf] at hc
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · obtain ⟨j, hj, i, hpos⟩ := mem_carriedAt_pos hc
      rw [hpos]
      obtain ⟨qp, hqp, hsq⟩ := List.mem_flatMap.mp (List.getElem_mem hj)
      exact oneLetter_port hT hprobes (List.mem_flatMap.mpr ⟨_, vertexAt_mem _ hv, hqp⟩) hsq i _
    · rename_i r hr
      exact oneLetter_passCarried hT hSeg typed hs hv hr _ _ r (fun _ h => h) (fun _ h => h) 0 0 [] c hc
  · obtain ⟨q0, hq0, h⟩ := mem_readsCarried_pos hc
    rcases h with ⟨j, hj, i, hpos⟩ | hpos <;> rw [hpos]
    · exact oneLetter_port hT hprobes (List.mem_flatMap.mpr ⟨_, vertexAt_mem _ hv, hq0⟩) (List.getElem_mem hj) i _
    · exact oneLetter_zero X p 0 false

include hT hprobes hF in
/-- **The first letters of the runs of the ports of the respelled terminal state are off the rails**, with every port
its other end. -/
theorem oneLetter_runsPos :
    RunsPos (routeDeco X p) (respellState p) ((respellState p).1.2.2.flatMap Prod.snd) (OneLetterAt X p) := by
  refine ⟨fun qp hq => ?_, fun qp hq j => ?_⟩
  · obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
    exact hF.dual v hv qp hqv
  · have hsw : portSegsW ((routeDeco X p).segsOf (respellState p)) qp =
        segPairs ((routeDeco X p).portSegs (respellState p) qp) :=
      portSegsW_segPairs ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) qp
    unfold runLetterW
    rw [hsw]
    by_cases hj : j < ((routeDeco X p).portSegs (respellState p) qp).length
    · have hj' : j < (segPairs ((routeDeco X p).portSegs (respellState p) qp)).length := by
        simpa [segPairs] using hj
      rw [List.getD_eq_getElem _ _ hj']
      simp only [segPairs, List.getElem_map]
      exact oneLetter_port hT hprobes hq (List.getElem_mem hj) 0 _
    · rw [List.getD_eq_default _ _ (by simp [segPairs]; omega)]
      exact oneLetter_zero X p 0 false

include hT hprobes hSeg hF typed hs in
/-- **Every carried position of the tracking elimination of the route is at a word of at most one letter**
(Lemma 14.34): the segments of the ports, the segments of the recipe words and the address `0`, carried along
the elimination (`posIn_finalKt`). -/
theorem oneLetter_finalKt {K' : Type} [Field K'] [StarRing K']
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K')
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a) (tl : ℕ) (coreOf : ℕ → Option CoreKind) :
    ∀ c ∈ (finalKt X' (routeTableSide X).NT T' (routeDeco X p) hpos tl coreOf (routeRail X)
        (respellState p)).2.2.2.1, OneLetterAt X p c.2.1 :=
  posIn_finalKt X' (routeTableSide X).NT T' hpos tl coreOf (routeRail X) (oneLetter_runsPos hT hprobes hF)
    (fun _ hv _ hq => List.mem_flatMap.mpr ⟨_, vertexAt_mem _ hv, hq⟩)
    (fun _ hv => oneLetter_nodeCarried hT hprobes hSeg typed hs X' T' hv)

include hT hprobes hSeg hF typed hs in
/-- **Every carried entry of the oracle elimination of the route is at a word of at most one letter**: the oracle and
the tracking elimination have one list of carried positions (`carried_snd_route`). -/
theorem oneLetter_decoFinalW
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ e ∈ (decoFinalW ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.2, OneLetterAt X p e.2.1 := by
  intro e he
  have hmem : e.2 ∈ (decoFinalW ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).2.2.2.map Prod.snd := List.mem_map_of_mem he
  rw [carried_snd_route X hT hprobes typed hlabels hLC hpos] at hmem
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
  rw [← hce]
  exact oneLetter_finalKt hT hprobes hSeg hF typed hs _ _ hpos _ _ c hc

end Facts

end Route

end CutGraph

end SymPlGH.Record.Direct
