module

public import SymPlGH.Even.Direct.Replay.ReplayNodesHv
public import SymPlGH.Even.Direct.DerivedCutsAll
public import SymPlGH.Even.Direct.OwnerLiveRoute
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.RecipeCupsOff
public import SymPlGH.Even.Direct.OwnerDeadEnds
public import SymPlGH.Even.Direct.DeadMoves
public import SymPlGH.Even.Direct.Route.RouteLeafRails
public import SymPlGH.Even.Direct.Route.RouteReplayInputs

/-!
# Every node of the compiled replay at the route has its strands in order at the lifts

Lemma 14.37.

At the respelled terminal state, in the decorated replay of the route, every owner has the facts of a route owner
(`routeOwnerHvFacts`): the facts of its starts (`ownerLiveFacts_route`); the ribbon and target segments of the decorated
replay (`routeDeco_laws`); its free table inputs reaching its target or a reader, the dead input ends being joined by
no strand (`ownerDead_of_deadOK`, from the invariant `DeadShapes` of the moves); the cuts of its circles at distinct
letters of its caps; the turn slots of its coupons on output letters off the rails or read by the text: none at the
occurrences, at the unit, the split and the closure of the island cores, the read gates of the strips and the leaves
on their output letters, the transport read by the reader of its new current (`tableTurnsAt_transport_route`); its
cups and read caps on words off the rails (`Expr.cupsIn_letters`); its target off the rails; a port or no turn slot,
a portless owner being a junction on the empty word (`PortsJunctionShapes`, `respellRel_junction`); and its tables
satisfying their links at every lift. So every node of the drawing has its strands in order at the lifts
(`routeNodes_hv`), the premise `hv` of `anchoredCL_replay`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Cups

/-- The letters of the cups of a recipe closing words off the rails are off the rails. -/
theorem Expr.cupsIn_letters {ws : WordProgram} {rail : Letter → Bool} :
    ∀ {r : Recipe}, r.CupsIn (fun w => ∀ a ∈ ws.word w, rail a = false) →
      ∀ w ∈ Expr.cupAddrs r, ∀ j < (ws.word w).length, rail (Expr.letterOf ws (w, j)) = false
  | .cup _, h, w, hw, j, hj => by
      rw [List.mem_singleton.mp hw] at hj ⊢
      refine h _ ?_
      simp only [Expr.letterOf]
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
  | .comp _ _, h, w, hw, j, hj => (List.mem_append.mp hw).elim (fun hw => Expr.cupsIn_letters h.1 w hw j hj)
      (fun hw => Expr.cupsIn_letters h.2 w hw j hj)
  | .tensor _ _, h, w, hw, j, hj => (List.mem_append.mp hw).elim (fun hw => Expr.cupsIn_letters h.1 w hw j hj)
      (fun hw => Expr.cupsIn_letters h.2 w hw j hj)
  | .coupon _ _ _, _, _, hw, _, _ => by simp [Expr.cupAddrs] at hw
  | .identity _, _, _, hw, _, _ => by simp [Expr.cupAddrs] at hw
  | .cap _, _, _, hw, _, _ => by simp [Expr.cupAddrs] at hw

/-- A respelling of a junction is a junction on a word of the same shape. -/
theorem respellRel_junction {ws ws' : WordProgram} {e₀ w : ℕ} {r' : Recipe}
    (h : Expr.RespellRel ws ws' (junctionRecipe e₀ w) r') :
    ∃ a b w', r' = .comp (.tensor (.identity a) (.identity b)) (.cup w') ∧ CopyRel ws ws' w w' := by
  unfold junctionRecipe at h
  rcases r' with _ | _ | _ | _ | ⟨f, g⟩ | _ <;> try exact (h : False).elim
  obtain ⟨h1, h2⟩ := h
  rcases g with _ | _ | ⟨w'⟩ | _ | _ | _ <;> try exact (h2 : False).elim
  rcases f with _ | _ | _ | _ | _ | ⟨f1, f2⟩ <;> try exact (h1 : False).elim
  rcases f1 with _ | ⟨a⟩ | _ | _ | _ | _ <;> try exact (h1.1 : False).elim
  rcases f2 with _ | ⟨b⟩ | _ | _ | _ | _ <;> try exact (h1.2 : False).elim
  exact ⟨_, _, _, rfl, h2⟩

/-- **The words of a recipe with its segments give those of each of its coupons.** -/
theorem wordsOK_triple {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    {NT : NodeTables R.signature} {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {P : DecoProgram} {X : CompressedExpansion R.signature}
    {carries : Fin R.signature.coupons → Bool} :
    ∀ {r : Recipe}, WordsOK NT ws ra cutsAt segs P X carries r → ∀ c ∈ recipeTriples r,
      WordsOK NT ws ra cutsAt segs P X carries (.coupon c.1 c.2.1 c.2.2)
  | .coupon l s t, h, c, hc => by
      rw [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact h
  | .comp _ _, h, c, hc => (List.mem_append.mp hc).elim (wordsOK_triple h.1 c) (wordsOK_triple h.2.1 c)
  | .tensor _ _, h, c, hc => (List.mem_append.mp hc).elim (wordsOK_triple h.1 c) (wordsOK_triple h.2 c)
  | .identity _, _, c, hc => absurd hc List.not_mem_nil
  | .cup _, _, c, hc => absurd hc List.not_mem_nil
  | .cap _, _, c, hc => absurd hc List.not_mem_nil

end Cups

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The table sources of the letters at the route. -/
abbrev routeLetterSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ :=
  letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

variable {H : Type} {d : ℕ}
  (letterCup : ∀ a : Letter,
    OExpr (routeRd X).signature [] [(routeEx X).letterOf a, (routeEx X).letterOf (dualLetter a)])
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (tabV : MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm))

/-- **The owners of the respelled terminal state of the route have the facts of route owners** (Lemma 14.37), in the
decorated replay of the route: from the shapes of the route, the cups of the owners off the rails, the dead input ends
of the owners joined by no strand, the owners ported or junctions, and the links of their tables at every lift. -/
theorem routeOwnerHvFacts {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (routeLetterSrc X) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (routeLetterSrc X) p)
    (hshapes : routeShapes X p) (hcups : CupsOffAt (routeRail X) p)
    (hdead : DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel p)
    (hports : PortsJunctionShapes p) (hty : p.1.OwnersTyped)
    (htables : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      LiftedLetters.TablesOKL (routeEx X) ((routeDeco X p).words (respellState p)) letterCup tabC tabF
        (routeTabOrig (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((routeDeco X p).words (respellState p)))
        (routeTabSteps (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((routeDeco X p).words (respellState p)))
        (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
          ((routeDeco X p).cutsAt (respellState p)) r))
    (hrl : ∀ a, (routeTableSide X).NT.readLetter a = (routeEx X).letterOf a)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (hoffOcc : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      ∀ c ∈ recipeTriples r, (routeTableSide X).NT.listOne c.1 = false → ∀ k,
      (routeTableSide X).NT.occOf c.1 (((routeDeco X p).words (respellState p)).word
        ((routeDeco X p).raOf (respellState p) c.2.1)) (((routeDeco X p).words (respellState p)).word
        ((routeDeco X p).raOf (respellState p) c.2.2)) = some k →
      ∀ j < (match decoderLeg (routeTableSide X).NT ((routeDeco X p).words (respellState p)) c.1
          ((routeDeco X p).raOf (respellState p) c.2.2) k with
        | some _ => ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).dropLast
        | none => (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).length,
        routeRail X (Expr.letterOf (respellState p).1.1 (c.2.2, j)) = false)
    (hTin : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1))[j]? = some s →
      segInFresh (routeTableSide X).NT ((routeDeco X p).segsAt (respellState p)) c.1
        ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j = true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
        ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      OwnerHvFacts (routeEx X) letterCup (routeCarry X) tabC tabF
        (routeTabOrig (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((routeDeco X p).words (respellState p)))
        (routeTabSteps (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((routeDeco X p).words (respellState p)))
        (routeTableSide X).NT (routeDeco X p) (respellState p) tabV (routeRail X) (fun _ _ _ _ _ _ => True)
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeChartL (routeTable X (routeTyping X)))
        (fun v => ownerLab (routeTableSide X).NT.listOne (routeLetterSrc X) (respellState p) v) v r := by
  intro v hv r hr
  have hwf := hT.wellFormed.recipes
  have L := routeDeco_laws X hT hprobes typed hlabels hLC
  have F := ownerLiveFacts_route X hT hprobes typed hlabels hLC hshapes letterCup tabV hrl hcapR hoffOcc hTin v hv r hr
  have hpure := (hshapes.pureCaps_respell hwf) v hv r hr
  obtain ⟨v₀, hv₀, r₀, hr₀, hrel⟩ := exists_respelled hwf hv hr
  have hD := hdead v₀ hv₀ r₀ hr₀ _ r hrel F.start.nodup F.start.once F.start.typed F.start.cont
  have hocc := (hshapes.occEmpty_respell hwf) v hv r hr
  refine
    { start := F.start
      rib := L.ribbons v hv
      tgt := (L.owners v hv r hr).2.2
      dead := ownerDead_of_deadOK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F.start hocc hD
      cutAll := fun y hy => exists_mem_derivedCutsAt (fun _ => routeRecipeDatum X p) (respellState p)
        (List.mem_flatMap.mpr ⟨v, hv, by simpa [nodeCircleCuts, hr] using hy⟩)
      cutNodup := fun w _ => routeDeco_cutsNodup X hwf w
      tableTurns := fun c hc => ?_
      cupOff := Expr.cupsIn_letters ((hcups.respell hwf) v hv r hr)
      capRead := fun w hw => ?_
      tgtOff := F.railTgt
      ports := ?_
      tables := htables v hv r hr }
  · -- the turn slots of the coupons
    by_cases hl : (routeTableSide X).NT.listOne c.1 = true
    · rcases route_tableKind_respell X hwf hshapes v hv r hr c hc hl with htl | ⟨k, hk⟩
      · have hsh' := F.start.readers.shape c hc hl
        obtain ⟨d, ds, hsp, hd⟩ := hsh'.head (by simp [headFresh, tableSrcAt, lineOut, htl])
        refine tableTurnsAt_transport_route _ _ _ _ _ _ _ _ _ _ _ F.start.fresh hl htl ⟨d, ds, hsp, hd⟩ ?_
        erw [nTurns_table]
        split
        · rename_i e he
          exact route_transportReads X _ _ _ e htl he
        · omega
      · obtain ⟨hlk, -⟩ := routeCoreOf_mem hk
        have hisl : ∃ sh, c.1 = (routeTable X (routeTyping X)).islandLabel sh := by
          rw [hlk]
          cases k <;> simp only [coreLabel] <;> exact ⟨_, rfl⟩
        obtain ⟨sh, hsh⟩ := hisl
        have hh : headFresh (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
            (routeChartL (routeTable X (routeTyping X))) c.1 = false := by
          have h1 := (routeTable X (routeTyping X)).islandLabel_ne_transportLabel sh
          have h2 := (routeTable X (routeTyping X)).islandLabel_not_mem_charts sh
          simp [headFresh, lineOut, routeChartL, hsh, h1, h2 false, h2 true]
        have hce := couponExpr_eq_table_of_headFresh (routeTableSide X).NT ((routeDeco X p).words (respellState p))
          F.start.fresh hl hh (s := (routeDeco X p).raOf (respellState p) c.2.1)
          (t := (routeDeco X p).raOf (respellState p) c.2.2)
        have hzero : (∃ s, k = .cu s) ∨ (∃ s, k = .dp s) ∨ (∃ s ch, k = .cl s ch) →
            TableTurnsAt (routeTableSide X).NT ((routeDeco X p).words (respellState p))
              ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
              ((routeDeco X p).segsAt (respellState p)) (routeEx X) letterCup (routeCarry X)
              (routeTabOrig (routeTable X (routeTyping X)).transportLabel
                (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                ((routeDeco X p).words (respellState p)))
              (routeTabSteps (routeTable X (routeTyping X)).transportLabel
                (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
                ((routeDeco X p).words (respellState p))) (respellState p).1.1
              (fun x => x ∈ Expr.positions (respellState p).1.1 r ∧
                routeRail X (Expr.letterOf (respellState p).1.1 x) = false) c := by
          intro hkind
          refine tableTurnsAt_zero _ _ _ _ _ _ _ _ _ _ _ _ ?_
          erw [hce, nTurns_table]
          split
          · rename_i e he
            have he' : (routeTableSide X).table c.1 _ _ = some e := he
            rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some (h := hk)] at he'
            exact (congrArg List.length (readSlots_coreAt_noRead (routeCouponsAt X (routeTyping X)) _ hkind he')).trans
              rfl
          · rfl
        cases k with
        | cu s => exact hzero (Or.inl ⟨s, rfl⟩)
        | dp s => exact hzero (Or.inr (Or.inl ⟨s, rfl⟩))
        | cl s ch => exact hzero (Or.inr (Or.inr ⟨s, ch, rfl⟩))
        | sl s =>
          have hst := ne_of_mem_recipeTriples r F.start.nodup c hc
          have htl : c.1 ≠ (routeTable X (routeTyping X)).transportLabel := by
            rw [hsh]; exact (routeTable X (routeTyping X)).islandLabel_ne_transportLabel sh
          have hsh' := F.start.readers.shape c hc hl
          obtain ⟨-, hn3, -⟩ := hsh'.strip htl s hk
          have haS := (recipeTriples_addresses r c hc).1
          have haT := (recipeTriples_addresses r c hc).2
          have hwS := routeDeco_word X hv hr haS
          have hwT := routeDeco_word X hv hr haT
          cases hent : (routeEx X).table c.1
              (portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) c.2.1, false))
              (portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) c.2.2, false))
            with
          | none =>
            refine tableTurnsAt_zero _ _ _ _ _ _ _ _ _ _ _ _ ?_
            erw [hce, nTurns_table, hent]
          | some e =>
            have hent' : (routeTableSide X).table c.1 _ _ = some e := hent
            obtain ⟨hvsh, hold, hlenR⟩ := route_slEntry X hk hent'
            simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, hwT] at hvsh hold hlenR
            set W := RouteCoupons.farWordOf ((respellState p).1.1.word c.2.2) with hW
            have hlenT : ((respellState p).1.1.word c.2.2).length = W.length + (3 + W.length) := by
              conv_lhs => rw [hvsh]
              simp [enlargedLegWord, WordNode.dualWord]
              omega
            refine tableTurnsAt_readFold _ _ _ _ _ _ _ _ _ _ _ _ hst W.length 3 hce ?_ ?_ hlenT ?_ ?_
            · erw [nTurns_table, hent]
              simpa [portWordAt, hwT, hW] using hlenR
            · simp only [routeTabOrig, htl, ↓reduceIte, hk, slOrig, portWordAt, Bool.false_eq_true, hwS, hwT, hn3]
              rfl
            · intro j hj
              have ha := F.start.readers.one _ haT
              have hl' := F.start.readers.len _ haT
              exact ⟨letPos_eq_index _ _ _ ha (by omega),
                letLen_eq_one _ _ _ (x := (c.2.2, j)) ha (by simp only; omega)⟩
            · intro j hj hj'
              refine ⟨List.mem_flatMap.mpr ⟨c.2.2, haT, (Expr.mem_posWord _).mpr ⟨rfl, hj⟩⟩, ?_⟩
              have hmem : Expr.letterOf (respellState p).1.1 (c.2.2, j) ∈ W ∨
                  Expr.letterOf (respellState p).1.1 (c.2.2, j) ∈ WordNode.dualWord W := by
                have hv' : (respellState p).1.1.word c.2.2 = W ++ (enlargedLegWord
                    ((routeTable X (routeTyping X)).L.strand s) ++ WordNode.dualWord W) := hvsh
                have hdl : (WordNode.dualWord W).length = W.length := by simp [WordNode.dualWord]
                simp only [Expr.letterOf]
                rw [hv']
                rcases hj' with hj' | hj'
                · left
                  rw [List.getD_append _ _ _ _ hj', List.getD_eq_getElem _ _ hj']
                  exact List.getElem_mem hj'
                · right
                  have hlg : (enlargedLegWord ((routeTable X (routeTyping X)).L.strand s)).length = 3 := by
                    simp [enlargedLegWord]
                  rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
                    List.getD_eq_getElem _ _ (by omega)]
                  exact List.getElem_mem _
              rcases hmem with hm | hm
              · exact routeRail_old X _ (hold _ hm)
              · obtain ⟨b, hb, he⟩ := mem_dualWord_fst hm
                exact routeRail_old X _ (he ▸ hold b hb)
        | dl s =>
          have hst := ne_of_mem_recipeTriples r F.start.nodup c hc
          have htl : c.1 ≠ (routeTable X (routeTyping X)).transportLabel := by
            rw [hsh]; exact (routeTable X (routeTyping X)).islandLabel_ne_transportLabel sh
          have haT := (recipeTriples_addresses r c hc).2
          have hwT := routeDeco_word X hv hr haT
          cases hent : (routeEx X).table c.1
              (portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) c.2.1, false))
              (portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) c.2.2, false))
            with
          | none =>
            refine tableTurnsAt_zero _ _ _ _ _ _ _ _ _ _ _ _ ?_
            erw [hce, nTurns_table, hent]
          | some e =>
            have hent' : (routeTableSide X).table c.1 _ _ = some e := hent
            have hlenR := route_dlEntry X hk hent'
            simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, hwT] at hlenR
            refine tableTurnsAt_leaf _ _ _ _ _ _ _ _ _ _ _ _ hst ((respellState p).1.1.word c.2.2).length hce ?_ ?_ ?_
              rfl ?_ ?_
            · erw [nTurns_table, hent]
              simpa [portWordAt, hwT] using hlenR
            · simp [routeTabOrig, htl, hk, portWordAt, hwT]
            · simp [routeTabSteps, htl, hk, portWordAt, hwT]
            · intro j hj
              have ha := F.start.readers.one _ haT
              have hl' := F.start.readers.len _ haT
              exact ⟨letPos_eq_index _ _ _ ha (by omega),
                letLen_eq_one _ _ _ (x := (c.2.2, j)) ha (by simp only; omega)⟩
            · have hin : (respellState p).1.1.word c.2.1 = [((routeTable X (routeTyping X)).L.strand s, true)] ++
                  ((respellState p).1.1.word c.2.2 ++ [((routeTable X (routeTyping X)).L.strand s, false)]) := by
                have he2 := hent'
                rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some (h := hk)] at he2
                simp only [RouteCoupons.coreAt] at he2
                split at he2
                · rename_i h
                  simpa [portWordAt, routeDeco_word X hv hr (recipeTriples_addresses r c hc).1, hwT] using h
                · cases he2
              have hoffR : ∀ c' ∈ recipeTriples r, (routeTableSide X).NT.listOne c'.1 = false →
                  ∀ j < ((respellState p).1.1.word c'.2.2).length - 1,
                    routeRail X (Expr.letterOf (respellState p).1.1 (c'.2.2, j)) = false := by
                intro c' hc' hl0 j hj
                obtain ⟨k, hk', -⟩ := (wordsOK_triple F.start.words c' hc').2.2.1 hl0
                have hlen := F.start.readers.len _ (recipeTriples_addresses r c' hc').2
                refine F.start.readers.offOcc c' hc' hl0 k hk' j ?_
                split <;> first | omega | (simp only [List.length_dropLast]; omega)
              intro j hj
              exact ⟨List.mem_flatMap.mpr ⟨c.2.2, haT, (Expr.mem_posWord _).mpr ⟨rfl, hj⟩⟩,
                routeLeafRails_respell X hwf typed hshapes hty hv hr hoffR hc hk hin j hj⟩
    · exact tableTurnsAt_zero _ _ _ _ _ _ _ _ _ _ _ _
        (nTurns_couponExpr_of_listOne_false _ _ _ _ (Bool.eq_false_iff.mpr hl))
  rotate_left
  · obtain ⟨v₀, hv₀, hsnd, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr₀, hr'', hrel, -⟩⟩ :=
      exists_rel_of_mem_right (respellState_nodes p hwf) v hv
    · rw [hvv, hl] at hr
      exact absurd hr Sum.inl_ne_inr
    · rw [hr''] at hr
      obtain rfl := Sum.inr.inj hr
      by_cases hp : v₀.2 = []
      · left
        obtain ⟨-, -, e₀, w, rfl, hw⟩ := hports.portless hty hv₀ hr₀ hp
        obtain ⟨a, b, w', rfl, hcw⟩ := respellRel_junction hrel
        have hw' : (respellState p).1.1.word w' = [] := by rw [CopyRel.word hcw, hw]
        have hwd : ((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) w') = [] := by
          rw [routeDeco_word X hv hr'' (by simp [Expr.addresses]), hw']
        simp [recipeC, translateRecipeCut, nTurns, wordCoords, turnCoords, portWordAt, hwd, WordNode.dualWord,
          readsSlots]
      · right
        rw [hsnd]
        exact hp
  have hcap := recipeCapsRead_cap _ _ _ _ _ r (hcapR v hv r hr) w hw
  have hword := routeDeco_word X hv hr (Expr.capAddrs_sub r w hw)
  simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, hword] at hcap
  rw [hcap]
  by_cases hrw : railWord (routeRail X) ((respellState p).1.1.word w) = true
  · exact Or.inl (by simp [hrw])
  · refine Or.inr ⟨by rw [hword]; simp [hrw], fun j hj => ?_⟩
    have hmem : Expr.letterOf (respellState p).1.1 (w, j) ∈ (respellState p).1.1.word w := by
      simp only [Expr.letterOf]
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    rcases (Expr.pureCaps_iff.mp hpure) w hw with h | h
    · exfalso
      apply hrw
      have hne : (respellState p).1.1.word w ≠ [] := List.ne_nil_of_length_pos (by omega)
      unfold railWord
      rw [Bool.and_eq_true]
      refine ⟨?_, List.all_eq_true.mpr h⟩
      cases hl : (respellState p).1.1.word w with
      | nil => exact absurd hl hne
      | cons _ _ => rfl
    · exact h _ hmem

/-- **Every node of the compiled replay of the route has its strands in order at the lifts** (Section 14): the premise
`hv` of `anchoredCL_replay` at the respelled terminal state, in the decorated replay of the route, its coupon nodes
occurrences of empty input and its owners with the facts of route owners (`routeOwnerHvFacts`). -/
theorem routeNodes_hv {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) {K' : Type} [Field K'] [StarRing K']
    (TR : ReplayTable K') {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (routeLetterSrc X) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (routeLetterSrc X) p)
    (hshapes : routeShapes X p) (hcups : CupsOffAt (routeRail X) p)
    (hdead : DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel p)
    (hports : PortsJunctionShapes p) (hty : p.1.OwnersTyped)
    (htables : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      LiftedLetters.TablesOKL (routeEx X) ((routeDeco X p).words (respellState p)) letterCup tabC tabF
        (routeTabOrig (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((routeDeco X p).words (respellState p)))
        (routeTabSteps (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((routeDeco X p).words (respellState p)))
        (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
          ((routeDeco X p).cutsAt (respellState p)) r))
    (hrl : ∀ a, (routeTableSide X).NT.readLetter a = (routeEx X).letterOf a)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (hoffOcc : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      ∀ c ∈ recipeTriples r, (routeTableSide X).NT.listOne c.1 = false → ∀ k,
      (routeTableSide X).NT.occOf c.1 (((routeDeco X p).words (respellState p)).word
        ((routeDeco X p).raOf (respellState p) c.2.1)) (((routeDeco X p).words (respellState p)).word
        ((routeDeco X p).raOf (respellState p) c.2.2)) = some k →
      ∀ j < (match decoderLeg (routeTableSide X).NT ((routeDeco X p).words (respellState p)) c.1
          ((routeDeco X p).raOf (respellState p) c.2.2) k with
        | some _ => ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).dropLast
        | none => (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).length,
        routeRail X (Expr.letterOf (respellState p).1.1 (c.2.2, j)) = false)
    (hTin : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1))[j]? = some s →
      segInFresh (routeTableSide X).NT ((routeDeco X p).segsAt (respellState p)) c.1
        ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j = true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
        ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1) :
    ∀ v ∈ (respellState p).1.2.2, NodeStrandFactsL (routeEx X) ((routeDeco X p).words (respellState p))
      ((routeDeco X p).addrOf (respellState p)) letterCup (routeCarry X) tabC tabF
      (routeTabOrig (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        ((routeDeco X p).words (respellState p)))
      (routeTabSteps (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        ((routeDeco X p).words (respellState p))) Tab (routeTableSide X).NT.listOne (routeLetterSrc X) (respellState p)
      (nodeExprReadsC (routeEx X) (routeTableSide X).NT TR (routeDeco X p).progOf (routeDeco X p).addrOf
        (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p))
      (nodeExprC (routeTableSide X).NT TR (respellState p).1.1 ((routeDeco X p).words (respellState p))
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).raOf (respellState p))
        (decoCapOf (routeTableSide X).NT (routeDeco X p) (respellState p)) v) v := by
  have hF := routeReplay_drawingFacts X hT hprobes typed hlabels hLC
  refine replayNodes_hv (routeEx X) letterCup (routeCarry X) tabC tabF _ _ Tab (routeTableSide X).NT TR
    (routeDeco X p) (respellState p) (fun _ _ _ _ _ _ => none) (routeRail X) (fun _ _ _ _ _ _ => True)
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (routeChartL (routeTable X (routeTyping X)))
    (fun v => ownerLab (routeTableSide X).NT.listOne (routeLetterSrc X) (respellState p) v) hrl
    (fun a => word_eraseDecorated _ a) hF.1 hF.2.2.1 (fun v hv l hl => ?_)
    (routeOwnerHvFacts X letterCup tabC tabF (fun _ _ _ _ _ _ => none) hT hprobes typed hlabels hLC hshapes hcups
      hdead hports hty htables hrl hcapR hoffOcc hTin)
  obtain ⟨h1, k, hk, hin, hout, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
  exact ⟨h1, k, hk, hin, hout⟩

end Route

end SymPlGH.Record.Direct
