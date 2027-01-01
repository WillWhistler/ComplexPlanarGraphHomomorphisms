module

public import SymPlGH.Even.Direct.Elim.ElimShapes
public import SymPlGH.Even.Direct.Route.RouteDecoClosed
public import SymPlGH.Even.Direct.ReadEndCuts

/-!
# The compiled expressions of the decorated replay and of the drawing at the route are of one shape

For Lemma 14.34: each stored word has an immutable address, at a cut the new pieces get fresh addresses, and a start
reader is applied after the stored state, directly on the indicated letter.

At the respelled terminal state of the route the decorated replay and the drawing with the cuts of its circles carry
the same words at the ribbons and copies of the recipe words, and they cut the same circles at the same letters
(`hcutsEq`): the pieces of every cut and of every strand start have the same words on both sides (`cutPieces_erase`).
When every representative start is read at the same end on both sides (`hends`: the orientation of the letter of the
start in its ribbon), the readers of the starts, the compiled caps and the expressions of the nodes are of one shape
over the two programs, and so are the two compiled expressions, through the elimination
(`sameShape_closeNodes_eliminate`). Expressions of one shape have one expansion (`routeDeco_expandVars_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Generic facts -/

section Generic

/-- **Two lists zipped with one list of first components**, related componentwise. -/
theorem forall₂_zip_zip {α β γ : Type} {R1 : α → β → Prop} {R2 : α → γ → Prop} :
    ∀ {L : List α} {ts : List β} {ts' : List γ}, List.Forall₂ R1 L ts → List.Forall₂ R2 L ts' →
      List.Forall₂ (fun x y => x ∈ L.zip ts ∧ y ∈ L.zip ts' ∧ x.1 = y.1 ∧ R1 x.1 x.2 ∧ R2 y.1 y.2)
        (L.zip ts) (L.zip ts')
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 r1, .cons h2 r2 =>
      .cons ⟨List.mem_cons_self, List.mem_cons_self, rfl, h1, h2⟩
        ((forall₂_zip_zip r1 r2).imp fun _ _ h =>
          ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2.1, h.2.2⟩)

/-- **Two lists zipped with two equal lists of first components**, related componentwise. -/
theorem forall₂_zip_zip' {α β γ : Type} {R1 : α → β → Prop} {R2 : α → γ → Prop} {L L' : List α} {ts : List β}
    {ts' : List γ} (hL : L = L') (h1 : List.Forall₂ R1 L ts) (h2 : List.Forall₂ R2 L' ts') :
    List.Forall₂ (fun x y => x.1 = y.1 ∧ R1 x.1 x.2 ∧ R2 y.1 y.2) (L.zip ts) (L'.zip ts') := by
  subst hL
  exact (forall₂_zip_zip h1 h2).imp fun _ _ h => h.2.2

/-- **The entries of two related lists at the same selected keys are related.** -/
theorem forall₂_filterMap_key {α β γ : Type} (P : α → Prop) [DecidablePred P] {R : β → γ → Prop} :
    ∀ {l : List (α × β)} {l' : List (α × γ)}, List.Forall₂ (fun x y => x.1 = y.1 ∧ (P x.1 → R x.2 y.2)) l l' →
      List.Forall₂ R (l.filterMap fun c => if P c.1 then some c.2 else none)
        (l'.filterMap fun c => if P c.1 then some c.2 else none) := by
  intro l l' h
  induction h with
  | nil => exact .nil
  | @cons x y l l' hxy _ ih =>
      obtain ⟨h1, h2⟩ := hxy
      by_cases hp : P x.1
      · have hp' : P y.1 := h1 ▸ hp
        simp only [List.filterMap_cons, hp, hp', ↓reduceIte]
        exact .cons (h2 hp) ih
      · have hp' : ¬ P y.1 := h1 ▸ hp
        simp only [List.filterMap_cons, hp, hp', ↓reduceIte]
        exact ih

/-- **The words of the three pieces of a cut** in an extension of the program with the cut: the prefix, the letter and
the suffix of the word cut. -/
theorem cutPieces_erase {ps qs R : DecoProgram} {addr : ℕ → ℕ} {s : StrandStart} {t : ℕ × ℕ × ℕ}
    (h : CutPieces ps qs addr s t) (hqR : ∃ extra, R = qs ++ extra) (hpq : ∃ extra, qs = ps ++ extra)
    (hA : addr s.1 < ps.length) :
    (eraseDecorated R).word t.1 = ((eraseDecorated R).word (addr s.1)).take s.2 ∧
      (eraseDecorated R).word t.2.1 = (((eraseDecorated R).word (addr s.1)).take (s.2 + 1)).drop s.2 ∧
      (eraseDecorated R).word t.2.2 = ((eraseDecorated R).word (addr s.1)).drop (s.2 + 1) := by
  obtain ⟨l1, l2, l3, w1, w2, w3⟩ := h
  have hA' : (eraseDecorated R).word (addr s.1) = (ps.word (addr s.1)).map Prod.fst := by
    rw [← word_eraseDecorated, word_extends (extends_trans hpq hqR) hA]
  refine ⟨?_, ?_, ?_⟩
  · rw [← word_eraseDecorated, word_extends hqR l1, w1, hA', List.map_take]
  · rw [← word_eraseDecorated, word_extends hqR l2, w2, hA', List.map_drop, List.map_take]
  · rw [← word_eraseDecorated, word_extends hqR l3, w3, hA', List.map_drop]

/-- **The strand starts of two compiles correspond**: the same starts, with the pieces of their cuts. -/
theorem forall₂_startPieces {progOf progOf' : MacroState → DecoProgram} {addrOf addrOf' : MacroState → ℕ → ℕ}
    (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length)
    (starts' : ∀ s ∈ labelStarts p, addrOf' p s.1 < (progOf' p).length)
    {R : StrandStart × (ℕ × ℕ × ℕ) → StrandStart × (ℕ × ℕ × ℕ) → Prop}
    (h : ∀ st st', st ∈ startPieces progOf addrOf p → st' ∈ startPieces progOf' addrOf' p → st.1 = st'.1 →
      CutPieces (progOf p ++ [DecoNode.empty]) (compressDeco progOf addrOf p) (addrOf p) st.1 st.2 →
      CutPieces (progOf' p ++ [DecoNode.empty]) (compressDeco progOf' addrOf' p) (addrOf' p) st'.1 st'.2 →
        R st st') :
    List.Forall₂ R (startPieces progOf addrOf p) (startPieces progOf' addrOf' p) :=
  (forall₂_zip_zip (compressDeco_spec progOf addrOf p starts).2 (compressDeco_spec progOf' addrOf' p starts').2).imp
    fun x y hxy => h x y hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2.1 hxy.2.2.2.2

end Generic

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The cut pieces of the decorated replay at a cap word, by the cuts of the datum. -/
theorem map_snd_derivedCutsAt (dd : MacroState → RecipeDatum) (p : MacroState) (w : ℕ) :
    (derivedCutsAt dd p w).map Prod.snd =
      ((dd p).cuts.zip (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2).filterMap
        fun c => if c.1.1 = w then some c.2 else none := by
  unfold derivedCutsAt
  rw [List.map_filterMap]
  congr 1
  funext c
  split_ifs <;> rfl

/-- **The decorated replay of the route and the drawing with the cuts of its circles compile to one expansion**
(Lemma 14.34): at the respelled terminal state, when the circles are cut at the cuts of the
recipe datum of the route and every representative start is read at the same end of its ribbon in the replay of the
starts as in the drawing, the compiled expressions with the readers at the cuts have one expansion. -/
theorem routeDeco_expandVars_cut {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (cutsOf : MacroState → List (ℕ × ℕ)) (hcutsEq : cutsOf (respellState p) = (routeRecipeDatum X p).cuts)
    (hends : ∀ s ∈ labelStarts (respellState p),
      (((ribbonProgram (respellState p)).occs (wrapperAddr (respellState p) s.1))[s.2]?).map Prod.snd =
        (((drawingProg (respellState p)).occs (drawingAddr (respellState p) s.1))[s.2]?).map Prod.snd) :
    CExpr.expandVars (routeCompileX X) (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
        (compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
          (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
          (respellState p)) =
      CExpr.expandVars (routeCompileX X) (EvenDatumCore.routeWordsC cutsOf (respellState p))
        (routeCompileC X cutsOf (respellState p)) := by
  set p' := respellState p with hp'
  set dd : MacroState → RecipeDatum := fun _ => routeRecipeDatum X p with hdd
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hcuts' : cutsOf p' = (dd p').cuts := by
    rw [hdd]
    exact hcutsEq
  show CExpr.expandVars (routeCompileX X) (compressWords (derivedProg dd) wrapperAddr p')
      (compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X)) (derivedProg dd)
        wrapperAddr (derivedRa dd) (decoCapOf (routeTableSide X).NT (routeDeco X p)) p') =
    CExpr.expandVars (routeCompileX X) (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p')
      (compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (drawingProgCut fun _ => cutsOf p') drawingAddr drawingRa (routeCutCap (fun _ => cutsOf p') (routeCompileX X))
        p')
  -- the starts lie in both programs
  have startsD : ∀ s ∈ labelStarts p', wrapperAddr p' s.1 < (derivedProg dd p').length :=
    fun s _ => wrapperAddr_lt_derivedProg dd p' s.1
  have startsd : ∀ s ∈ labelStarts p',
      drawingAddr p' s.1 < (drawingProgCut (fun _ => cutsOf p') p').length :=
    fun s _ => (drawingProgCut_ribbons (fun _ => cutsOf p') p' s.1).1
  have starts0 : ∀ s ∈ labelStarts p', drawingAddr p' s.1 < (drawingProg p').length :=
    fun s _ => (drawingProg_spec p' s.1).1
  -- the extensions of the programs
  obtain ⟨xD, hxD⟩ := compressDeco_derived_ext dd p'
  obtain ⟨xR, hxR⟩ := derivedProg_eq dd p'
  obtain ⟨xd, hxd⟩ := (compressDeco_spec (drawingProgCut fun _ => cutsOf p') drawingAddr p' startsd).1
  obtain ⟨xc, hxc⟩ := (drawingProgCut_spec (fun _ => cutsOf p') p').1
  have eD : ∃ extra, compressDeco (derivedProg dd) wrapperAddr p' = derivedProg dd p' ++ extra :=
    ⟨[DecoNode.empty] ++ xD, by rw [hxD, List.append_assoc]⟩
  have ed : ∃ extra, compressDeco (drawingProgCut fun _ => cutsOf p') drawingAddr p' =
      drawingProgCut (fun _ => cutsOf p') p' ++ extra :=
    ⟨[DecoNode.empty] ++ xd, by rw [hxd, List.append_assoc]⟩
  -- the words at the ribbons
  have hribD : ∀ e ∈ p'.1.ribbonNames,
      (compressWords (derivedProg dd) wrapperAddr p').word (wrapperAddr p' e) = macroWord p'.1 e := by
    intro e he
    change (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p')).word (wrapperAddr p' e) = _
    rw [← word_eraseDecorated, word_compressDeco_derived dd _ (wrapperAddr_lt_derivedProg dd _ e),
      word_extends (derivedProg_eq dd _) (wrapperAddr_lt _ e)]
    exact ribbonLetters_of_history hT'.history he
  have hribd : ∀ e, (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').word (drawingAddr p' e) =
      macroWord p'.1 e := fun e => by
    rw [compressWords_word _ _ p' startsd (drawingProgCut_ribbons (fun _ => cutsOf p') p' e).1,
      (drawingProgCut_ribbons (fun _ => cutsOf p') p' e).2]
  have hribd0 : ∀ e, (compressWords drawingProg drawingAddr p').word (drawingAddr p' e) = macroWord p'.1 e :=
    fun e => by rw [compressWords_word drawingProg drawingAddr p' starts0 (drawingProg_spec p' e).1,
      (drawingProg_spec p' e).2]
  have hw : ∀ e, e ∈ p'.1.ribbonNames →
      (compressWords (derivedProg dd) wrapperAddr p').word (wrapperAddr p' e) =
        (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').word (drawingAddr p' e) :=
    fun e he => (hribD e he).trans (hribd e).symm
  have h0 : (compressWords (derivedProg dd) wrapperAddr p').word (derivedProg dd p').length =
      (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').word
        (drawingProgCut (fun _ => cutsOf p') p').length := by
    rw [compressWords_empty _ _ p' startsD, compressWords_empty _ _ p' startsd]
  have hports : ∀ v ∈ p'.1.2.2, ∀ q ∈ v.2, q.1 ∈ p'.1.ribbonNames :=
    fun v hv q hq => hT'.wellFormed.ports v hv q hq
  -- the copies of the recipe words
  have hcopy : ∀ v ∈ p'.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses,
      CopyRel (compressWords (derivedProg dd) wrapperAddr p')
          (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p') (derivedRa dd p' w) (drawingRa p' w) ∧
        derivedRa dd p' w < (compressWords (derivedProg dd) wrapperAddr p').length ∧
        drawingRa p' w < (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').length := by
    intro v hv r hr w hw'
    have hwl : w < p'.1.1.length := addresses_lt _ r (hT'.wellFormed.recipes v hv r hr) w hw'
    have hra : drawingRa p' w = w := Nat.min_eq_left hwl.le
    have hd : CopyRel p'.1.1 (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p') w w :=
      copyRel_of_getD w fun i hi => routeWordsC_getD cutsOf p' (by omega)
    rw [hra]
    exact ⟨(copyRel_derivedRa dd p' (recipeAddrs_of_owner hv hr hw')).symm.trans hd, raOf_lt_routeDeco X p p' w,
      lt_length_routeWordsC cutsOf p' hwl⟩
  -- the empty word at the address 0
  have hzeroD : (compressWords (derivedProg dd) wrapperAddr p').word 0 = [] := by
    change (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p')).word 0 = []
    rw [← word_eraseDecorated, word_compressDeco_zero dd p']
    rfl
  have hzerod : (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').word 0 =
      (compressWords drawingProg drawingAddr p').word 0 := by
    have hlt : 0 < (drawingProg p').length := by rw [length_drawingProg]; omega
    rw [compressWords_word _ _ p' startsd (lt_of_lt_of_le hlt (length_extends ⟨xc, hxc⟩)),
      drawingProgCut_word (fun _ => cutsOf p') p' hlt, compressWords_word _ _ p' starts0 hlt]
  -- a letter piece of one letter
  have hone : ∀ (P : DecoProgram) (a k : ℕ) (W : Word), (eraseDecorated P).word a = (W.take (k + 1)).drop k →
      k < W.length → (P.word a).length = 1 := by
    intro P a k W hPa hlt
    have hl := congrArg List.length (word_eraseDecorated P a)
    rw [List.length_map] at hl
    rw [hl, hPa, List.length_drop, List.length_take]
    omega
  -- the expansion
  refine SameShape.expandVars _ ?_
  unfold compressReplayC
  refine sameShape_closeNodes_eliminate (good := fun e => e ∈ p'.1.ribbonNames) hw h0 _ p'.1 hports
    fun v hv => ?_
  obtain ⟨vk, row⟩ := v
  unfold nodeExprReadsC
  refine sameShape_withReads hw h0 (hports _ hv)
    (forall₂_startPieces p' startsD startsd fun st st' hst hst' h1 c1 c2 => ?_) ?_
  · -- the strand starts are read alike
    obtain ⟨s, t⟩ := st
    obtain ⟨s', t'⟩ := st'
    simp only at h1
    subst h1
    have hs : s ∈ labelStarts p' := (List.of_mem_zip hst).1
    obtain ⟨hsr, hsk⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
    have hAD : wrapperAddr p' s.1 < (derivedProg dd p' ++ [DecoNode.empty]).length := by
      have := startsD s hs
      simp only [List.length_append, List.length_singleton]
      omega
    have hAd : drawingAddr p' s.1 < (drawingProgCut (fun _ => cutsOf p') p' ++ [DecoNode.empty]).length := by
      have := startsd s hs
      simp only [List.length_append, List.length_singleton]
      omega
    obtain ⟨wD1, wD2, wD3⟩ := cutPieces_erase c1 ⟨[], (List.append_nil _).symm⟩
      (compressDeco_spec (derivedProg dd) wrapperAddr p' startsD).1 hAD
    obtain ⟨wd1, wd2, wd3⟩ := cutPieces_erase c2 ⟨[], (List.append_nil _).symm⟩
      (compressDeco_spec (drawingProgCut fun _ => cutsOf p') drawingAddr p' startsd).1 hAd
    have hW := hw s.1 hsr
    have hpre : (compressWords (derivedProg dd) wrapperAddr p').word t.1 =
        (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').word t'.1 :=
      wD1.trans ((congrArg (List.take s.2) hW).trans wd1.symm)
    have hmid : (compressWords (derivedProg dd) wrapperAddr p').word t.2.1 =
        (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').word t'.2.1 :=
      wD2.trans ((congrArg (fun W => (W.take (s.2 + 1)).drop s.2) hW).trans wd2.symm)
    have hsuf : (compressWords (derivedProg dd) wrapperAddr p').word t.2.2 =
        (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').word t'.2.2 :=
      wD3.trans ((congrArg (List.drop (s.2 + 1)) hW).trans wd3.symm)
    -- the ends
    have hkD : s.2 < ((compressWords (derivedProg dd) wrapperAddr p').word (wrapperAddr p' s.1)).length :=
      lt_of_lt_of_eq hsk (congrArg List.length (hribD s.1 hsr)).symm
    have hkd : s.2 < ((compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').word
        (drawingAddr p' s.1)).length :=
      lt_of_lt_of_eq hsk (congrArg List.length (hribd s.1)).symm
    obtain ⟨x, hx1, hx2⟩ := readEnd_startPieces (derivedProg dd) wrapperAddr p' startsD (s, t) hst
      (hone _ _ _ _ wD2 hkD)
    obtain ⟨y, hy1, hy2⟩ := readEnd_startPieces (drawingProgCut fun _ => cutsOf p') drawingAddr p' startsd (s, t')
      hst' (hone _ _ _ _ wd2 hkd)
    simp only at hx1 hx2 hy1 hy2
    have hoccD : (compressDeco (derivedProg dd) wrapperAddr p').occs (wrapperAddr p' s.1) =
        (ribbonProgram p').occs (wrapperAddr p' s.1) := by
      rw [hxD, hxR, List.append_assoc, List.append_assoc]
      exact DecoProgram.occs_append _ _ _ (wrapperAddr_lt p' s.1)
    have hoccd : (compressDeco (drawingProgCut fun _ => cutsOf p') drawingAddr p').occs (drawingAddr p' s.1) =
        (drawingProg p').occs (drawingAddr p' s.1) := by
      rw [hxd, hxc, List.append_assoc, List.append_assoc]
      exact DecoProgram.occs_append _ _ _ (starts0 s hs)
    have he := hends s hs
    rw [← hoccD, ← hoccd, hx1, hy1] at he
    simp only [Option.map_some, Option.some.injEq] at he
    have hend : readEnd (compressDeco (derivedProg dd) wrapperAddr p') t.2.1 =
        readEnd (compressDeco (drawingProgCut fun _ => cutsOf p') drawingAddr p') t'.2.1 :=
      hx2.trans (he.trans hy2.symm)
    refine ⟨rfl, hend, hpre, hmid, hsuf, ?_⟩
    show (routeCompileX X).letterOf ((portWordAt (compressWords (derivedProg dd) wrapperAddr p')
        (t.2.1, readEnd (compressDeco (derivedProg dd) wrapperAddr p') t.2.1)).headD (0, false)) =
      (routeCompileX X).letterOf ((portWordAt (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p')
        (t'.2.1, readEnd (compressDeco (drawingProgCut fun _ => cutsOf p') drawingAddr p') t'.2.1)).headD (0, false))
    rw [hend, portWordAt_eq_of_word hmid]
  · -- the expression of the node
    refine sameShape_nodeExprC (routeTableSide X).NT (routeTable X (routeTyping X)) p'.1.1 (vk, row) ?_
      (fun l hl => ⟨routeDeco_coupon X hT _ hv l hl, fun ho => ?_⟩) (hcopy _ hv) (fun r hr w hwc => ?_)
    · unfold rowWord
      exact List.flatMap_congr fun q hq => portWordAt_portAt_eq hw (hports _ hv q hq)
    · -- the empty word at the address 0
      rw [hzeroD, hzerod]
      simp only at hl
      subst hl
      have hrow0 : rowWord (compressWords drawingProg drawingAddr p') (drawingAddr p') row =
          rowWord (compressWords (derivedProg dd) wrapperAddr p') (wrapperAddr p') row := by
        unfold rowWord
        refine List.flatMap_congr fun q hq => ?_
        unfold portWordAt portAt
        rw [hribd0, hribD _ (hports _ hv q hq)]
      have h := routeTableSide_reps_respell X hT hprobes typed _ hv
      have hL := routeDeco_coupon X hT _ hv _ rfl
      simp only at ho
      rw [← hrow0] at ho
      simp only [nodeExpr, hL, Bool.false_eq_true, ↓reduceIte, ← hp', ho] at h
      exact word_zero_of_nodeRep h
    · -- the compiled caps
      obtain ⟨hc, -, -⟩ := hcopy _ hv r hr w (Expr.capAddrs_sub r w hwc)
      have hA : (compressWords (derivedProg dd) wrapperAddr p').word (derivedRa dd p' w) =
          (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').word (drawingRa p' w) := hc.word.symm
      show SameShape (compressWords (derivedProg dd) wrapperAddr p')
        (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p')
        (cutCap (readLetterAt (routeTableSide X).NT (compressWords (derivedProg dd) wrapperAddr p'))
          (derivedRa dd p' w) ((derivedCutsAt dd p' w).map Prod.snd))
        (cutCap (fun q => (routeCompileX X).letterOf
            ((portWordAt (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p') q).headD (0, false)))
          (drawingRa p' w) (capPiecesAt (fun _ => cutsOf p') p' w))
      refine sameShape_cutCap hA ?_
      rw [map_snd_derivedCutsAt]
      refine forall₂_filterMap_key (fun c : ℕ × ℕ => c.1 = w)
        ((forall₂_zip_zip' hcuts'.symm (derivedProg_spec dd p').2
          (drawingProgCut_spec (fun _ => cutsOf p') p').2).imp fun x y hxy => ⟨hxy.1, fun hxw => ?_⟩)
      obtain ⟨hxy1, cD, cd⟩ := hxy
      obtain ⟨wD1, wD2, wD3⟩ := cutPieces_erase cD eD (derivedProg_spec dd p').1
        ((chainsInv_derived p' (dd p')).lt x.1.1)
      obtain ⟨wd1, wd2, wd3⟩ := cutPieces_erase cd ed (drawingProgCut_spec (fun _ => cutsOf p') p').1
        (drawingRa_lt p' y.1.1)
      rw [← hxy1, hxw] at wd1 wd2 wd3
      rw [hxw] at wD1 wD2 wD3
      have hmid : (compressWords (derivedProg dd) wrapperAddr p').word x.2.2.1 =
          (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p').word y.2.2.1 :=
        wD2.trans ((congrArg (fun W => (W.take (x.1.2 + 1)).drop x.1.2) hA).trans wd2.symm)
      refine ⟨wD1.trans ((congrArg (List.take x.1.2) hA).trans wd1.symm), hmid,
        wD3.trans ((congrArg (List.drop (x.1.2 + 1)) hA).trans wd3.symm), ?_⟩
      show (routeTableSide X).NT.readLetter
          ((portWordAt (compressWords (derivedProg dd) wrapperAddr p') (x.2.2.1, false)).headD (0, false)) =
        (routeCompileX X).letterOf
          ((portWordAt (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p') (y.2.2.1, false)).headD
            (0, false))
      rw [routeTableSide_readLetter, portWordAt_eq_of_word hmid]

end Route

end SymPlGH.Record.Direct
