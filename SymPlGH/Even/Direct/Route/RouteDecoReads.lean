module

public import SymPlGH.Even.Direct.Route.RouteStartsRead
public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.RecipeAnchorsShape
public import SymPlGH.Even.Direct.CompletedOwnerSegs
public import SymPlGH.Even.Direct.TerminalCutFresh
public import SymPlGH.Even.Direct.Route.RouteCutRailCongr
public import SymPlGH.Even.Direct.RecipeRunFlow

/-!
# The readers of the owners at the decorated replay of the route

For Lemma 14.34 (a start reader is applied after the stored state, directly on the indicated letter) and Lemma 14.37
(the rails are summed, never selected).

The summed letters of the route are its rail letters (`RouteCoupons.routeSm`), so a letter of an old name is not summed
(`routeSm_of_readL`). The recipe words of the decorated replay of the route are copies of the words of the state, node
for node (`copyRel_derivedRa`), so a coupon of an owner is read there as at the state: a table reads a fresh output and
an input only at the transport, whose new and old currents are bank letters, and an occurrence reads the words of its
type, an old type or the word `Z` of a decoder before the strand of its leg (`routeCoupons_readsInCopy`); a decoder
reading a target with a leg finds its leg in the program of the state (`routeDecoderLeg_state`), so in every copy. A
compiled cap reads the letter pieces of its cuts, whose words are the cut letters, off the rails
(`routeDecoCap_readsIn`). So every reader of the expression of an owner of the respelled terminal state reads a letter
that is not summed (`routeDecoRecipe_readsIn`, the readers and selections of `CExpr.ReadsUnsummed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle

/-- **Readers of letters with a property read letters with every weaker property.** -/
theorem CReadsIn.mono {n : ℕ} {S : CouponSignature n} {good good' : Fin n → Prop} (h : ∀ a, good a → good' a) :
    ∀ {c : CExpr S}, CReadsIn good c → CReadsIn good' c
  | .read a, hc => h a hc
  | .select _, hc => fun a ha => h a (hc a ha)
  | .comp _ _, hc => ⟨CReadsIn.mono h hc.1, CReadsIn.mono h hc.2⟩
  | .tensor _ _, hc => ⟨CReadsIn.mono h hc.1, CReadsIn.mono h hc.2⟩
  | .occ _, _ => trivial
  | .identity _, _ => trivial
  | .table _ _ _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A letter of an old name is not summed** (Lemma 14.37): the summed letters are the rail letters, and an old
name lies below the two strands. -/
theorem routeSm_of_readL {a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)} (h : RouteReadL X a) :
    RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false := by
  unfold RouteCoupons.routeSm
  refine decide_eq_false fun hm => ?_
  have hm' := (mem_routeRailLetters X (routeTyping X)).mp hm
  have hlt : (untypedLetter a).1 < (routeLetters X).letterCount := List.mem_range.mp h
  rw [routeStrandL_eq X (routeTyping X), routeStrandR_eq X (routeTyping X)] at hm'
  change (untypedLetter a).1 = _ ∨ (untypedLetter a).1 = _ at hm'
  omega

/-- **A coupon of an owner is read at letters of old names in every copy of the words of the state**
(Lemmas 14.24, 14.34 and 14.37): a table reads a fresh output and an input only at the transport,
whose new and old currents are
bank letters; an occurrence reads the words of its type, an old type or the word `Z` of a decoder before the strand of
its leg. -/
theorem routeCoupons_readsInCopy {p : MacroState} (terminal : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) {ws : WordProgram} {ra : ℕ → ℕ}
    (hcopy : ∀ w ∈ r.addresses, CopyRel p.1.1 ws w (ra w)) (hlen : ∀ w ∈ r.addresses, ra w < ws.length)
    (hleg : ∀ c ∈ recipeTriples r, ∀ s, c.1 ∈ (routeTable X (routeTyping X)).decoders s → ∀ k,
      (routeTableSide X).NT.occOf c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some k →
        decoderLeg (routeTableSide X).NT ws c.1 (ra c.2.2) k ≠ none) :
    ∀ c ∈ recipeTriples r, CReadsIn (RouteReadL X) (couponExpr (routeTableSide X).NT ws c.1 (ra c.2.1) (ra c.2.2)) := by
  intro c hc
  have hlt : ∀ a ∈ r.addresses, a < p.1.1.length := addresses_lt _ r (terminal.wellFormed.recipes v hv r hr)
  obtain ⟨hcs, hct⟩ := recipeTriples_addresses r c hc
  have hws : ∀ w ∈ r.addresses, ws.word (ra w) = p.1.1.word w := fun w hw => (hcopy w hw).word
  have hold_lo : ∀ y : Letter, y.1 ∈ (routeTable X (routeTyping X)).oldLetters →
      RouteReadL X ((routeDatumAt X (routeTyping X)).lo y) := fun y hy => routeReadL_lo X hy
  refine creadsIn_couponExpr _ _ _ _ _ (fun hl q hq hq1 => ?_) (fun hl q hq hq1 => ?_) (fun hl k hk => ?_)
    (fun hl k hk hd => ?_)
  · -- the fresh readers: the transport, at the first piece of its target
    obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem hq
    rw [List.getElem_zip] at hqi
    subst hqi
    have hi' : i < (pieceFlags (routeTableSide X).NT ws c.1 (ra c.2.1) (ra c.2.2)).length :=
      lt_of_lt_of_le hi (by rw [List.length_zip]; exact min_le_left _ _)
    have hflag : (pieceFlags (routeTableSide X).NT ws c.1 (ra c.2.1) (ra c.2.2)).getD i false = true := by
      rw [List.getD_eq_getElem _ _ hi']
      exact hq1
    change (routeFreshFlags (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) c.1 _ _).getD i false = true at hflag
    rw [getD_routeFreshFlags] at hflag
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hflag
    obtain ⟨⟨rfl, -⟩, hf⟩ := hflag
    obtain ⟨htr, -, -, -, hhead, nochart, -⟩ := typed.2.2.2 v hv r hr c hc
    have htl : c.1 = (routeTable X (routeTyping X)).transportLabel := by
      rcases eq_or_chart_of_headFresh hf with e | e
      · exact e
      · simp only [routeChartL, decide_eq_true_eq] at e
        rcases e with e | e
        · exact absurd e (nochart false)
        · exact absurd e (nochart true)
    obtain ⟨Y, M, -, hM, -, htgt⟩ := htr htl
    obtain ⟨c', rest, hsp, hc'⟩ := (hhead htl).1
    have hF := spinePieces_copyRel (hcopy c.2.2 hct) (hlt _ hct) (hlen c.2.2 hct)
    rw [hsp] at hF
    obtain ⟨d', rest', hd', -, hpieces⟩ := List.forall₂_cons_left_iff.mp hF
    simp only [hpieces, List.getElem_cons_zero]
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hc'
    have hflat := flatMap_spinePieces p.1.1 c.2.2
    rw [hsp, List.flatMap_cons, hz, htgt, List.singleton_append, List.cons.injEq] at hflat
    rw [hd'.word, hz]
    change RouteReadL X ((routeDatumAt X (routeTyping X)).lo z)
    rw [hflat.1]
    apply hold_lo
    have hbank := TransportLabel.trW_mem (routeLetters X).letterTr {N | N ∈ (routeLetters X).bankLetterList}
      (fun y N hN => (routeLetters X).letterTr_mem_bankLetterList y hN) Y M hM
    obtain ⟨s', A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hbank
    change trW (routeLetters X).letterTr Y M ∈ (routeLetters X).oldLetters
    rw [← hA]
    exact (routeLetters X).bankKey_mem s' A
  · -- the read inputs: the old current of the transport, the last piece of its source
    obtain ⟨i, _, hqi⟩ := List.getElem_of_mem hq
    rw [List.getElem_zip] at hqi
    subst hqi
    have hflag : ((routeTableSide X).NT.inFlags c.1 (spinePieces ws (ra c.2.1)).length
        (spinePieces ws (ra c.2.2)).length).getD i false = true := by
      simpa only [pieceInFlags, List.getElem_map, List.getElem_range] using hq1
    change (routeInFlags (routeTable X (routeTyping X)).transportLabel c.1 _ (spinePieces ws (ra c.2.2)).length).getD i
      false = true at hflag
    obtain ⟨htl, hil⟩ := routeInFlags_spec hflag
    obtain ⟨htr, -, -, -, hends, -, -⟩ := typed.2.2.2 v hv r hr c hc
    obtain ⟨_, M, -, hM, hsrc, -⟩ := htr htl
    obtain ⟨init, c₀, hsp0, hc₀⟩ := (hends htl).2
    have hF := spinePieces_copyRel (hcopy c.2.1 hcs) (hlt _ hcs) (hlen c.2.1 hcs)
    rw [hsp0] at hF
    have hlF := hF.length_eq
    rw [List.length_append, List.length_singleton] at hlF
    obtain rfl : i = init.length := by omega
    have hR := (List.forall₂_iff_get.mp hF).2 init.length (by simp) (by omega)
    simp only [List.get_eq_getElem, List.getElem_concat_length] at hR
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hc₀
    have hflat := flatMap_spinePieces p.1.1 c.2.1
    rw [hsp0, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hz, hsrc] at hflat
    have hzM : z = (M, false) := by
      have e := (List.append_inj' hflat rfl).2
      simpa using e
    rw [hR.word, hz]
    change RouteReadL X ((routeDatumAt X (routeTyping X)).lo z)
    rw [hzM]
    apply hold_lo
    have hMb : M ∈ (routeLetters X).bankLetterList := hM
    obtain ⟨s', A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hMb
    change M ∈ (routeLetters X).oldLetters
    rw [← hA]
    exact (routeLetters X).bankKey_mem s' A
  · -- an occurrence read as a decoder or with all its letters
    rw [hws _ hcs, hws _ hct] at hk
    obtain ⟨hin, hout, hlab, hty⟩ := routeNT_occOf X hk
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have ha' : a ∈ ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature.input k := ha
      rw [hin] at ha'
      have hu : p.1.1.word c.2.1 = [] := by
        rcases hlab with hold | hext
        · exact (routeOldType X hold hty).1
        · obtain ⟨s', hd⟩ := routeExtra_decoder X hext hl
          exact (routeDecoderType X hd hty).1
      rw [hu] at ha'
      exact absurd ha' List.not_mem_nil
    · have ha' : a ∈ (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature.output k).dropLast := ha
      rw [hout] at ha'
      have ha'' : a ∈ (List.map (routeDatumAt X (routeTyping X)).lo (p.1.1.word c.2.2)).dropLast := ha'
      rw [← List.map_dropLast] at ha''
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha''
      rcases hlab with hold | hext
      · exact hold_lo y ((routeOldType X hold hty).2 y (List.dropLast_subset _ hy))
      · obtain ⟨s', hd⟩ := routeExtra_decoder X hext hl
        exact hold_lo y ((routeDecoderType X hd hty).2 y hy)
  · -- an occurrence without a leg is no decoder, so of an old type
    rw [hws _ hcs, hws _ hct] at hk
    obtain ⟨-, hout, hlab, hty⟩ := routeNT_occOf X hk
    intro a ha
    have ha' : a ∈ ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature.output k := ha
    rw [hout] at ha'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha'
    rcases hlab with hold | hext
    · exact hold_lo y ((routeOldType X hold hty).2 y hy)
    · obtain ⟨s', hdec⟩ := routeExtra_decoder X hext hl
      exact absurd hd (hleg c hc s' hdec k hk)

/-- **A decoder of the route reading a target with a leg finds its leg in the program of the state** (Lemma 14.37):
the node of its target is the concatenation of a word with a word of one letter, and the last output letter of its
occurrence is the datum letter of that letter. -/
theorem routeDecoderLeg_state {p : MacroState} (h : DecoderLegTargets (routeTableSide X).NT.decoder p)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) {s : Bool} (hs : c.1 ∈ (routeTable X (routeTyping X)).decoders s) {k}
    (hk : (routeTableSide X).NT.occOf c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some k) :
    decoderLeg (routeTableSide X).NT p.1.1 c.1 c.2.2 k ≠ none := by
  have hd : (routeTableSide X).NT.decoder c.1 = true := by
    show decide (c.1 ∈ (routeTable X (routeTyping X)).decoders false ++
      (routeTable X (routeTyping X)).decoders true) = true
    cases s
    · exact decide_eq_true (List.mem_append_left _ hs)
    · exact decide_eq_true (List.mem_append_right _ hs)
  obtain ⟨a, b, y, hn, ha, hb, hy⟩ := h v hv r hr c hc hd
  have hw : p.1.1.word c.2.2 = p.1.1.word a ++ [y] := by
    rw [word_eq_read_getD p.1.1 c.2.2, hn]
    simp only [WordNode.read, ite_eq_left ha, ite_eq_left hb, hy]
  have hout := (routeNT_occOf X hk).2.1
  have hlast : (((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature.output k).getLast? =
        some ((routeDatumAt X (routeTyping X)).lo y) := by
    rw [hout, hw, List.map_append, List.map_singleton]
    exact List.getLast?_concat
  rw [decoderLeg_of_cat hd hn ha hb (by rw [hy]; rfl) hlast]
  exact Option.some_ne_none b

/-- The addresses of the recipe words of the decorated replay of the route lie in its word program. -/
theorem raOf_lt_routeDeco (p P : MacroState) (w : ℕ) :
    (routeDeco X p).raOf P w < ((routeDeco X p).words P).length := by
  obtain ⟨extra, he⟩ := compressDeco_derived_ext (fun _ => routeRecipeDatum X p) P
  have hw : ((routeDeco X p).words P).length =
      (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr P).length := by
    simp [ReplayDeco.words, routeDeco, derivedDeco, compressWords, eraseDecorated]
  have hlt := derivedRa_lt_derivedProg (fun _ => routeRecipeDatum X p) P w
  rw [hw, he]
  simp only [List.length_append, List.length_singleton]
  show derivedRa (fun _ => routeRecipeDatum X p) P w < _
  omega

/-- **A compiled cap of the decorated replay of the route reads letters that are not summed** (Lemmas 14.34 and 14.37):
the letter piece of each of its cuts holds the cut letter, a read cap letter off the rails. -/
theorem routeDecoCap_readsIn (p : MacroState) (w : ℕ) :
    CReadsIn (fun a => RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false)
      (cutCap (S := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signature)
        (readLetterAt (routeTableSide X).NT ((routeDeco X p).words (respellState p)))
        ((routeDeco X p).raOf (respellState p) w) (((routeDeco X p).cutsAt (respellState p) w).map Prod.snd)) := by
  set dd : MacroState → RecipeDatum := fun _ => routeRecipeDatum X p with hdd
  set P := respellState p with hP
  refine creadsIn_cutCap _ _ _ fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
  have hcut : (w, c.1) ∈ circleCuts (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) P := derivedCuts_of_mem_cutsAt (dd := dd) hc
  have hrail := rail_eq_false_of_mem_circleCuts _ _ hcut
  have hlt := lt_of_mem_circleCuts _ _ _ hcut
  obtain ⟨v', hv', hx⟩ := List.mem_flatMap.mp hcut
  obtain ⟨r', hr', hwr⟩ := address_of_mem_nodeCircleCuts _ _ _ hx
  have hwa : w ∈ recipeAddrs P := recipeAddrs_of_owner hv' hr' hwr
  change c ∈ derivedCutsAt dd P w at hc
  unfold derivedCutsAt at hc
  obtain ⟨c', hc', he⟩ := List.mem_filterMap.mp hc
  split_ifs at he with hw'
  obtain rfl := Option.some.inj he
  obtain ⟨-, l2, -, -, w2, -⟩ := forall₂_zip_mem (derivedProg_spec dd P).2 c' hc'
  have hinv := chainsInv_derived P (dd P)
  have hl : derivedRa dd P w < (derivedChains P (dd P)).1.length := hinv.lt w
  have base : (DecoProgram.word (derivedChains P (dd P)).1 (derivedRa dd P w)).map Prod.fst = P.1.1.word w := by
    rw [← word_derivedProg dd P hl, ← word_compressDeco_derived dd P (derivedRa_lt_derivedProg dd P w),
      word_eraseDecorated]
    exact words_derivedRa dd P hwa
  have hxw : ((routeDeco X p).words P).word c'.2.2.1 = [(P.1.1.word w)[c'.1.2]'hlt] := by
    change (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr P)).word c'.2.2.1 = _
    rw [← word_eraseDecorated, word_compressDeco_derived dd P l2, w2, List.map_drop, List.map_take, hw', base,
      drop_take_succ]
  change RouteCoupons.routeSm (routeKeyData X (routeTyping X)) ((routeDatumAt X (routeTyping X)).lo
    ((portWordAt ((routeDeco X p).words P) (c'.2.2.1, false)).headD (0, false))) = false
  unfold portWordAt
  simp only [Bool.false_eq_true, ↓reduceIte, hxw, List.headD_cons]
  refine routeSm_lo_of_rail X (routeTyping X) _ ?_
  have e : Expr.letterOf P.1.1 (w, c'.1.2) = (P.1.1.word w)[c'.1.2]'hlt := by
    unfold Expr.letterOf
    exact List.getD_eq_getElem _ _ _
  rw [← e]
  exact hrail

/-- **Every reader of the expression of an owner of the respelled terminal state of the route, in its decorated
replay, reads a letter that is not summed** (Lemmas 14.34 and 14.37): the readers of its coupons read
letters of old names and the readers of its caps read the cut letters, off the rails. These are the readers and the
selections of `CExpr.ReadsUnsummed`. -/
theorem routeDecoRecipe_readsIn {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (legs : DecoderLegTargets (routeTableSide X).NT.decoder p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      CReadsIn (fun a => RouteCoupons.routeSm (routeKeyData X (routeTyping X)) a = false)
        (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
          ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r) := by
  intro v hv r hr
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have legs' := legs.respell hT.wellFormed.recipes
  refine creadsIn_translateRecipeCut _ _ _ r (fun c hc => ?_) fun w _ => routeDecoCap_readsIn X p w
  refine CReadsIn.mono (fun a ha => routeSm_of_readL X ha) ?_
  refine routeCoupons_readsInCopy X hT' typed' hv hr
    (fun w hw => copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) (recipeAddrs_of_owner hv hr hw))
    (fun w _ => raOf_lt_routeDeco X p (respellState p) w) (fun c' hc' s hs k hk hnone => ?_) c hc
  have hct := (recipeTriples_addresses r c' hc').2
  have hrel := decoderLeg_copyRel (routeTableSide X).NT
    (copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) (recipeAddrs_of_owner hv hr hct)) c'.1 k
  have hnone' : decoderLeg (routeTableSide X).NT
      (compressWords (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)) c'.1
      (derivedRa (fun _ => routeRecipeDatum X p) (respellState p) c'.2.2) k = none := hnone
  refine routeDecoderLeg_state X legs' hv hr hc' hs hk ?_
  cases hl : decoderLeg (routeTableSide X).NT (respellState p).1.1 c'.1 c'.2.2 k with
  | none => rfl
  | some b =>
      rw [hl, hnone'] at hrel
      cases hrel

end Route

end SymPlGH.Record.Direct
