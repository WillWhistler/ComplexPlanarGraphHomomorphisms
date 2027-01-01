module

public import SymPlGH.Even.Direct.Route.RouteNodesLive
public import SymPlGH.Even.Direct.RecipeLettersCut
public import SymPlGH.Even.Direct.Route.RouteOwnerTables
public import SymPlGH.Even.Direct.RecipeAnchorsShape
public import SymPlGH.Even.Direct.Route.RouteCutRailCongr
public import SymPlGH.Even.Direct.CircleCutsComp

/-!
# The owners of the route have the facts of their liveness

Lemmas 14.34, 14.36 and 14.37.

At the route every owner of the respelled terminal state has the facts its liveness uses (`OwnerLiveFacts`) in the
decorated replay of the route (`ownerLiveFacts_route`): its words, segments and labelling are those of the terminal
datum (`segsAt_terminal`, `ownerLab_spec`, `ownerLab_outStarts`), its tables have the shapes of the route
(`routeOwnerTables_shape`), its inputs are anchored (`RouteOwnerShapes.inputsAnchored_respell`), and its cuts are the
cuts of its circles (`circleCut_of_cutsAt`), off the rails (`rail_eq_false_of_mem_circleCuts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Generic facts -/

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ra : ℕ → ℕ)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))

/-- **Every recipe carries the decorations at tables of no condition.** -/
theorem tablesDeco_true : ∀ r : Recipe, TablesDeco NT ra segs mem tabV (fun _ _ _ _ _ _ => True) r
  | .coupon _ _ _ => fun _ _ _ => trivial
  | .identity _ => trivial
  | .cup _ => trivial
  | .cap _ => trivial
  | .comp f g => ⟨tablesDeco_true f, tablesDeco_true g⟩
  | .tensor f g => ⟨tablesDeco_true f, tablesDeco_true g⟩

variable (ws : WordProgram) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) (rail : Letter → Bool)

/-- **A recipe reading its caps reads every cap of it off the rail words.** -/
theorem recipeCapsRead_cap : ∀ r : Recipe, RecipeCapsRead ws ra rail X letterCup r → ∀ w ∈ Expr.capAddrs r,
    nTurns X ws letterCup (.cap (ra w, false)) =
      if railWord rail (portWordAt ws (ra w, false)) then 0
      else (portWordAt ws (ra w, false)).length + (portWordAt ws (ra w, false)).length
  | .coupon _ _ _, _, _, hw => by simp [Expr.capAddrs] at hw
  | .identity _, _, _, hw => by simp [Expr.capAddrs] at hw
  | .cup _, _, _, hw => by simp [Expr.capAddrs] at hw
  | .cap _, h, w, hw => by
      rw [List.mem_singleton.mp hw]
      exact h
  | .comp f g, h, w, hw => (List.mem_append.mp hw).elim (recipeCapsRead_cap f h.1 w) (recipeCapsRead_cap g h.2 w)
  | .tensor f g, h, w, hw =>
      (List.mem_append.mp hw).elim (recipeCapsRead_cap f h.1 w) (recipeCapsRead_cap g h.2 w)

/-- **A word with a letter off the rails is no rail word.** -/
theorem railWord_eq_false_of_mem {w : Word} {a : Letter} (ha : a ∈ w) (hr : rail a = false) :
    railWord rail w = false := by
  unfold railWord
  cases hw : w.isEmpty
  · simp only [Bool.not_false, Bool.true_and, List.all_eq_false]
    exact ⟨a, ha, by simp [hr]⟩
  · simp

/-- **The decorated letters of segments of one letter each** are the letters of their segments, in order. -/
theorem segDecoWord_getElem?_single (P : DecoProgram) : ∀ (l : List (ℕ × Bool × Bool × ℕ)), (∀ s ∈ l, P.len s.1 = 1) →
    ∀ i (hi : i < l.length), (segDecoWord P l)[i]? = (decoWordAt P l[i].1 l[i].2.1).head?
  | [], _, i, hi => absurd hi (by simp)
  | s :: l, h, 0, _ => by
      have h1 : (decoWordAt P s.1 s.2.1).length = 1 := by simpa using h s List.mem_cons_self
      obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp h1
      simp [segDecoWord, ht]
  | s :: l, h, i + 1, hi => by
      have h1 : (decoWordAt P s.1 s.2.1).length = 1 := by simpa using h s List.mem_cons_self
      have ih := segDecoWord_getElem?_single P l (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) i
        (by simpa using hi)
      simp only [segDecoWord, List.map_cons, List.flatten_cons] at ih ⊢
      rw [List.getElem?_append_right (by omega), h1, Nat.add_sub_cancel]
      exact ih

/-- The second components of the pairs with a given first component, read through a list beside them. -/
theorem map_fst_filterMap_zip_sublist {β : Type} (w : ℕ) : ∀ (L : List (ℕ × ℕ)) (Z : List β),
    (((L.zip Z).filterMap fun c => if c.1.1 = w then some (c.1.2, c.2) else none).map Prod.fst).Sublist
      ((L.filter fun c => c.1 = w).map Prod.snd)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: L, z :: Z => by
      have ih := map_fst_filterMap_zip_sublist w L Z
      by_cases h : c.1 = w
      · simp only [List.zip_cons_cons, List.filterMap_cons, h, ↓reduceIte, List.map_cons, List.filter_cons,
          decide_true]
        exact ih.cons_cons _
      · simp only [List.zip_cons_cons, List.filterMap_cons, h, ↓reduceIte, List.filter_cons, decide_false,
          Bool.false_eq_true]
        exact ih

/-- **Distinct pairs with one first component have distinct second components.** -/
theorem nodup_map_snd_filter {w : ℕ} {L : List (ℕ × ℕ)} (hL : L.Nodup) :
    ((L.filter fun c => c.1 = w).map Prod.snd).Nodup :=
  (hL.filter _).map_on fun a ha b hb hab => by
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp hb).2
    simp only [decide_eq_true_eq] at h1 h2
    exact Prod.ext (h1.trans h2.symm) hab

/-- **The cuts of the circles of a state are distinct** when its owners read distinct addresses. -/
theorem circleCuts_nodup (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
    {p : MacroState} (hnd : (ownerAddresses p.1.2.2).Nodup) : (circleCuts listOne tsrc rail p).Nodup := by
  unfold circleCuts
  unfold ownerAddresses at hnd
  rw [List.nodup_flatMap] at hnd ⊢
  refine ⟨fun v hv => ?_, hnd.2.imp_of_mem fun {a b} _ _ hab => ?_⟩
  · unfold nodeCircleCuts
    split
    · exact List.nodup_nil
    · rename_i r hr
      have h := hnd.1 v hv
      rw [hr] at h
      exact Expr.nodup_circleCutsOf _ _ _ _ h
  · intro x hxa hxb
    obtain ⟨ra', hra, hxa'⟩ := address_of_mem_nodeCircleCuts listOne tsrc rail hxa
    obtain ⟨rb, hrb, hxb'⟩ := address_of_mem_nodeCircleCuts listOne tsrc rail hxb
    refine hab (a := x.1) ?_ ?_
    · simpa [hra] using hxa'
    · simpa [hrb] using hxb'

end Generic

/-! ## The owners of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A recipe word of an owner of the respelled terminal state is its word in the decorated replay of the route.** -/
theorem routeDeco_word {p : MacroState} {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) :
    ((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) w) =
      (respellState p).1.1.word w :=
  (copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) (recipeAddrs_of_owner hv hr hw)).word

/-- **The type of a decoder ends with the letter of its strand, a rail** (Lemmas 14.11, 14.13 and 14.20): the field word
of a state, the dual letter of a current or nothing, followed by the strand. -/
theorem routeDecoderType_rail {s : Bool} {l : ℕ} (hl : l ∈ (routeTable X (routeTyping X)).decoders s) {u v : Word}
    (ht : (u, v) ∈ (routeTyping X).types l) : ∃ y, v.getLast? = some y ∧ routeRail X y = true := by
  have hold : l ∉ (routeTable X (routeTyping X)).oldLabels :=
    ((routeTable X (routeTyping X)).decodersApart s l hl).1
  have ht' : (u, v) ∈ routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes l := ht
  unfold routeTypes at ht'
  rw [ite_eq_right hold] at ht'
  change (u, v) ∈ ([] ++ decoderTypesAt (routeTable X (routeTyping₀ X)) (routeTableInputs X).decoderTypes l) ++
    closureTypes (routeTable X (routeTyping₀ X)) (routeTable X (routeTyping₀ X)).islandLabel
      (routeChartTypes X (routeTyping₀ X)) l at ht'
  rcases List.mem_append.mp ht' with ht' | ht'
  · rw [List.nil_append, decoderTypesAt_of_mem (T := routeTable X (routeTyping₀ X)) hl] at ht'
    unfold EvenTableInputs.decoderTypes at ht'
    split at ht'
    · rename_i s' m _
      rw [List.mem_singleton, Prod.mk.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      refine ⟨_, List.getLast?_concat, ?_⟩
      cases s' <;> simp [routeRail, EvenTableLetters.strandLetter]
    · rename_i s' M _
      rw [List.mem_singleton, Prod.mk.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      refine ⟨_, rfl, ?_⟩
      cases s' <;> simp [routeRail, EvenTableLetters.strandLetter]
    · rename_i s' _
      rw [List.mem_singleton, Prod.mk.injEq] at ht'
      obtain ⟨rfl, rfl⟩ := ht'
      refine ⟨_, rfl, ?_⟩
      cases s' <;> simp [routeRail, EvenTableLetters.strandLetter]
    · exact absurd ht' List.not_mem_nil
  · exfalso
    unfold closureTypes at ht'
    obtain ⟨s', -, ht'⟩ := List.mem_flatMap.mp ht'
    obtain ⟨ch, -, ht'⟩ := List.mem_flatMap.mp ht'
    split_ifs at ht' with he
    · have hd : (routeTable X (routeTyping X)).islandLabel (.cl ((routeTable X (routeTyping X)).L.strand s') 0 ch) ∈
          (routeTable X (routeTyping X)).decoders s := he ▸ hl
      exact (((routeTable X (routeTyping X)).islandLabel_apart _).2.2.2.2.2.2 s).2.1 hd
    · exact List.not_mem_nil ht'

/-- **A decoder of an owner of a typed state ends its target with a rail** (Lemmas 14.13 and 14.37): a decoder label is
a further label of the route, so its occurrence sits at a type of the decoder, which ends with the strand. -/
theorem routeDecoder_lastRail {p : MacroState}
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, (routeTableSide X).NT.decoder c.1 = true →
      routeRail X (Expr.letterOf p.1.1 (c.2.2, (p.1.1.word c.2.2).length - 1)) = true := by
  intro v hv r hr c hc hdc
  have hdc' : decide (c.1 ∈ (routeTable X (routeTyping X)).decoders false ++
      (routeTable X (routeTyping X)).decoders true) = true :=
    ((routeCouponsAt X (routeTyping X)).routeCoreNodeTables_decoder (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)).transportLabel
      (routeTable X (routeTyping X)).islandLabel c.1).symm.trans hdc
  obtain ⟨s, hs⟩ : ∃ s, c.1 ∈ (routeTable X (routeTyping X)).decoders s := by
    rcases List.mem_append.mp (of_decide_eq_true hdc') with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hl1 : (routeTyping X).listOne c.1 = false := routeTyping_listOne X (Or.inr (routeKeyData_decoders X s c.1 hs))
  obtain ⟨y, hy, hry⟩ := routeDecoderType_rail X hs (typed.1 _ (mem_macroTypedCoupons_recipe hv hr hc) hl1)
  have hy' : (p.1.1.word c.2.2)[(p.1.1.word c.2.2).length - 1]? = some y := by
    rw [← List.getLast?_eq_getElem?]
    exact hy
  show routeRail X ((p.1.1.word c.2.2).getD ((p.1.1.word c.2.2).length - 1) (0, false)) = true
  rw [List.getD_eq_getElem?_getD, hy']
  exact hry

/-- **The segments of the letters of an owner at the respelled terminal state**: their keys, at the ranks of the
terminal datum. -/
def ownerSegOf (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) (v : MacroVertex) :
    ℕ × ℕ → ℕ × Bool × Bool × ℕ :=
  match v.1 with
  | .inl _ => fun _ => (0, false, false, 0)
  | .inr r => fun x => ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
      (letterKey listOne tsrc p v r x).2.2, rkTerminal listOne tsrc p x.1 x.2)

/-- The segments of the letters of an owner, unfolded at its recipe. -/
theorem ownerSegOf_owner (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) {v : MacroVertex}
    {r : Recipe} (hr : v.1 = .inr r) :
    ownerSegOf listOne tsrc p v = fun x => ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
      (letterKey listOne tsrc p v r x).2.2, rkTerminal listOne tsrc p x.1 x.2) := by
  simp [ownerSegOf, hr]

/-- At a coupon node the segments of the letters are the default segment. -/
example (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) (l : ℕ) (row : List (ℕ × Bool))
    (x : ℕ × ℕ) : ownerSegOf listOne tsrc p (.inl l, row) x = (0, false, false, 0) := rfl

/-- **The places of the target of an owner of the respelled terminal state are off the rails**
(Theorem 14.1: the ribbons
carry old letters): the target of the recipe is the word of its ports. -/
theorem routeRail_tgt {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (htyped : (respellState p).1.OwnersTyped)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {k : ℕ} {x : ℕ × ℕ} {b : Bool} (hk : (Expr.tgtPos (respellState p).1.1 r)[k]? = some (x, b)) :
    routeRail X (Expr.letterOf (respellState p).1.1 x) = false := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hk' : (r.tgt (respellState p).1.1)[k]? = some (letterFlip b (Expr.letterOf (respellState p).1.1 x)) := by
    rw [Expr.tgt_eq, List.getElem?_map, hk]
    rfl
  rw [(htyped v hv r hr).2.2] at hk'
  obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hk')
  have hrib : q.1 ∈ (respellState p).1.ribbonNames := hT'.wellFormed.ports v hv q hq
  have hold : (letterFlip b (Expr.letterOf (respellState p).1.1 x)).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    unfold portWord at ha
    split_ifs at ha
    · simp only [WordNode.dualWord, List.mem_reverse, List.mem_map] at ha
      obtain ⟨a, ha', he⟩ := ha
      rw [← he]
      simpa [dualLetter] using hT'.oldLetters q.1 hrib a ha'
    · exact hT'.oldLetters q.1 hrib _ ha
  have h1 : (Expr.letterOf (respellState p).1.1 x).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
    cases b <;> simpa [letterFlip, dualLetter] using hold
  have hlt : (Expr.letterOf (respellState p).1.1 x).1 < (routeLetters X).letterCount := List.mem_range.mp h1
  rw [routeRail_eq X (routeTyping X), decide_eq_false_iff_not, routeStrandL_eq X (routeTyping X),
    routeStrandR_eq X (routeTyping X)]
  omega

/-- **No cut of the decorated replay of the route lies on a rail word** (Lemma 14.36): a cut is a read cap letter, off
the rails, of a word of an owner. -/
theorem routeDeco_cutRail (p : MacroState) (w : ℕ)
    (hne : (routeDeco X p).cutsAt (respellState p) w ≠ []) :
    railWord (routeRail X) (portWordAt ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p) w, false)) = false := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
  have hcut : (w, c.1) ∈ circleCuts (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (respellState p) := derivedCuts_of_mem_cutsAt (dd := fun _ => routeRecipeDatum X p) hc
  have hrl := rail_eq_false_of_mem_circleCuts _ _ hcut
  have hlt := lt_of_mem_circleCuts _ _ _ hcut
  obtain ⟨v', hv', hx⟩ := List.mem_flatMap.mp hcut
  obtain ⟨r', hr', hw⟩ := address_of_mem_nodeCircleCuts _ _ _ hx
  refine railWord_eq_false_of_mem (routeRail X) (a := Expr.letterOf (respellState p).1.1 (w, c.1)) ?_ hrl
  simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, routeDeco_word X hv' hr' hw, Expr.letterOf]
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

/-- **The cuts of a word of the decorated replay of the route are at distinct letters** (Lemma 14.36). -/
theorem routeDeco_cutsNodup {p : MacroState} (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length)
    (w : ℕ) : (((routeDeco X p).cutsAt (respellState p) w).map Prod.fst).Nodup := by
  have hcn : ((routeRecipeDatum X p).cuts).Nodup :=
    circleCuts_nodup _ _ _ (respellState_addresses_nodup p hwf)
  exact (map_fst_filterMap_zip_sublist w _ _).nodup (nodup_map_snd_filter hcn)

/-- **The segments, readers and atoms of the owners of the route** (Lemma 14.34): at the
respelled terminal state, in the decorated replay of the route, the recipe words of every owner carry the segments of
their letters (`ownerSegOf`), in the directions of the labelling of the owner (`ownerLab`); when its occurrences carry
letters off the rails, its readers have the facts of the route (`ReaderFacts`), and its atoms hold at tables of no
condition (`AtomsOK`). -/
theorem ownerSegsReaders_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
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
    (tabV : MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
      Option (DecoSel ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) AccTerm)) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      (∀ a ∈ r.addresses, (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a) =
        (Expr.posWord (respellState p).1.1 a).map (ownerSegOf (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)
          v)) ∧
      ReaderFacts (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).segsAt (respellState p)) (routeRail X) (respellState p).1.1
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeChartL (routeTable X (routeTyping X))) r ∧
      AtomsOK (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).cutsAt (respellState p)) ((routeDeco X p).segsAt (respellState p))
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
        (tabV v) (routeRail X) (fun _ _ _ _ _ _ => True) r 0 0 [] ∧
      ∀ a ∈ r.addresses, ∀ i < ((respellState p).1.1.word a).length,
        (((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).getD i
          (0, false, false, 0)).2.2.1 =
          (Expr.labOf (ownerLab (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
            (respellState p) v) (a, i)).2.2 := by
  intro v hv r hr
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hD := routeRecipeDatum_laws X hT hprobes typed hlabels hLC
  have hnd0 := routeCoreNodup X (routeTyping X)
  have hS := segFacts_respell _ _ (routeTable X (routeTyping X)) hT hprobes hlabels typed.2.2.1
    (tablesContinue_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2 hnd0)
  obtain ⟨hW, -, -⟩ := hL.owners v hv r hr
  have hseg : ∀ a ∈ r.addresses, (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a) =
      (Expr.posWord (respellState p).1.1 a).map (ownerSegOf (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)
        v) :=
    fun a ha => by
      rw [ownerSegOf_owner _ _ _ hr]
      exact segsAt_terminal (rail := routeRail X) (NT := (routeTableSide X).NT) hS hv hr ha
  have hlen : ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p)
      ((routeDeco X p).raOf (respellState p) a)).length = ((respellState p).1.1.word a).length := fun a ha => by
    rw [hseg a ha, List.length_map, Expr.length_posWord]
  have htl : (routeTableSide X).NT.listOne (routeTable X (routeTyping X)).transportLabel = true :=
    decide_eq_true (by simp [routeCoreListOne, routeListOne] :
      (routeTable X (routeTyping X)).transportLabel ∈ routeCoreListOne (routeTable X (routeTyping X))
        (routeTable X (routeTyping X)).transportLabel (routeTable X (routeTyping X)).islandLabel)
  have hone : ∀ a ∈ r.addresses, ∀ σ ∈ (routeDeco X p).segsAt (respellState p)
      ((routeDeco X p).raOf (respellState p) a), segWidth ((routeDeco X p).words (respellState p)) σ = 1 :=
    fun a ha σ hσ => by
      obtain ⟨t', ht'⟩ := hD.recipes.oneLetter v hv r hr a ha σ hσ
      exact segWidth_of_letter (routeDeco X p) (respellState p) ht'
  refine ⟨hseg, ⟨hone, hlen, ?_, routeOwnerTables_shape X hT hprobes typed hlabels hLC v hv r hr,
    fun c hc _ hd => routeDecoder_lastRail X typed' v hv r hr c hc hd, ?_, hoffOcc v hv r hr, ?_⟩, ?_, ?_⟩
  · -- the transports are of list `1`
    intro c _ h
    rw [h]
    exact htl
  · -- no owner holds a chart
    intro c hc _
    have hch := (typed'.2.2.2 v hv r hr c hc).2.2.2.2.2.1
    simp [routeChartL, hch false, hch true]
  · -- the currents of a transport are bank letters, off the rails
    intro c hc htr
    obtain ⟨Xw, M, -, hM, hs, ht⟩ := (typed'.2.2.2 v hv r hr c hc).1 htr
    have hcur : ∀ Y : Word, (routeTyping X).cur (trW (routeTyping X).tr Y M) := by
      intro Y
      induction Y with
      | nil => exact hM
      | cons x Y ih => exact (routeTyping X).cur_closed _ ih x
    have hrail : (routeTyping X).rail = routeRail X := rfl
    refine ⟨?_, ?_⟩
    · have h := (routeTyping X).cur_offRail _ (hcur Xw)
      rw [hrail] at h
      simpa [Expr.letterOf, ht] using h
    · have h := (routeTyping X).cur_offRail _ hM
      rw [hrail] at h
      simpa [Expr.letterOf, hs] using h
  · -- the atoms at tables of no condition
    exact atomsOK_deco (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
      ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).memOf (respellState p) v) _ _ (tabV v) _ (routeRail X)
      ((routeDeco X p).prog (respellState p)) _ _ r 0 0 [] hW
      (creatorsAt_decoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v r hr)
      (hL.threadIn v hv r hr) (tablesDeco_true _ _ _ _ _ r) (hL.dual v hv r hr)
  · -- the directions of the segments
    intro a ha i hi
    rw [hseg a ha, List.getD_eq_getElem _ _ (by simpa [Expr.length_posWord] using hi), List.getElem_map]
    simp only [Expr.posWord, List.getElem_map, List.getElem_range]
    rw [ownerSegOf_owner _ _ _ hr]
    exact letterKey_dir _ _ _ _

/-- **The owners of the route have the facts of their liveness** (Lemmas 14.34, 14.36 and 14.37): at the respelled
terminal state, in the decorated replay of the route, every owner with the shapes of the route has the facts of its
starts at its labelling (`ownerLab`), the segments of its letters (`ownerSegOf`), the units at its fresh and read
segments, its cuts off the rails and linked to their returns. -/
theorem ownerLiveFacts_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} {decoder : ℕ → Bool}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne decoder
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p)
    (letterCup : ∀ a : Letter, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature []
      [((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table).letterOf a,
        ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table).letterOf (dualLetter a)])
    (tabV : MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
      Option (DecoSel ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) AccTerm))
    (hrl : ∀ a, (routeTableSide X).NT.readLetter a = ((routeDatumAt X (routeTyping X)).routeExpansion
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X)
      (routeTableSide X).table).letterOf a)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) letterCup r)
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
      s.2.2.1 = false → ∀ leaf fr : ℕ → ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Perms,
        ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      OwnerLiveFacts ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeDeco X p) (routeRail X) letterCup
        ((routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K))
        (routeTabOrig (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((routeDeco X p).words (respellState p)))
        (routeTabSteps (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((routeDeco X p).words (respellState p)))
        (respellState p).1.1 (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeChartL (routeTable X (routeTyping X))) (tabV v)
        (ownerLab (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) v)
        (ownerSegOf (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) v)
        (respellState p) v r := by
  intro v hv r hr
  have hwf := hT.wellFormed.recipes
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have hdec : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = false → (routeTableSide X).NT.decoder c.1 = true →
      routeRail X (Expr.letterOf (respellState p).1.1 (c.2.2, ((respellState p).1.1.word c.2.2).length - 1)) = true :=
    fun v hv r hr c hc _ hd => routeDecoder_lastRail X typed' v hv r hr c hc hd
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hnd0 := routeCoreNodup X (routeTyping X)
  have hS := segFacts_respell _ _ (routeTable X (routeTyping X)) hT hprobes hlabels typed.2.2.1
    (tablesContinue_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2 hnd0)
  have hOnce := tablesOnce_of_shaped (routeTable X (routeTyping X))
    (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed'.2.2.2 hnd0
  have hnd : r.addresses.Nodup := addresses_nodup_of_owners (respellState_addresses_nodup p hwf) hv hr
  obtain ⟨hW, hsrc, -⟩ := hL.owners v hv r hr
  have hws : ∀ a, ((((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a) := fun a => word_eraseDecorated _ a
  obtain ⟨hseg, hRF, hAt, hDir⟩ := ownerSegsReaders_route X hT hprobes typed hlabels hLC hoffOcc tabV v hv r hr
  have hlen := hRF.len
  have hfresh : (routeTableSide X).NT.freshFlags = routeFreshFlags (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_freshFlags _ _ _ _
  have hinF : (routeTableSide X).NT.inFlags = routeInFlags (routeTable X (routeTyping X)).transportLabel :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags _ _ _ _
  have htl : (routeTableSide X).NT.listOne (routeTable X (routeTyping X)).transportLabel = true :=
    decide_eq_true (by simp [routeCoreListOne, routeListOne] :
      (routeTable X (routeTyping X)).transportLabel ∈ routeCoreListOne (routeTable X (routeTyping X))
        (routeTable X (routeTyping X)).transportLabel (routeTable X (routeTyping X)).islandLabel)
  have hsh := hRF.shape
  have hone := hRF.one
  have hTy := (hS.words v hv r hr).1
  have hTC := hS.tables v hv r hr
  have hTO := hOnce v hv r hr
  have hlab := ownerLab_spec hS hv hr
  have hsegTgtOne : ∀ s ∈ r.segTgt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).raOf (respellState p)),
      ((routeDeco X p).prog (respellState p)).len s.1 = 1 := by
    intro s hs
    rw [segTgt_eq_map _ _ _ _ r hseg] at hs
    obtain ⟨xb, hxb, rfl⟩ := List.mem_map.mp hs
    have hx := Expr.tgtPos_mem _ r xb hxb
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    have hσ : (ownerSegOf (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) v
          xb.1) ∈ (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a) := by
      rw [hseg a ha]
      exact List.mem_map_of_mem hxa
    have h1 := len_of_segWidth _ _ hws (hone a ha _ hσ)
    split_ifs <;> simpa [dualSeg] using h1
  have hcapT : ∀ x ∈ Expr.capLetters (respellState p).1.1 (routeRail X) r,
      nTurns ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
        ((routeDeco X p).words (respellState p)) letterCup (.cap ((routeDeco X p).raOf (respellState p) x.1, false)) =
        (((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) x.1)).length +
          (((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) x.1)).length := by
    intro x hx
    obtain ⟨hcap, hlt, hrx⟩ := (Expr.mem_capLetters (respellState p).1.1 (routeRail X)).mp hx
    have hw := Expr.capAddrs_sub r x.1 hcap
    have h := recipeCapsRead_cap ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).words (respellState p)) _
      letterCup (routeRail X) r (hcapR v hv r hr) x.1 hcap
    have hrw : railWord (routeRail X) (portWordAt ((routeDeco X p).words (respellState p))
        ((routeDeco X p).raOf (respellState p) x.1, false)) = false := by
      refine railWord_eq_false_of_mem (routeRail X) (a := Expr.letterOf (respellState p).1.1 x) ?_ hrx
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, routeDeco_word X hv hr hw, Expr.letterOf]
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    rw [h, hrw]
    simp [portWordAt]
  refine ⟨⟨hnd, ?_, hW, hAt, hsrc, hRF,
    hfresh, hinF, fun _ _ => rfl, ?_, hDir, routeOwnerTables_joinPartner_none X hT typed v hv r hr, ?_,
    ownerLab_outStarts hS hv hr hnd hTO hTy hTC, ?_, hTO, hTC, hTy, hlab.1, routeRail_dual X, ?_, ?_, ?_, hcapT, ?_,
    hshapes.inputsAnchored_respell hwf hS hOnce (routeRail_dual X) v hv r hr⟩, ?_, hseg, ?_,
    fun k x b hk => routeRail_tgt X hT hprobes hS.words hv hr hk, ?_, hTin v hv r hr,
    routeDeco_cutRail X p, ?_, ?_⟩
  · -- the occurrences read the empty word
    intro c hc hl
    rw [routeDeco_word X hv hr (recipeTriples_addresses r c hc).1]
    exact hshapes.occEmpty_respell hwf v hv r hr c hc hl
  · -- the outputs of the coupons
    exact route_out_length _ _ _ _ _ _ _ letterCup _ _ (routeRail X) _ _ _ hlen hW hws hfresh hsh
  · -- the transports are of list `1`
    intro c _ h
    rw [h]
    exact htl
  · -- no source end
    exact List.eq_nil_of_length_eq_zero (by rw [Expr.length_srcEnds, (hS.words v hv r hr).2.1]; rfl)
  · -- the joins of the tables
    intro free
    exact routeTablesJoin _ _ _ _ _ _ _ letterCup _ free _ _ (routeRail X) _ _ _ hnd hlen hW hws (fun _ _ => rfl)
      hfresh hinF hTC hsh
  · -- the outputs off the rails
    exact routeCouponsOut _ _ _ _ _ _ _ letterCup _ _ _ (routeRail X) _ _ _ hnd hlen hW hws (fun _ _ => rfl) hfresh
      hinF hTC hsh (hdec v hv r hr)
  · -- the cuts are the cuts of the circles
    intro w hw c hc
    exact circleCut_of_cutsAt (routeRail X) (routeTableSide X).NT hS hv hr (Expr.capAddrs_sub r w hw) hc
  · -- as many output letters as places of the target
    have hlet := letters_recipeC_cuts (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
      ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).prog (respellState p))
      ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
      ((routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) hws hrl r hW
    refine (congrArg List.length hlet.2.1).trans ?_
    rw [List.length_map, length_segDecoWord_of_single hsegTgtOne, segTgt_eq_map _ _ _ _ r hseg, List.length_map]
  · -- the port segments are one letter each
    intro s hs
    obtain ⟨-, -, htgt⟩ := hL.owners v hv r hr
    have hkey : segKey s ∈ (r.segTgt ((routeDeco X p).segsAt (respellState p))
        ((routeDeco X p).raOf (respellState p))).map segKey := by
      rw [htgt]
      exact List.mem_map_of_mem hs
    obtain ⟨s', hs', he⟩ := List.mem_map.mp hkey
    have h1 : (segKey s').1 = (segKey s).1 := congrArg Prod.fst he
    simp only [segKey] at h1
    rw [← h1]
    exact hsegTgtOne s' hs'
  · -- the directions of the segments of the letters
    intro x
    rw [ownerSegOf_owner _ _ _ hr]
    exact letterKey_dir _ _ _ _
  · -- the fresh outputs of the tables start their strands at the unit
    intro c hc hl1 j s hjs hfr hd leaf fr
    obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
    have hj : j < ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).length :=
      (List.getElem?_eq_some_iff.mp hjs).1
    have hj' : j < ((respellState p).1.1.word c.2.2).length := by
      rw [← hlen _ ht]
      exact hj
    have hout : (routeDeco X p).outSeg (respellState p) c j = s := by
      simp [ReplayDeco.outSeg, List.getD_eq_getElem?_getD, hjs]
    have hra : ∀ a, (routeDeco X p).raOf (respellState p) a = (chainSkeleton (respellState p)).2 a := fun a =>
      congrFun (derivedChains_snd (respellState p) (routeRecipeDatum X p)) a
    have hsrc0 : (chainTableSrc (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p) c.1
        ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j).isNone =
          true := by
      rw [hra, hra, chainTableSrc_tab _ _ _ (respellState p) v hv r hr c hc hl1 j hj', letterSrcAt_eq_tableSrcAt]
      unfold segFresh segFlags at hfr
      rw [hfresh, hlen _ hs, hlen _ ht] at hfr
      simp only [routeFreshFlags, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj',
        Option.map_some, Option.getD_some, Bool.and_eq_true] at hfr
      exact hfr.1
    have hmem : j ∈ (routeDeco X p).tableStarts
        (chainTableSrc (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p))
        (respellState p) c := by
      unfold ReplayDeco.tableStarts
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hj, ?_⟩
      simp only [hsrc0, hout, hd, Bool.and_self]
    have h := hL.tableFresh v hv r hr c hc hl1 j hmem leaf fr
    rwa [hout] at h
  · -- the segment of every cut reads its cut letter, off the rails
    intro w hw c hc x hx
    have hcc := circleCut_of_cutsAt (routeRail X) (routeTableSide X).NT hS hv hr hw hc
    obtain ⟨hcap, -, -⟩ := (Expr.mem_circleCutsOf _ _ _ _).mp hcc
    obtain ⟨hcapA, hi, hrl0⟩ := (Expr.mem_capLetters _ _).mp hcap
    have hWc := (wordsOK_cap (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
      ((routeDeco X p).segsAt (respellState p)) _ _ ((routeDeco X p).prog (respellState p)) r hW w hcapA).1
    have hi' : c.1 < ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) w)).length := by
      rw [hlen w hw]
      exact hi
    have hone' : ∀ s ∈ (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) w),
        ((routeDeco X p).prog (respellState p)).len s.1 = 1 := fun s hs => len_of_segWidth _ _ hws (hone w hw s hs)
    have hget := segDecoWord_getElem?_single _ _ hone' c.1 hi'
    rw [hWc] at hget
    have hlet : ((((routeDeco X p).prog (respellState p)).word ((routeDeco X p).raOf (respellState p) w))[c.1]?).map
        Prod.fst = some (Expr.letterOf (respellState p).1.1 (w, c.1)) := by
      rw [← List.getElem?_map, hws, routeDeco_word X hv hr hw]
      simp [Expr.letterOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget] at hlet
    rw [List.getD_eq_getElem _ _ hi'] at hx
    have hmem := List.getElem_mem hi'
    generalize ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) w))[c.1] = s
      at hx hlet hmem
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp
      (show (((routeDeco X p).prog (respellState p)).word s.1).length = 1 from hone' s hmem)
    have hw' : ((routeDeco X p).words (respellState p)).word s.1 = [t.1] := by
      rw [← hws, ht]
      rfl
    obtain ⟨i, b, c', rk⟩ := s
    cases b
    · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, ht, List.reverse_singleton, List.map_singleton,
        List.head?_cons, Option.map_some, Option.some.injEq, DecoLetter.dual] at hlet
      simp only [portWordAt, Bool.not_false, ↓reduceIte, hw', WordNode.dualWord, List.mem_reverse, List.mem_map,
        List.mem_singleton, exists_eq_left] at hx
      rw [← hx, hlet]
      exact hrl0
    · simp only [decoWordAt, ↓reduceIte, ht, List.head?_cons, Option.map_some, Option.some.injEq] at hlet
      simp only [portWordAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw', List.mem_singleton] at hx
      rw [hx, hlet]
      exact hrl0
  · -- the cuts linked to their returns
    exact cutLinks_route _ _ _ _ _ _ _ _ _ letterCup _ _ _ (routeRail X) _ _ _ hnd hlen hW hws (fun _ _ => rfl) hfresh
      hinF hTO hTC hsh (hdec v hv r hr)
      (fun w hw c hc => circleCut_of_cutsAt (routeRail X) (routeTableSide X).NT hS hv hr (Expr.capAddrs_sub r w hw) hc)
      (fun w _ => routeDeco_cutsNodup X hwf w)
      (fun x hx y hy => rail_linked_circleCut (routeRail X) hlab.1 hTy hTC (routeRail_dual X) hx hy) hcapT

end Route

end SymPlGH.Record.Direct
