module

public import SymPlGH.Even.Direct.PositionsExtra
public import SymPlGH.Even.Direct.Route.RouteDeco

/-!
# The compressed positions of the far words at the route

See Lemma 14.37.

At the respelled terminal state the decorated replay of the route is that of the recipe datum of the route
(`routeRecipeDatum`), which holds its laws (`routeRecipeDatum_laws`). Its coupon nodes carry old labels, not of list
`1` (`routeDeco_coupon`); its island strips are tables of list `1` of strip kind (`routeDeco_stripKind`); the far
segments of its strips are letter nodes (`routeDeco_letter`); and its table sources send every far output segment `j`
of a strip to the output segment `m - 1 - j`, at the numbers of segments (`routeDeco_src`: the table sources read the
letter sources at the word lengths, and the words of an owner have one letter per segment). So every strip entry of its
compiled expression has a value in the mirror shape (`routeDeco_stripsOK`), and the position theorem at the route
follows from the total of the far lengths and the sizes of the members of the first halves
(`routePositions_of_sizes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The recipe datum of the route holds its laws at the respelled terminal state** (Lemma 14.34),
with the table sources
of the respelled state and the island strips, under the hypotheses of `routeDeco_laws`. -/
theorem routeRecipeDatum_laws {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    DatumLaws ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      ((routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K))
      (chainTableSrc (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p))
      (routeStripL X) (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (routeRecipeDatum X p) (respellState p) :=
  routeTableSide_datumLaws X
    (chainTableSrc (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p))
    (routeStripL X) (routeStripL_sl X) hT hprobes typed hlabels
    (tablesOnce_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) (routeTableSide X).NT.listOne typed.2.2.2
      (routeCoreNodup X (routeTyping X)))
    hLC
    (nodeStartPlaces_nodup_of_terminal (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      hT.wellFormed hT.opposite hT.history)
    (ports_nodup_of_opposite p.1 hT.wellFormed hT.opposite)
    (chainTableSrc_tab _ _ _ (respellState p))

/-- **The coupon nodes of the respelled terminal state are not of list `1`** (Lemma 14.34): they are nodes of the record
with old labels, and no old label is of list `1` with the island cores. -/
theorem routeDeco_coupon {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → (routeTableSide X).NT.listOne l = false := by
  intro v' hv' l hl
  obtain ⟨v, hv, -, hrel⟩ := exists_rel_of_mem_right (respellState_nodes p hT.wellFormed.recipes) v' hv'
  rcases hrel with ⟨l', hl', rfl⟩ | ⟨r, r', hr, hr', -, -⟩
  · rcases hT.oldNodes _ hv with ⟨l'', hold, hvl⟩ | ⟨recipe, hr, -⟩
    · rw [hl] at hvl
      cases hvl
      exact (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_old (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) _ _ (routeTable X (routeTyping X)).transportApart.1
        (fun k hk => coreLabel_islandLabel_not_old hk) hold
    · rw [hl] at hr
      cases hr
  · rw [hr'] at hl
    cases hl

/-- **The island strips of the route are tables of list `1` of strip kind.** -/
theorem routeDeco_stripKind : ∀ l, routeStripL X l = true → (routeTableSide X).NT.listOne l = true ∧
    l ≠ (routeTable X (routeTyping X)).transportLabel ∧
    ∃ s, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.sl s) := by
  intro l hl
  obtain ⟨s, hs⟩ := routeStripL_sl X l hl
  obtain ⟨rfl, hk'⟩ := routeCoreOf_mem hs
  obtain ⟨s', hs'⟩ := mem_islandLabels_of_routeCoreOf (routeTable X (routeTyping X)) hs
  exact ⟨(routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_core (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) _ _ hk',
    fun e => (routeTable X (routeTyping X)).transportLabel_not_mem_islandLabels s' (e ▸ hs'), s, hs⟩

/-- **The far segments of the island strips of the route are letter nodes** (the one-letter segments of the recipe
words). -/
theorem routeDeco_letter {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, routeStripL X c.1 = true →
      ∀ s ∈ (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2),
        ∃ t, ((routeDeco X p).prog (respellState p)).node s.1 = .letter t :=
  fun v hv recipe hr c hc _ s hs => (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes.oneLetter v hv
    recipe hr c.2.2 (recipeTriples_addresses recipe c hc).2 s hs

/-- **The table sources of the route send every far output segment of a strip to its mirror** (Lemma 14.37): the table
sources of the respelled state read the letter sources at the word lengths (`chainTableSrc_tab`), the letter source of
an enlarged strip sends the far output `j` to `n + (m - 1 - j)` (`letterSrcAt_sl`), and a word of an owner has one
letter per segment (`segsAt_terminal`). -/
theorem routeDeco_src {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, routeStripL X c.1 = true →
      ∀ j < (((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).length -
          ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1)).length) / 2,
        chainTableSrc (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p)
            c.1 ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j =
          some (((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1)).length +
            (((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).length - 1 -
              j)) := by
  intro v hv recipe hr c hc hS j hj
  have hF : SegFacts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) :=
    segFacts_respell _ _ (routeTable X (routeTyping X)) hT hprobes hlabels typed.2.2.1
      (tablesContinue_of_shaped (routeTable X (routeTyping X))
        (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
          (routeKeyData X (routeTyping X)).extraTypes) _ typed.2.2.2 (routeCoreNodup X (routeTyping X)))
  obtain ⟨hL, hne, s0, hk⟩ := routeDeco_stripKind X c.1 hS
  have hra : ∀ a, (chainSkeleton (respellState p)).2 a = (routeDeco X p).raOf (respellState p) a := fun a => by
    show _ = (derivedChains (respellState p) _).2 a
    rw [derivedChains_snd]
  obtain ⟨hs, ht⟩ := recipeTriples_addresses recipe c hc
  have hlen : ∀ a ∈ recipe.addresses,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length := by
    intro a ha
    have e := segsAt_terminal (rail := routeRail X) (NT := (routeTableSide X).NT) hF hv hr ha
    have e' := congrArg List.length e
    simp only [List.length_map, Expr.length_posWord] at e'
    exact e'
  rw [hlen _ hs, hlen _ ht] at hj ⊢
  have h1 := chainTableSrc_tab (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (routeTableSide X).NT.listOne (respellState p) v hv recipe hr c hc hL j (by omega)
  rw [hra, hra] at h1
  rw [h1, letterSrcAt_sl hne hk]
  simp [slLetterSrc, hj]

end Route

end SymPlGH.Record.Direct
