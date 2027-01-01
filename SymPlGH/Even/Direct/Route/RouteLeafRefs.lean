module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeys
public import SymPlGH.Even.Direct.Route.RouteBlocksAligned
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions
public import SymPlGH.Even.Direct.Cut.CutGraphRouteStrips
public import SymPlGH.Even.Direct.Route.RouteMergedTyping

/-!
# The values of the leaves of the route have references of at most one letter

Lemma 14.37 (the enlarged leaf of an island core reads
every letter of its target word at its four slots).

At an island leaf of a compiled owner recipe the pieces are the letters of its target, each at its four slots, and the
segments the runs of one value of these letters off the rails (`leafAt_dlKey`). Every leaf of the compiled expression
of the decorated replay sits at a key of a word node of an owner with that leaf (`leafAt_origin_route`, its leaves being
keys of the oracle values of the nodes, `leafKeys_nodes`), so at the merged table of an entry of the route its value has
references of at most one letter: at a key with a rail every stretch is one letter, and the compact value reads runs of
one value (`routeLeafRefs`). This is the premise `hone` of the lifts of the word nodes of the route, which therefore
hold at the expression of the entry (`routeWalk_nodeLifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## References of one letter -/

section Refs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (P : DecoProgram)

/-- Mapping a selection does not change whether its references have one letter. -/
theorem refsOneLetter_map_iff {G G' : Type} (f : G → G') :
    ∀ σs : DecoSel R₀ G, RefsOneLetter P (σs.map f) ↔ RefsOneLetter P σs
  | .lit _ => Iff.rfl
  | .ref _ _ _ => Iff.rfl
  | .cat x y => by
      simp only [DecoSel.map, RefsOneLetter, refsOneLetter_map_iff f x, refsOneLetter_map_iff f y]
  | .dupRef _ _ _ _ => Iff.rfl

/-- References of one letter are one-letter references. -/
theorem refsOneLetter_iff_oneLetterRefs {G : Type} :
    ∀ σs : DecoSel R₀ G, RefsOneLetter P σs ↔ OneLetterRefs P σs
  | .lit _ => Iff.rfl
  | .ref _ _ _ => Iff.rfl
  | .cat x y => by
      simp only [RefsOneLetter, OneLetterRefs, refsOneLetter_iff_oneLetterRefs x,
        refsOneLetter_iff_oneLetterRefs y]
  | .dupRef _ _ _ _ => Iff.rfl

end Refs

namespace CutGraph

/-! ## The pieces and the segments of an island leaf -/

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState} {vi : ℕ} {r : Recipe}

/-- **At an island leaf of a compiled owner recipe the stretches are single letters and the runs have one value**:
the pieces are the letters of its target at its four slots and the segments the runs of one value of these letters off
the rails, when the leaf is a table of list `1` other than the transport. -/
theorem leafAt_dlKey (isStrip : ℕ → Bool) {l : ℕ} (hL : NT.listOne l = true) (ht : l ≠ transportLabel)
    {b : Bool} (hc : coreOf l = some (.dl b)) :
    ∀ (r' : Recipe) (offW off : ℕ) (s t : ℕ × Bool),
      StripAt isStrip (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r') off l s t →
        (∃ Lp, (passPieces X NT Dd hpos transportLabel coreOf rail p r' offW).lookup (offW + off) = some Lp ∧
          ∀ w b' s' e' f, (.inr (w, b', s', e', f) : RawPiece R) ∈ Lp → e' - s' ≤ 1) ∧
        (∃ Ls, (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW).lookup (offW + off) = some Ls ∧
          ∀ st len rev d g, ReadSeg.run st len rev d g ∈ Ls → len ≤ 1)
  | .coupon l0 s0 t0, offW, off, s, t, hs => by
      cases hL0 : NT.listOne l0
      · exact absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_couponExpr_of_not NT (Dd.words p) hL0)
          off l s t)
      · have htab : ∀ o, StripAt (R := R) isStrip (tableExpr NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0)) o
            l s t → StripAt (R := R) isStrip (.table l0 (Dd.raOf p s0, false) (Dd.raOf p t0, false)) o l s t := by
          intro o ho
          unfold tableExpr at ho
          split at ho
          · rcases ho with ho | ⟨-, ho⟩
            · exact ho
            · exact absurd ho (not_stripAt_of_tableFree isStrip _ (tableFree_freshReadOf ‹_›) _ l s t)
          · exact ho
        have hst : StripAt (R := R) isStrip (.table l0 (Dd.raOf p s0, false) (Dd.raOf p t0, false))
            (off - inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0)) l s t ∧
            inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) ≤ off := by
          change StripAt isStrip (couponExpr NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0)) off l s t at hs
          unfold couponExpr at hs
          rw [ite_eq_left hL0] at hs
          cases hri : inReadOf NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) with
          | none =>
              rw [hri] at hs
              rw [inWords_of_none hri, Nat.sub_zero]
              exact ⟨htab off hs, Nat.zero_le _⟩
          | some ri =>
              rw [hri] at hs
              rcases hs with hs | ⟨hle, hs⟩
              · exact absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_inReadOf hri) _ l s t)
              · have hw : inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) = wordCount ri := by
                  simp [inWords, hri]
                rw [hw]
                exact ⟨htab _ hs, hle⟩
        obtain ⟨⟨hoff, hll, -, -, -⟩, hle⟩ := hst
        have hoff' : off = inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) := by omega
        subst hoff' hll
        refine ⟨?_, ?_⟩
        · simp only [passPieces, hL0, ↓reduceIte, ht, hc, List.lookup, beq_self_eq_true, Option.some.injEq,
            exists_eq_left']
          intro w b' s' e' f hm
          simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hm
          obtain ⟨j, -, hj⟩ := hm
          rcases hj with h | h | h | h <;>
            · simp only [letterPiece] at h
              split_ifs at h <;> simp only [Sum.inr.injEq, Prod.mk.injEq] at h <;> omega
        · simp only [passReadSegs, hL0, ↓reduceIte, ht, hc, List.lookup, beq_self_eq_true, Option.some.injEq,
            exists_eq_left']
          intro st len rev d g hm
          simp only [List.mem_flatMap, List.mem_range, List.mem_append] at hm
          obtain ⟨j, -, hj⟩ := hm
          rcases hj with ((h | h) | h) | h <;>
            · simp only [letterSegs] at h
              split_ifs at h
              · exact absurd h List.not_mem_nil
              · simp only [List.mem_singleton, ReadSeg.run.injEq] at h
                omega
  | .identity _, _, _, _, _, hs => hs.elim
  | .cup _, _, _, _, _, hs => hs.elim
  | .cap _, _, off, s, t, hs =>
      absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_cutCap _ _ _) off l s t)
  | .comp f g, offW, off, s, t, hs => by
      rcases hs with hs | ⟨hle, hs⟩
      · obtain ⟨⟨Lp, hp, hp'⟩, ⟨Ls, hsg, hsg'⟩⟩ := leafAt_dlKey isStrip hL ht hc f offW off s t hs
        exact ⟨⟨Lp, by simp only [passPieces, List.lookup_append, hp, Option.some_or], hp'⟩,
          ⟨Ls, by simp only [passReadSegs, List.lookup_append, hsg, Option.some_or], hsg'⟩⟩
      · have hle' : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) ≤ off := hle
        obtain ⟨⟨Lp, hp, hp'⟩, ⟨Ls, hsg, hsg'⟩⟩ := leafAt_dlKey isStrip hL ht hc g
          (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
          (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) s t hs
        rw [show offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) +
            (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) = offW + off by omega] at hp hsg
        have hnp : (passPieces X NT Dd hpos transportLabel coreOf rail p f offW).lookup (offW + off) = none :=
          lookup_none_of_keys (fun e he => (passPieces_keys f offW e he).2) (by omega)
        have hns : (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r f offW).lookup (offW + off) =
            none := lookup_none_of_keys (fun e he => (passReadSegs_keys f offW e he).2) (by omega)
        exact ⟨⟨Lp, by simp only [passPieces, List.lookup_append, hnp, hp, Option.none_or], hp'⟩,
          ⟨Ls, by simp only [passReadSegs, List.lookup_append, hns, hsg, Option.none_or], hsg'⟩⟩
  | .tensor f g, offW, off, s, t, hs => by
      rcases hs with hs | ⟨hle, hs⟩
      · obtain ⟨⟨Lp, hp, hp'⟩, ⟨Ls, hsg, hsg'⟩⟩ := leafAt_dlKey isStrip hL ht hc f offW off s t hs
        exact ⟨⟨Lp, by simp only [passPieces, List.lookup_append, hp, Option.some_or], hp'⟩,
          ⟨Ls, by simp only [passReadSegs, List.lookup_append, hsg, Option.some_or], hsg'⟩⟩
      · have hle' : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) ≤ off := hle
        obtain ⟨⟨Lp, hp, hp'⟩, ⟨Ls, hsg, hsg'⟩⟩ := leafAt_dlKey isStrip hL ht hc g
          (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
          (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) s t hs
        rw [show offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) +
            (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) = offW + off by omega] at hp hsg
        have hnp : (passPieces X NT Dd hpos transportLabel coreOf rail p f offW).lookup (offW + off) = none :=
          lookup_none_of_keys (fun e he => (passPieces_keys f offW e he).2) (by omega)
        have hns : (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r f offW).lookup (offW + off) =
            none := lookup_none_of_keys (fun e he => (passReadSegs_keys f offW e he).2) (by omega)
        exact ⟨⟨Lp, by simp only [passPieces, List.lookup_append, hnp, hp, Option.none_or], hp'⟩,
          ⟨Ls, by simp only [passReadSegs, List.lookup_append, hns, hsg, Option.none_or], hsg'⟩⟩

end Owner

/-! ## The leaves of the nodes are keys -/

section Deco

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (leafL : ℕ → Bool)

/-- **Every island leaf of the expression of a node of the decorated replay is a key of its oracle values**
(Lemma 14.34), when the coupon nodes are occurrences and the island leaves are tables of list `1` of leaf kind other
than the transport. -/
theorem leafKeys_nodes (p : MacroState)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false)
    (hdl : ∀ l, leafL l = true → l ≠ transportLabel ∧ ∃ s, coreOf l = some (.dl s)) :
    ∀ v ∈ p.1.2.2,
      StripsOK leafL (fun _ _ => True)
        (nodeW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
        (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf Dd.readFlags)
        (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
        (nodeCarriedOf X NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) Dd.readFlags) p v) := by
  intro v hv
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      have hL := hcoupon _ hv l rfl
      intro off l' s t hs
      exact absurd (stripAt_withReads leafL _ _ _ _ _ _ _ hs) (not_stripAt_of_tableFree leafL _
        (tableFree_nodeExpr_coupon NT T p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p) row hL)
        off l' s t)
  | inr recipe =>
      intro off l' s t hs
      have hc : ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true → leafL c.1 = true → ∀ ms', ∃ σ,
          routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p
            (.inr recipe, row) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) ms'
            ((Dd.segsAt p (Dd.raOf p c.2.2)).map (Dd.memOf p (.inr recipe, row))) = some σ ∧ True := by
        intro c _ _ hS ms'
        obtain ⟨hne, s0, hk⟩ := hdl c.1 hS
        rw [routeTabVOf_dl hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf _ p _ hne hk]
        exact ⟨_, rfl, trivial⟩
      obtain ⟨σ, hσ, -⟩ := stripAt_recipeC_at leafL NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p)
        (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p (.inr recipe, row))
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr recipe, row))
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr recipe, row))
        (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p
          (.inr recipe, row)) rail
        (Q := fun _ _ => True) recipe 0 0 []
        (creatorsAt_self NT _ _ _ _ _ recipe) hc off l' s t (stripAt_withReads leafL _ _ _ _ _ _ _ hs)
      exact ⟨σ, by rw [Nat.zero_add] at hσ; exact hσ, trivial⟩

end Deco

end CutGraph

/-! ## The route -/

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

set_option quotPrecheck false in
local notation "LeafR" =>
  leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **An island leaf of the route is a table of list `1` of leaf kind, other than the transport** (Lemma 14.37). -/
theorem routeLeafKind : ∀ l, LeafR l = true → (routeTableSide X).NT.listOne l = true ∧
    l ≠ (routeTable X (routeTyping X)).transportLabel ∧
    ∃ s, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.dl s) := by
  intro l hl
  have hs : ∃ s, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l =
      some (.dl s) := by
    unfold leafOfCore at hl
    split at hl
    · exact ⟨_, ‹_›⟩
    · exact absurd hl (by decide)
  obtain ⟨s, hs⟩ := hs
  obtain ⟨rfl, hk'⟩ := routeCoreOf_mem hs
  obtain ⟨s', hs'⟩ := mem_islandLabels_of_routeCoreOf (routeTable X (routeTyping X)) hs
  exact ⟨(routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_core (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) _ _ hk',
    fun e => (routeTable X (routeTyping X)).transportLabel_not_mem_islandLabels s' (e ▸ hs'), s, hs⟩

/-- **Every island leaf of the compiled expression of the route sits at a key of a word node of an owner, where its
recipe has the leaf** (Lemma 14.37): at the respelled terminal state, under the hypotheses of
`routeDeco_laws`, the key of the leaf has the origin `.word v k`, the vertex `v` is an owner with recipe `r`, the
compiled recipe has the leaf at its word node `k`, and its label is a table of list `1`, not the transport, of leaf
kind. -/
theorem leafAt_origin_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {off l : ℕ} {s t : ℕ × Bool}
    (hs : StripAt LeafR (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)
        hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).1 off l s t) :
    ∃ v k r, (finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.1.lookup off = some (KeyOrigin.word v k) ∧
      (vertexAt (respellState p) v).1 = .inr r ∧
      StripAt LeafR (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
        ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r) k l s t ∧
      (routeTableSide X).NT.listOne l = true ∧ l ≠ (routeTable X (routeTyping X)).transportLabel ∧
      ∃ b, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.dl b) := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hfin := simAt_final_terminal _ _ (routeTable X (routeTyping X)) _ _ _ hpos _ _ _ _ _ _ _ (fun _ => (1 : Unit)) hB
    hL.passage
  obtain ⟨_, -, hsim, hK⟩ := hfin
  have he : (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).1 =
      (finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).1 := hsim.expr
  rw [he] at hs
  have hkeys := leafKeys_nodes (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X) LeafR
    (respellState p) (routeDeco_coupon X hT) (fun l hl => (routeLeafKind X l hl).2)
  obtain ⟨v, k, hv, hm, hk⟩ := stripAt_finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
    (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (routeRail X) (respellState p) LeafR
    (fun v hv off' l' s' t' hs' => by
      obtain ⟨σ, hσ, -⟩ := hkeys _ (vertexAt_mem _ hv) off' l' s' t' hs'
      exact ⟨σ, hσ⟩) off l s t hs
  have hlook := lookup_of_mem_nodup hK.2 hm
  have hvm := vertexAt_mem _ hv
  have hc := stripAt_withReads LeafR _ _ _ _ _ _ _ hk
  have hS := stripAt_table LeafR _ _ _ _ _ hc
  obtain ⟨hlist, hne, b, hb⟩ := routeLeafKind X l hS
  generalize hvv : vertexAt (respellState p) v = vv at hc hvm
  obtain ⟨kind, row⟩ := vv
  cases kind with
  | inl c =>
      have hc' : StripAt LeafR (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X))
          (respellState p).1.1 ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
          ((routeDeco X p).raOf (respellState p)) (.inl c, row)) k l s t := hc
      exact absurd hc' (not_stripAt_of_tableFree LeafR _
        (tableFree_nodeExpr_coupon (routeTableSide X).NT (routeTable X (routeTyping X)) (respellState p).1.1
          ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
          ((routeDeco X p).raOf (respellState p)) row (routeDeco_coupon X hT _ hvm c rfl)) k l s t)
  | inr r =>
      exact ⟨v, k, r, hlook, by rw [hvv], hc, hlist, hne, b, hb⟩

set_option quotPrecheck false in
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd)

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  KeyRuns.compactDecoW (respellState p) (KeyRuns.slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  KeyRuns.phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (KeyRuns.slpChains (respellState p) S)
    (routeRecipeDatum X p).cuts

set_option maxHeartbeats 400000 in
/-- **The values of the island leaves of the expression of an entry of the route have references of at most one
letter** (Lemma 14.37), at the merged table over the compressed program: every leaf sits at a key of an
island leaf of an owner recipe (`leafAt_origin_route`), whose stretches are single letters and whose runs have one
value (`leafAt_dlKey`). The premise `hone` of `routeNodeLifts_atRoute`. -/

theorem routeLeafRefs {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) {S : KeyRuns.KeySLP}
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (ρ : H) :
    WordNodesFit Tl (routeEx X) (eraseDecorated (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S]))
      (fun _ J off => leafFlagOf LeafR J = true →
        RefsOneLetter (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S])
          ((((routeMerged (CRB[p, hpos, TP, ss, rd]).build PCW[p, S] PHI[p, S] (routeRail X)
            (CRB[p, hpos, TP, ss, rd]).build.turns (routeOriginTable X p hpos)).1).lookup off).getD (.lit [])))
      ρ (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p)).1 PHI[p, S]) 0 := by
  have hroot := root_cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) TP
    (ss := ss) (rd := rd)
  refine WordNodesFit.mono (fun _ J off h hJ => ?_) ρ _ 0
    (wordNodesFit_stripAt_of LeafR Tl (routeEx X) _
      (fun o _ _ _ => RefsOneLetter (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S])
        ((((routeMerged (CRB[p, hpos, TP, ss, rd]).build PCW[p, S] PHI[p, S] (routeRail X)
          (CRB[p, hpos, TP, ss, rd]).build.turns (routeOriginTable X p hpos)).1).lookup o).getD (.lit [])))
      ρ _ 0 fun o l s t _ hs => ?_)
  · cases J with
    | table l s t => exact h l s t rfl hJ
    | _ => simp [leafFlagOf] at hJ
  rw [Nat.sub_zero] at hs
  obtain ⟨s₀, t₀, hs₀, -, -⟩ := stripAt_mapAddr LeafR _ _ o l s t hs
  obtain ⟨v, k, r, hlook, hvr, hk, hL, hne, b, hb⟩ := leafAt_origin_route X hT hprobes typed hlabels hLC hpos hs₀
  obtain ⟨⟨Lp, hLp, hLp'⟩, ⟨Ls, hLs, hLs'⟩⟩ := leafAt_dlKey (X := routeEx X) (NT := (routeTableSide X).NT)
    (Dd := routeDeco X p) (hpos := hpos) (transportLabel := (routeTable X (routeTyping X)).transportLabel)
    (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (rail := routeRail X) (p := respellState p) (vi := v) (r := r) LeafR hL hne hb r 0 k s₀ t₀ hk
  rw [Nat.zero_add] at hLp hLs
  have hpieces : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup o).getD []) =
      (numberPieces 0 Lp).map (movePiece (KeyRuns.phiOf PHI[p, S])) := by
    rw [moveOrigins, lookup_map_snd, lookup_map_snd, hlook]
    simp [originPieces, hvr, hLp]
  have hsegs : (CRB[p, hpos, TP, ss, rd]).keys.lookup o = some Ls := by
    have hk : (CRB[p, hpos, TP, ss, rd]).keys = (finalKt (routeEx X) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.1.map fun (t : ℕ × KeyOrigin) => (t.1, originSegs (routeEx X) (routeTableSide X).NT
          (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p) t.2) := rfl
    rw [hk, lookup_map_snd, hlook]
    simp [originSegs, hvr, hLs]
  have key : RefsOneLetter (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S])
      (mergedOracle (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S])
        (groupWordValue (CRB[p, hpos, TP, ss, rd]).build.words fun _ => (1 : Unit)) (routeRail X)
        (compactTurns (CRB[p, hpos, TP, ss, rd]).build (PCW[p, S]).length)
        (fun o => ((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup o).getD []) o) := by
    unfold mergedOracle
    by_cases hr : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup o).getD []).any
        (pieceHasRail (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S]) (routeRail X)) = true
    · refine refsOneLetter_mergeKey_rail _ _ (routeEx X).letterOf (routeRail X) _ _ hr fun w b' s' e' x hm => ?_
      dsimp only at hm
      rw [hpieces] at hm
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
      rcases q with s₂ | ⟨w₀, b₀, s₁, e₁, x₀⟩
      · simp [movePiece] at hqe
      simp only [movePiece, Sum.inr.injEq, Prod.mk.injEq] at hqe
      obtain ⟨-, rfl, rfl, rfl, -⟩ := hqe
      obtain ⟨f, hf⟩ := mem_raw_of_mem_numberPieces 0 Lp hq
      have h1 := hLp' w₀ b₀ s₁ e₁ f hf
      simp only [pieceLetters, List.length_take]
      omega
    · simp only [mergeKey, Bool.not_eq_true] at hr ⊢
      rw [hr]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [refsOneLetter_map_iff]
      cases hτ : (compactTurns (CRB[p, hpos, TP, ss, rd]).build (PCW[p, S]).length).lookup o with
      | none => trivial
      | some σc =>
          refine (refsOneLetter_iff_oneLetterRefs _ σc).mpr (oneLetterRefs_build _ hroot _ o ?_ σc hτ)
          intro segs hs' sg hsg st len rev dual g hsge
          rw [hsegs, Option.some.injEq] at hs'
          subst hs' hsge
          exact hLs' st len rev dual g hsg
  have hm := lookup_mergeTurnsW (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S])
    (CRB[p, hpos, TP, ss, rd]).build.words (fun _ => (1 : Unit)) (build_words_zero _) (routeRail X)
    (compactTurns (CRB[p, hpos, TP, ss, rd]).build (PCW[p, S]).length)
    (moveOrigins PHI[p, S] (routeOriginTable X p hpos)) (extendsW_refl _) (extendsW_refl _) o
  rw [lookup_map_sel] at hm
  show RefsOneLetter _ (((mergeTurnsW (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S])
    (CRB[p, hpos, TP, ss, rd]).build.words (routeRail X)
    (compactTurns (CRB[p, hpos, TP, ss, rd]).build (PCW[p, S]).length)
    (moveOrigins PHI[p, S] (routeOriginTable X p hpos))
    (mergeKeys (compactTurns (CRB[p, hpos, TP, ss, rd]).build (PCW[p, S]).length)
      (moveOrigins PHI[p, S] (routeOriginTable X p hpos))) (CRB[p, hpos, TP, ss, rd]).build.words).1.lookup o).getD
    (.lit []))
  cases hl : (mergeTurnsW (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S])
    (CRB[p, hpos, TP, ss, rd]).build.words (routeRail X)
    (compactTurns (CRB[p, hpos, TP, ss, rd]).build (PCW[p, S]).length)
    (moveOrigins PHI[p, S] (routeOriginTable X p hpos))
    (mergeKeys (compactTurns (CRB[p, hpos, TP, ss, rd]).build (PCW[p, S]).length)
      (moveOrigins PHI[p, S] (routeOriginTable X p hpos))) (CRB[p, hpos, TP, ss, rd]).build.words).1.lookup o with
  | none => trivial
  | some σ =>
      rw [hl, Option.map_some, Option.getD_some] at hm
      rw [Option.getD_some, ← refsOneLetter_map_iff _ (groupWordValue _ fun _ => (1 : Unit)) σ, hm]
      exact key

/-- **The lifts of the turn coordinates of every word node of the expression of an entry of the route run along the
letters of its value from the left lift of its output** (Section 13 and Lemma 14.37; `RouteNodeLifts`), the leaves
reading the lifts of a leaf, at the merged table over the compressed program: `routeNodeLifts_atRoute` with the letter
fit of `routeWalk_letterFit_route` and the leaf values of `routeLeafRefs`. The premise `hnl` of the lifts of the strip
values, the strip pairs and the walk pairs. -/
theorem routeWalk_nodeLifts {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) {S : KeyRuns.KeySLP}
    (hS : KeyRuns.KeySLPOK (respellState p) (KeyRuns.termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (val : ℕ → (routeTDatum X).Perms) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S]))
      (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p)).1 PHI[p, S]) = some (E, ps)) :
    WordNodesFit (routeTL X) (routeEx X) (eraseDecorated (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S]))
      (RouteNodeLifts (routeTL X) (routeEx X) (eraseDecorated (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S]))
        (turnCoords (routeEx X) (routeLetterCup X)
          (eraseDecorated (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S])))
        (compactProg (CRB[p, hpos, TP, ss, rd]).build PCW[p, S])
        (routeMerged (CRB[p, hpos, TP, ss, rd]).build PCW[p, S] PHI[p, S] (routeRail X)
          (CRB[p, hpos, TP, ss, rd]).build.turns (routeOriginTable X p hpos)).1 val LeafR)
      ρ (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p)).1 PHI[p, S]) 0 :=
  routeNodeLifts_atRoute X _ _ _ val _ ρ 0 hE
    (routeWalk_letterFit_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) ρ)
    (routeLeafRefs X hT hprobes typed hlabels hLC hpos TP ss rd (routeTL X) ρ)

end Route

end CutGraph

end SymPlGH.Record.Direct
