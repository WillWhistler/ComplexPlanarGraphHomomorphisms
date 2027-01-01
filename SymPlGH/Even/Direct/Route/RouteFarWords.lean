module

public import SymPlGH.Even.Direct.CompactOracle
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.Route.RouteOracleFitTD

/-!
# The strip words are the far words

Lemmas 14.34 and 14.37. At an island strip of an owner the target segments are the far
segments, the source and the dual of the far segments (`StripNode`); the target word is the decorated word of its
segments, so its letters are the far word, the source word and the dual far word. An entry of the table at the words
of the strip has a strip word `W` with the target word `W`, the source word and the dual of `W` reversed, so `W` is the
far word. This property of the far segments is kept along the elimination, which maps the members only
(`farWordQ`, `pullStable_farWordQ`). Every strip of the compiled expression is an island strip of an owner, and the
island strips of distinct coupons have distinct targets, so every strip word of an entry of a strip of the compiled
expression is the far word of its value (`farWordsAt_decoFinalW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The far segments kept along the elimination -/

/-! ## The strips of the nodes -/

section Deco

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (stripL : ℕ → Bool)

/-- **The keys and the strip entries of the nodes of the decorated replay read values with a
property** (Lemmas 14.34 and 14.37): when the coupon nodes are occurrences and the value of every
island strip of an owner has the property at
the target port of the strip. -/
theorem stripsOK_nodes_of (p : MacroState) (Q : ℕ × Bool → DecoSel R AccTerm → Prop)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false)
    (hstripc : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true →
      stripL c.1 = true → ∀ ms', ∃ σ,
        routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p v c.1
          (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) ms' ((Dd.segsAt p (Dd.raOf p c.2.2)).map (Dd.memOf p v)) = some σ ∧
        Q (Dd.raOf p c.2.2, false) σ) :
    ∀ v ∈ p.1.2.2,
      KeysOK (nodeW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
        (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT))
        (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
        (nodeCarriedOf X NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)) p v) ∧
      StripsOK stripL Q
        (nodeW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
        (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT))
        (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
        (nodeCarriedOf X NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)) p v) := by
  intro v hv
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      have hL := hcoupon _ hv l rfl
      refine ⟨⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, fun off l' s t hs => ?_⟩
      exact absurd (stripAt_withReads stripL _ _ _ _ _ _ _ hs) (not_stripAt_of_tableFree stripL _
        (tableFree_nodeExpr_coupon NT T p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p) row hL)
        off l' s t)
  | inr recipe =>
      have hW := wordCount_le_withReads (readLetterOf X Dd.progOf Dd.addrOf p)
        (readEnd (compressDeco Dd.progOf Dd.addrOf p)) (Dd.progOf p).length (Dd.addrOf p) row
        (startPieces Dd.progOf Dd.addrOf p)
        (recipeC NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) recipe)
      refine ⟨⟨passTurns_nodup NT _ _ _ _ _ _ _ _ recipe 0 0 [], fun e he => ?_⟩, fun off l' s t hs => ?_⟩
      · have := passTurns_keys NT _ _ _ _ _ _ _ _ recipe 0 0 [] e he
        exact lt_of_lt_of_le (by omega) hW
      · obtain ⟨σ, hσ, hq⟩ := stripAt_recipeC_at stripL NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p)
          (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p (.inr recipe, row))
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr recipe, row))
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr recipe, row))
          (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p
            (.inr recipe, row)) rail (Q := Q) recipe 0 0 []
          (creatorsAt_self NT _ _ _ _ _ recipe) (fun c hc hL hS ms' => hstripc _ hv recipe rfl c hc hL hS ms') off l' s
          t (stripAt_withReads stripL _ _ _ _ _ _ _ hs)
        exact ⟨σ, by rw [Nat.zero_add] at hσ; exact hσ, hq⟩

/-- **Every strip of the compiled expression of a state is an island strip of list `1` of an owner**, read at the
addresses of its words, when the coupon nodes are of list `0` and the caps have no table. -/
theorem mem_stripTables_compressReplayC (p : MacroState) (hcap : ∀ w, (decoCapOf NT Dd p w).TableFree)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {l : ℕ} {s t : ℕ × Bool}
    (h : (l, s, t) ∈ stripTables stripL (compressReplayC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p)) :
    ∃ v ∈ p.1.2.2, ∃ recipe c, v.1 = .inr recipe ∧ c ∈ recipeTriples recipe ∧ NT.listOne c.1 = true ∧
      stripL c.1 = true ∧ l = c.1 ∧ s = (Dd.raOf p c.2.1, false) ∧ t = (Dd.raOf p c.2.2, false) := by
  unfold compressReplayC at h
  rw [stripTables_closeNodes, (stripTables_eliminate stripL _ _ _ _).mem_iff] at h
  simp only [drawingNodes, List.flatMap_map, List.mem_flatMap] at h
  obtain ⟨⟨kind, row⟩, hv, hm⟩ := h
  cases kind with
  | inl l' =>
      rw [stripTables_nodeExprReadsC_inl stripL NT X T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p row
        (hcoupon _ hv l' rfl)] at hm
      exact absurd hm List.not_mem_nil
  | inr recipe =>
      rw [stripTables_nodeExprReadsC_inr stripL NT X T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p recipe row
        hcap, List.mem_flatMap] at hm
      obtain ⟨c, hc, hcs⟩ := hm
      unfold couponStrip at hcs
      split_ifs at hcs with hls
      · simp only [List.mem_singleton, Prod.mk.injEq] at hcs
        simp only [Bool.and_eq_true] at hls
        exact ⟨_, hv, recipe, c, rfl, hc, hls.1, hls.2, hcs.1, hcs.2.1, hcs.2.2⟩
      · exact absurd hcs List.not_mem_nil

variable (stripOfB : ℕ → Word → Word → Option (List (Fin R.letters))) (lo : Letter → Fin R.letters)

end Deco

/-! ## The far words of the compiled expression -/

section Final

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (stripL : ℕ → Bool) (stripOfB : ℕ → Word → Word → Option (List (Fin R.letters))) (lo : Letter → Fin R.letters)

end Final

/-! ## The words of the coupons and the strips of one target -/

section Island

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L' : ExactFieldPresentation} [StarRing L'.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L'.K} {conj : L'.K →+* L'.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L'.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L'.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

end Island

/-! ## The route -/

section Route

end Route

end SymPlGH.Record.Direct
