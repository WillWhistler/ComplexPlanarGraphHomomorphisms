module

public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip
public import SymPlGH.Even.Direct.Replay.ReplayOracleStripBase
public import SymPlGH.Even.Direct.StripPositions

/-!
# The two halves of the strip values

Lemmas 14.34 and 14.37 (the far word of
an island strip is one interval of a ribbon, read letter by letter). At an island strip of an owner recipe the target
segments are the far word `F`, the source and the dual of `F` (`StripNode`), and the strip value reads `F` under the
members of its output segments and the dual of `F` under the members of the last `|F|` output segments
(`stripLetterVal`). The table sends the output segment `j < |F|` to the output segment `m - 1 - j` (`slLetterSrc`), so
the members of the two halves agree in reverse order at every assignment (`mirror_of_tablesSrc`): the strip value has
the **mirror shape** (`StripMirror`). The mirror shape is kept by every map of the terms that pulls back the
assignments (`pullStable_stripMirror`), so every strip entry of the compiled expression of the decorated replay has it
(`stripsOK_decoFinalW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The mirror shape -/

/-- **The mirror shape of a strip value** (Lemmas 14.34 and 14.37): the far word `F`, at most `n` segments of letter
nodes of the program `P`, under the members `ms₁` of its letters, then the dual of `F` under members `ms₂` that agree
with `ms₁` in reverse order at every assignment of the variables and the frames. -/
def StripMirror (P : DecoProgram) (n : ℕ) (σ : DecoSel R AccTerm) : Prop :=
  ∃ (F : List (ℕ × Bool × Bool × ℕ)) (ms₁ ms₂ : List AccTerm),
    σ = .cat (segSel F ms₁) (segSel (dualSegs F) ms₂) ∧ ms₁.length = F.length ∧ ms₂.length = F.length ∧
    F.length ≤ n ∧ (∀ s ∈ F, ∃ t, P.node s.1 = .letter t) ∧
    ∀ leaf fr : ℕ → R.Perms, ms₂.map (AccTerm.eval leaf fr) = (ms₁.map (AccTerm.eval leaf fr)).reverse

/-! ## The members of the two halves -/

/-- The tables of a recipe carry the members of their sources at each of its coupons. -/
theorem tablesSrc_coupon {NT : NodeTables R.signature} {src : ℕ → ℕ → ℕ → ℕ → Option ℕ} {ra : ℕ → ℕ}
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {mem : ℕ × Bool × Bool × ℕ → AccTerm} :
    ∀ r : Recipe, ReplayDeco.TablesSrc R NT src ra segs mem r → ∀ c ∈ recipeTriples r,
      ReplayDeco.TablesSrc R NT src ra segs mem (.coupon c.1 c.2.1 c.2.2)
  | .coupon l s t, h, c, hc => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact h
  | .identity _, _, c, hc => by simp [recipeTriples] at hc
  | .cup _, _, c, hc => by simp [recipeTriples] at hc
  | .cap _, _, c, hc => by simp [recipeTriples] at hc
  | .comp f g, h, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact tablesSrc_coupon f h.1 c hc
      · exact tablesSrc_coupon g h.2 c hc
  | .tensor f g, h, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact tablesSrc_coupon f h.1 c hc
      · exact tablesSrc_coupon g h.2 c hc

/-- **The two halves of an island strip agree in reverse order** (Lemmas 14.34 and 14.37): when
the target segments are a far word, the source and the dual of the far word, and the table sends every output segment
`j < |F|` to the output segment `m - 1 - j`, the members of the last `|F|` output segments are those of the first `|F|`
in reverse order, at every assignment. -/
theorem mirror_of_tablesSrc {NT : NodeTables R.signature} {src : ℕ → ℕ → ℕ → ℕ → Option ℕ} {ra : ℕ → ℕ}
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {mem : ℕ × Bool × Bool × ℕ → AccTerm} {l a b : ℕ}
    (ht : ReplayDeco.TablesSrc R NT src ra segs mem (.coupon l a b)) (hl : NT.listOne l = true)
    {σs : List (ℕ × Bool × Bool × ℕ)} (hT : segs (ra b) = σs ++ (segs (ra a) ++ dualSegs σs))
    (hs : ∀ j < σs.length, src l (ra a) (ra b) j =
      some ((segs (ra a)).length + ((segs (ra b)).length - 1 - j)))
    {G : Type} [Group G] (leaf fr : ℕ → G) :
    (((segs (ra b)).map mem).drop (σs.length + (segs (ra a)).length)).map (AccTerm.eval leaf fr) =
      ((((segs (ra b)).map mem).take σs.length).map (AccTerm.eval leaf fr)).reverse := by
  have hm : (segs (ra b)).length = σs.length + (segs (ra a)).length + σs.length := by
    rw [hT]
    simp [dualSegs]
    omega
  apply List.ext_getElem
  · simp only [List.length_map, List.length_drop, List.length_reverse, List.length_take, hm]
    omega
  · intro i h1 h2
    simp only [List.length_map, List.length_drop, hm] at h1
    have hj : σs.length - 1 - i < (segs (ra b)).length := by omega
    have key := ht hl (σs.length - 1 - i) hj _ (hs (σs.length - 1 - i) (by omega)) leaf fr
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_right (by omega)] at key
    rw [List.getElem_map, List.getElem_reverse, List.getElem_map, List.getElem_drop, List.getElem_map,
      List.getElem_take, List.getElem_map]
    simp only [List.length_map, List.length_take]
    have e1 : (segs (ra a)).length + ((segs (ra b)).length - 1 - (σs.length - 1 - i)) - (segs (ra a)).length =
        σs.length + (segs (ra a)).length + i := by omega
    have e2 : min σs.length (segs (ra b)).length - 1 - i = σs.length - 1 - i := by omega
    simp only [e1] at key
    simp only [e2]
    exact key.symm

/-! ## The strip entries of the nodes -/

section Compiled

variable (isStrip : ℕ → Bool) (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm)
  (cw cv : ℕ → List AccTerm) (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool)

/-- **A strip entry of a compiled recipe is a strip of list `1` of the recipe**, read at the key of its table value,
when the creators are those of the recipe (`CreatorsAt`): the property `Q` of the table value is needed at the members
of the target segments only. -/
theorem stripAt_recipeC_at {Q : ℕ × Bool → DecoSel R AccTerm → Prop} : ∀ (r : Recipe) (offW offV : ℕ)
    (ms : List AccTerm), CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true → isStrip c.1 = true → ∀ ms', ∃ σ,
      tabV c.1 (ra c.2.1) (ra c.2.2) ms' ((segs (ra c.2.2)).map mem) = some σ ∧ Q (ra c.2.2, false) σ) →
    ∀ (off l : ℕ) (s t : ℕ × Bool), StripAt isStrip (recipeC NT ws ra cutsAt r) off l s t →
      ∃ σ, (passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms).lookup (offW + off) = some σ ∧ Q t σ
  | .coupon l0 s0 t0, offW, offV, ms, hcr, h, off, l, s, t, hs => by
      have hlt := stripAt_lt isStrip _ off l s t hs
      cases hL : NT.listOne l0
      · exact absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_couponExpr_of_not NT ws hL) off l s t)
      · obtain ⟨hle, ht⟩ := stripAt_couponExpr_listOne isStrip hL (show StripAt isStrip
          (couponExpr NT ws l0 (ra s0) (ra t0)) off l s t from hs)
        obtain ⟨hoff, -, -, rfl, hst⟩ := ht
        obtain rfl : off = inWords NT ws l0 (ra s0) (ra t0) := by omega
        obtain ⟨σ, hσ, hq⟩ := h _ List.mem_cons_self hL hst ms
        have hcw : cw (offW + inWords NT ws l0 (ra s0) (ra t0)) = (segs (ra t0)).map mem := by
          rw [hcr.1 _ (by omega) (by omega)]
          simp [cwAt, hL]
        have hσ' : tabV l0 (ra s0) (ra t0) ms (cw (offW + inWords NT ws l0 (ra s0) (ra t0))) = some σ := by
          rw [hcw]; exact hσ
        exact ⟨σ, by simp [passTurns, hL, hσ'], hq⟩
  | .identity _, _, _, _, _, _, _, _, _, _, hs => hs.elim
  | .cup _, _, _, _, _, _, _, _, _, _, hs => hs.elim
  | .cap _, _, _, _, _, _, off, l, s, t, hs =>
      absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_cutCap _ _ _) off l s t)
  | .comp f g, offW, offV, ms, hcr, h, off, l, s, t, hs => by
      obtain ⟨hcf, hcg⟩ := creatorsAt_comp hcr
      have hf : ∀ c ∈ recipeTriples f, _ := fun c hc => h c (List.mem_append_left _ hc)
      have hg : ∀ c ∈ recipeTriples g, _ := fun c hc => h c (List.mem_append_right _ hc)
      rcases hs with hs | ⟨hle, hs⟩
      · obtain ⟨σ, hσ, hq⟩ := stripAt_recipeC_at f offW offV ms hcf hf off l s t hs
        refine ⟨σ, ?_, hq⟩
        simp only [passTurns, List.lookup_append, hσ, Option.some_or]
      · have hle' : wordCount (recipeC NT ws ra cutsAt f) ≤ off := hle
        obtain ⟨σ, hσ, hq⟩ := stripAt_recipeC_at g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW offV ms) hcg hg
          (off - wordCount (recipeC NT ws ra cutsAt f)) l s t hs
        refine ⟨σ, ?_, hq⟩
        rw [show offW + wordCount (recipeC NT ws ra cutsAt f) +
            (off - wordCount (recipeC NT ws ra cutsAt f)) = offW + off by
          omega] at hσ
        have hnone : (passTurns NT ws ra cutsAt segs cw cv tabV rail f offW offV ms).lookup (offW + off) =
            none :=
          lookup_eq_none_of_keys
            (fun e he => (passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f offW offV ms e he).2)
            (by omega)
        simp only [passTurns, List.lookup_append, hnone, hσ, Option.none_or]
  | .tensor f g, offW, offV, ms, hcr, h, off, l, s, t, hs => by
      obtain ⟨hcf, hcg⟩ := creatorsAt_tensor hcr
      have hf : ∀ c ∈ recipeTriples f, _ := fun c hc => h c (List.mem_append_left _ hc)
      have hg : ∀ c ∈ recipeTriples g, _ := fun c hc => h c (List.mem_append_right _ hc)
      rcases hs with hs | ⟨hle, hs⟩
      · obtain ⟨σ, hσ, hq⟩ := stripAt_recipeC_at f offW offV (armIn NT ws ra cutsAt segs f g offV ms) hcf hf off
          l s t hs
        refine ⟨σ, ?_, hq⟩
        simp only [passTurns, List.lookup_append, hσ, Option.some_or]
      · have hle' : wordCount (recipeC NT ws ra cutsAt f) ≤ off := hle
        obtain ⟨σ, hσ, hq⟩ := stripAt_recipeC_at g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length) hcg hg
          (off - wordCount (recipeC NT ws ra cutsAt f)) l s t hs
        refine ⟨σ, ?_, hq⟩
        rw [show offW + wordCount (recipeC NT ws ra cutsAt f) +
            (off - wordCount (recipeC NT ws ra cutsAt f)) = offW + off by
          omega] at hσ
        have hnone : (passTurns NT ws ra cutsAt segs cw cv tabV rail f offW offV
            (armIn NT ws ra cutsAt segs f g offV ms)).lookup (offW + off) = none :=
          lookup_eq_none_of_keys
            (fun e he => (passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f offW offV _ e he).2)
            (by omega)
        simp only [passTurns, List.lookup_append, hnone, hσ, Option.none_or]

end Compiled

/-! ## The strips of the decorated replay -/

section Deco

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (stripL : ℕ → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The strip value of an island strip of the decorated replay has the mirror shape** (Lemma 14.37), at the
members of its target segments: the target segments are the far word, the source and its dual (`StripNode`), the far
segments are letter nodes, and the table sends every far output segment `j` to the output segment `m - 1 - j`. -/
theorem stripMirror_stripLetterVal (p : MacroState) (v : MacroVertex) (l a b : ℕ) (msIn : List AccTerm)
    (mem : ℕ × Bool × Bool × ℕ → AccTerm)
    (ht : ReplayDeco.TablesSrc R NT tableSrc (Dd.raOf p) (Dd.segsAt p) mem (.coupon l a b))
    (hl : NT.listOne l = true) {σs : List (ℕ × Bool × Bool × ℕ)}
    (hT : Dd.segsAt p (Dd.raOf p b) = σs ++ (Dd.segsAt p (Dd.raOf p a) ++ dualSegs σs))
    (hs : ∀ j < σs.length, tableSrc l (Dd.raOf p a) (Dd.raOf p b) j =
      some ((Dd.segsAt p (Dd.raOf p a)).length + ((Dd.segsAt p (Dd.raOf p b)).length - 1 - j)))
    (hletter : ∀ s ∈ Dd.segsAt p (Dd.raOf p b), ∃ t, (Dd.prog p).node s.1 = .letter t) :
    ∃ σ, stripLetterVal (R := R) Dd.segsAt p v l (Dd.raOf p a) (Dd.raOf p b) msIn
        ((Dd.segsAt p (Dd.raOf p b)).map mem) = some σ ∧
      StripMirror (Dd.prog p) (Dd.segsAt p (Dd.raOf p b)).length σ := by
  have hm : (Dd.segsAt p (Dd.raOf p b)).length =
      σs.length + (Dd.segsAt p (Dd.raOf p a)).length + σs.length := by
    rw [hT]
    simp [dualSegs]
    omega
  have hhalf : ((Dd.segsAt p (Dd.raOf p b)).length - (Dd.segsAt p (Dd.raOf p a)).length) / 2 = σs.length := by
    omega
  have htake : (Dd.segsAt p (Dd.raOf p b)).take σs.length = σs := by
    rw [hT, List.take_left' rfl]
  unfold stripLetterVal
  refine ⟨_, rfl, ?_⟩
  rw [hhalf, htake]
  refine ⟨σs, ((Dd.segsAt p (Dd.raOf p b)).map mem).take σs.length,
    ((Dd.segsAt p (Dd.raOf p b)).map mem).drop (σs.length + (Dd.segsAt p (Dd.raOf p a)).length),
    rfl, ?_, ?_, by omega, fun s hs' => hletter s ?_, fun leaf fr => ?_⟩
  · simp only [List.length_take, List.length_map, hm]
    omega
  · simp only [List.length_drop, List.length_map, hm]
    omega
  · rw [hT]
    exact List.mem_append_left _ hs'
  · exact mirror_of_tablesSrc ht hl hT hs leaf fr

/-- **The keys and the strip entries of the nodes of the decorated replay read their values in the mirror shape**
(Lemmas 14.34 and 14.37): when the coupon nodes are occurrences, the island strips are tables of list `1` of strip
kind, and at every island strip of an owner recipe the target segments are the far word, the source and its dual, the
target segments are letter nodes, the tables carry the members of their sources and the table sources of the strips
send every far output segment `j` to the output segment `m - 1 - j`. -/
theorem stripsOK_nodes_mirror (p : MacroState)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false)
    (hsl : ∀ l, stripL l = true → NT.listOne l = true ∧ l ≠ transportLabel ∧ ∃ s, coreOf l = some (.sl s))
    (htable : Dd.DecoTable R NT tableSrc p) (hstrips : Dd.StripNode stripL p)
    (hletter : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, stripL c.1 = true →
      ∀ s ∈ Dd.segsAt p (Dd.raOf p c.2.2), ∃ t, (Dd.prog p).node s.1 = .letter t)
    (hsrc : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, stripL c.1 = true →
      ∀ j < ((Dd.segsAt p (Dd.raOf p c.2.2)).length - (Dd.segsAt p (Dd.raOf p c.2.1)).length) / 2,
        tableSrc c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j =
          some ((Dd.segsAt p (Dd.raOf p c.2.1)).length + ((Dd.segsAt p (Dd.raOf p c.2.2)).length - 1 - j))) :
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
      StripsOK stripL (fun t σ => StripMirror (Dd.prog p) (Dd.segsAt p t.1).length σ)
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
      · have hstripc : ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true → stripL c.1 = true → ∀ ms', ∃ σ,
            routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p
              (.inr recipe, row) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) ms'
              ((Dd.segsAt p (Dd.raOf p c.2.2)).map (Dd.memOf p (.inr recipe, row))) = some σ ∧
            StripMirror (Dd.prog p) (Dd.segsAt p (Dd.raOf p c.2.2, false).1).length σ := by
          intro c hc hL hS ms'
          obtain ⟨-, hne, s0, hk⟩ := hsl c.1 hS
          rw [routeTabVOf_sl hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf _ p _ hne hk]
          obtain ⟨σs, hT⟩ := hstrips _ hv recipe rfl c hc hS
          have hm : (Dd.segsAt p (Dd.raOf p c.2.2)).length =
              σs.length + (Dd.segsAt p (Dd.raOf p c.2.1)).length + σs.length := by
            rw [hT]
            simp [dualSegs]
            omega
          exact stripMirror_stripLetterVal NT Dd tableSrc p _ c.1 c.2.1 c.2.2 ms' _
            (tablesSrc_coupon recipe (htable _ hv recipe rfl) c hc) hL hT
            (fun j hj => hsrc _ hv recipe rfl c hc hS j (by omega)) (hletter _ hv recipe rfl c hc hS)
        obtain ⟨σ, hσ, hq⟩ := stripAt_recipeC_at stripL NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p)
          (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p (.inr recipe, row))
          (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr recipe, row))
          (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (.inr recipe, row))
          (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p
            (.inr recipe, row)) rail
          (Q := fun t σ => StripMirror (Dd.prog p) (Dd.segsAt p t.1).length σ) recipe 0 0 []
          (creatorsAt_self NT _ _ _ _ _ recipe) hstripc off l' s t (stripAt_withReads stripL _ _ _ _ _ _ _ hs)
        exact ⟨σ, by rw [Nat.zero_add] at hσ; exact hσ, hq⟩

end Deco

end SymPlGH.Record.Direct
