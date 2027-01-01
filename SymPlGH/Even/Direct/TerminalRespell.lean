module

public import SymPlGH.Even.Direct.TerminalAssembly
public import SymPlGH.Even.Direct.Replay.ReplayRespellTyped

/-!
# The facts of the respelled terminal state

Lemma 14.34 (every owner occurrence reads its own copies of the words of its recipe).

The respelled state of a terminal state (`respellState`) has the facts the terminal segments read (`SegFacts`): its
owners read their own addresses, each owner recipe is typed by the labels of its ports and on the words at its ports,
its tables continue their letters, the drawing is well formed and the replay of its starts reproduces its ribbons
(`segFacts_respell`). Every coupon of a respelled recipe is a coupon of the recipe it copies, on copies of its words
(`respell_triple`), so the tables keep their shapes (`tableShapes_respell`) and the coupons their facts
(`couponFacts_respell`), and the terminal datum of the respelled state holds the laws of the recipe data
(`datumLaws_respell`, `recipeDatumExists_respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Respell

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The facts of the terminal segments at the respelled terminal state** (Lemma 14.34): from the label typing and the
word typing of the owners of the terminal state, and its tables continuing their letters. -/
theorem segFacts_respell {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {p : MacroState}
    (hT : TerminalState T p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (hlabels : OwnerLabels listOne tsrc p)
    (htyped : p.1.OwnersTyped)
    (hcont : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesContinue p.1.1 listOne tsrc) :
    SegFacts listOne tsrc (respellState p) := by
  have wf := hT.wellFormed
  have hT' := respellState_terminal T p hT hprobes
  obtain ⟨lab, hlab⟩ := respellState_ownerLabels listOne tsrc p wf.recipes hlabels
  exact
    { nodup := respellState_addresses_nodup p wf.recipes
      labels := fun v hv r hr => ⟨lab, hlab v hv r hr⟩
      words := respellState_ownersTyped p wf.recipes wf.addresses htyped
      tables := respellState_tablesContinue listOne tsrc wf.recipes hcont
      wf := hT'.wellFormed
      history := hT'.history }

end Respell

/-- **A respelled recipe has the coupons of its recipe**, with their labels and copies of their words. -/
theorem Expr.RespellRel.triples_copy {ws ws' : WordProgram} : ∀ (r r' : SymPlGH.Record.Direct.Expr),
    Expr.RespellRel ws ws' r r' → ∀ c' ∈ recipeTriples r', ∃ c ∈ recipeTriples r, c'.1 = c.1 ∧
      CopyRel ws ws' c.2.1 c'.2.1 ∧ CopyRel ws ws' c.2.2 c'.2.2
  | .coupon l s t, r', h, c', hc' => by
      cases r' <;> try exact h.elim
      simp only [recipeTriples, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨rfl, hs, ht⟩ := h
      exact ⟨(l, s, t), by simp [recipeTriples], rfl, hs, ht⟩
  | .identity _, r', h, c', hc' => by
      cases r' <;> try exact h.elim
      simp [recipeTriples] at hc'
  | .cup _, r', h, c', hc' => by
      cases r' <;> try exact h.elim
      simp [recipeTriples] at hc'
  | .cap _, r', h, c', hc' => by
      cases r' <;> try exact h.elim
      simp [recipeTriples] at hc'
  | .comp f g, r', h, c', hc' => by
      cases r' <;> try exact h.elim
      rename_i f' g'
      rcases List.mem_append.mp hc' with hc' | hc'
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.triples_copy f f' h.1 c' hc'
        exact ⟨c, List.mem_append_left _ hc, e⟩
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.triples_copy g g' h.2 c' hc'
        exact ⟨c, List.mem_append_right _ hc, e⟩
  | .tensor f g, r', h, c', hc' => by
      cases r' <;> try exact h.elim
      rename_i f' g'
      rcases List.mem_append.mp hc' with hc' | hc'
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.triples_copy f f' h.1 c' hc'
        exact ⟨c, List.mem_append_left _ hc, e⟩
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.triples_copy g g' h.2 c' hc'
        exact ⟨c, List.mem_append_right _ hc, e⟩

/-- **Every coupon of an owner of the respelled state is a coupon of an owner of the state**, with its label and copies
of its words, within the words of the two states. -/
theorem respell_triple {p : MacroState}
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length)
    {v' : MacroVertex} (hv' : v' ∈ (respellState p).1.2.2) {r' : SymPlGH.Record.Direct.Expr} (hr' : v'.1 = .inr r')
    {c' : ℕ × ℕ × ℕ} (hc' : c' ∈ recipeTriples r') :
    ∃ v ∈ p.1.2.2, ∃ r, v.1 = .inr r ∧ ∃ c ∈ recipeTriples r, c'.1 = c.1 ∧
      CopyRel p.1.1 (respellState p).1.1 c.2.1 c'.2.1 ∧ CopyRel p.1.1 (respellState p).1.1 c.2.2 c'.2.2 ∧
      c.2.2 < p.1.1.length ∧ c'.2.2 < (respellState p).1.1.length := by
  obtain ⟨v, hv, -, hrel⟩ := exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  rcases hrel with ⟨l, hl, rfl⟩ | ⟨r, r'', hr, hr'', hR, hW⟩
  · rw [hr'] at hl
    cases hl
  · rw [hr'] at hr''
    cases hr''
    obtain ⟨c, hc, e1, e2, e3⟩ := Expr.RespellRel.triples_copy r r' hR c' hc'
    refine ⟨v, hv, r, hr, c, hc, e1, e2, e3, ?_, ?_⟩
    · exact addresses_lt _ r (hwf v hv r hr) _ (recipeTriples_addresses r c hc).2
    · exact addresses_lt _ r' hW _ (recipeTriples_addresses r' c' hc').2

/-- **The tables of the shaped kinds at the respelled state** (Lemmas 14.13 and 14.37), from the shapes of
the tables of list `1` of the state and the list-`1` status of the transports, the island strips and the enlarged
leaves. -/
theorem tableShapes_respell {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (types : ℕ → List (Word × Word))
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {transportLabel : ℕ} {tr : Letter → ℕ → ℕ}
    {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop} {cur : ℕ → Prop} {stripL : ℕ → Bool}
    {p : MacroState} (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length)
    (hshaped : p.ListOneShaped T transportLabel tr rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    (htsrc : tsrc = letterSrcAt transportLabel (routeCoreOf T T.islandLabel))
    (htrL : listOne transportLabel = true)
    (hstripL : ∀ l, stripL l = true → listOne l = true ∧ l ≠ transportLabel ∧
      ∃ s, routeCoreOf T T.islandLabel l = some (.sl s))
    (hleafL : ∀ l b, routeCoreOf T T.islandLabel l = some (.dl b) → listOne l = true ∧ l ≠ transportLabel) :
    TableShapes listOne tsrc transportLabel (routeCoreOf T T.islandLabel) stripL (respellState p) where
  tsrcEq := htsrc
  transport := by
    intro v' hv' r' hr' c' hc' hl
    obtain ⟨v, hv, r, hr, c, hc, e1, e2, e3, -, -⟩ := respell_triple hwf hv' hr' hc'
    rw [e2.word, e3.word]
    rw [e1] at hl ⊢
    obtain ⟨htr, -, -, -⟩ := hshaped v hv r hr c hc
    obtain ⟨X, M, -, -, hs, ht⟩ := htr hl
    rw [hs, ht, hl]
    exact ⟨htrL, by simp, by simp⟩
  strip := by
    intro v' hv' r' hr' c' hc' hs'
    obtain ⟨v, hv, r, hr, c, hc, e1, e2, e3, -, -⟩ := respell_triple hwf hv' hr' hc'
    obtain ⟨h1, h2, s, hk⟩ := hstripL c'.1 hs'
    refine ⟨h1, h2, ⟨s, hk⟩, ?_⟩
    rw [e2.word, e3.word]
    rw [e1] at hk
    obtain ⟨-, -, -, hisl, -⟩ := hshaped v hv r hr c hc
    obtain ⟨s', hs''⟩ := mem_islandLabels_of_routeCoreOf T hk
    obtain ⟨Y, -, hY⟩ := coreShapeAt_of_coreShapeOf hnd hk (hisl s' hs'')
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj hY
    rw [hw1, hw2]
    refine ⟨Y.length, ?_⟩
    simp [IslandShape.source, IslandShape.target, WordNode.dualWord, enlargedLegWord]
    omega
  leaf := by
    intro v' hv' r' hr' c' hc' b hk
    obtain ⟨v, hv, r, hr, c, hc, e1, e2, e3, -, -⟩ := respell_triple hwf hv' hr' hc'
    obtain ⟨h1, h2⟩ := hleafL c'.1 b hk
    refine ⟨h1, h2, ?_⟩
    rw [e2.word, e3.word]
    rw [e1] at hk
    obtain ⟨-, -, -, hisl, -⟩ := hshaped v hv r hr c hc
    obtain ⟨s', hs''⟩ := mem_islandLabels_of_routeCoreOf T hk
    obtain ⟨Z, -, hZ⟩ := coreShapeAt_of_coreShapeOf hnd hk (hisl s' hs'')
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj hZ
    rw [hw1, hw2]
    simp [IslandShape.source, IslandShape.target]

/-- **The coupons of the owners of the respelled state** (Lemma 14.34) are those of the state: the same
labels on copies of the same words. -/
theorem couponFacts_respell {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (listOne : ℕ → Bool) (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
    (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} {p : MacroState}
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length)
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) :
    CouponFacts listOne X NT carries transportLabel coreOf chartL (respellState p) where
  listOneEq := hC.listOneEq
  fresh := hC.fresh
  inFlagsEq := hC.inFlagsEq
  occ := by
    intro v' hv' r' hr' c' hc' hl
    obtain ⟨v, hv, r, hr, c, hc, e1, e2, e3, -, -⟩ := respell_triple hwf hv' hr' hc'
    rw [e2.word, e3.word, e1]
    rw [e1] at hl
    exact hC.occ v hv r hr c hc hl
  heads := by
    intro v' hv' r' hr' c' hc' hl hh
    obtain ⟨v, hv, r, hr, c, hc, e1, e2, e3, hlt, hlt'⟩ := respell_triple hwf hv' hr' hc'
    rw [e1] at hl hh
    obtain ⟨hne, c₀, rest, hsp, hlen⟩ := hC.heads v hv r hr c hc hl hh
    refine ⟨by rw [e3.word]; exact hne, ?_⟩
    have hcopy := spinePieces_copyRel e3 hlt hlt'
    rw [hsp] at hcopy
    obtain ⟨c₀', rest', h0, -, hsp'⟩ := List.forall₂_cons_left_iff.mp hcopy
    exact ⟨c₀', rest', hsp', by rw [h0.word]; exact hlen⟩
  lasts := by
    intro v' hv' r' hr' c' hc' hl
    obtain ⟨v, hv, r, hr, c, hc, e1, e2, -, -, -⟩ := respell_triple hwf hv' hr' hc'
    rw [e1] at hl
    obtain ⟨init, c₀, hsp, hlen⟩ := hC.lasts v hv r hr c hc hl
    exact lastPiece_copyRel e2 (addresses_lt _ r (hwf v hv r hr) _ (recipeTriples_addresses r c hc).1) hsp hlen

/-- **The terminal datum of the respelled terminal state holds the laws of the recipe data** (`DatumLaws`, Lemma 14.34:
every owner recipe is typed by its segments, from the empty word to its ports), from the facts of the terminal state:
its label and word typings of the owners, the shapes of its tables of list `1`, its tables continuing every letter at
most once, its label components and its coupons; the tables given. -/
theorem datumLaws_respell {K : Type} [Field K] [StarRing K] (T : ReplayTable K)
    (types : ℕ → List (Word × Word)) {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool)
    (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (listOne : ℕ → Bool) (rail : Letter → Bool) {transportLabel : ℕ}
    {tr : Letter → ℕ → ℕ} {railS : Letter → Bool} {stripShape : Bool → Word → Word → Prop} {cur : ℕ → Prop}
    {stripL chartL : ℕ → Bool} {p : MacroState}
    (hT : TerminalState T p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (hlabels : OwnerLabels listOne (letterSrcAt transportLabel (routeCoreOf T T.islandLabel)) p)
    (htyped : p.1.OwnersTyped)
    (hshaped : p.ListOneShaped T transportLabel tr railS stripShape (coreShapeOf T types T.islandLabel) cur)
    (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      r.TablesOnce p.1.1 listOne (letterSrcAt transportLabel (routeCoreOf T T.islandLabel)))
    (hLC : LabelComponents T listOne (letterSrcAt transportLabel (routeCoreOf T T.islandLabel)) p)
    (hnodup : (nodeStartPlaces T listOne (letterSrcAt transportLabel (routeCoreOf T T.islandLabel)) p).Nodup)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hkinds : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ¬ (l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true))
    (hC : CouponFacts listOne X NT carries transportLabel (routeCoreOf T T.islandLabel) chartL p)
    (htrL : listOne transportLabel = true)
    (hstripL : ∀ l, stripL l = true → listOne l = true ∧ l ≠ transportLabel ∧
      ∃ s, routeCoreOf T T.islandLabel l = some (.sl s))
    (hleafL : ∀ l b, routeCoreOf T T.islandLabel l = some (.dl b) → listOne l = true ∧ l ≠ transportLabel)
    (htab : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, listOne c.1 = true →
      ∀ j < ((respellState p).1.1.word c.2.2).length,
        tableSrc c.1 ((chainSkeleton (respellState p)).2 c.2.1) ((chainSkeleton (respellState p)).2 c.2.2) j =
          letterSrcAt transportLabel (routeCoreOf T T.islandLabel) c.1 ((respellState p).1.1.word c.2.1).length
            ((respellState p).1.1.word c.2.2).length j)
    (hraildual : ∀ a, rail (dualLetter a) = rail a) :
    DatumLaws X NT carries tableSrc stripL transportLabel (routeCoreOf T T.islandLabel) rail
      (terminalDatum listOne (letterSrcAt transportLabel (routeCoreOf T T.islandLabel)) rail NT (respellState p))
      (respellState p) := by
  have wf := hT.wellFormed
  have hT' := respellState_terminal T p hT hprobes
  have hF := segFacts_respell listOne _ T hT hprobes hlabels htyped
    (tablesContinue_of_shaped T types listOne hshaped hnd)
  have hkinds' : ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l →
      ¬ (l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true) := by
    intro v' hv' l hl
    obtain ⟨v, hv, -, hrel⟩ := exists_rel_of_mem_right (respellState_nodes p wf.recipes) v' hv'
    rcases hrel with ⟨l', hl', rfl⟩ | ⟨r, r', hr, hr', -, -⟩
    · exact hkinds _ hv l hl
    · rw [hr'] at hl
      cases hl
  exact datumLaws_terminal hF T X carries tableSrc (couponFacts_respell listOne X NT carries wf.recipes hC)
    (tableShapes_respell T types listOne _ wf.recipes hshaped hnd rfl htrL hstripL hleafL) hC.listOneEq htab
    (respellState_tablesRange _ wf.recipes (tablesRange_of_shaped T types hshaped hnd))
    (respellState_tablesOnce listOne _ p wf.recipes hOnce)
    (by rw [respellState_ports p wf.recipes]; exact hports)
    (respellState_labelComponents T listOne _ p wf hLC)
    (by rw [respellState_nodeStartPlaces T listOne _ p wf]; exact hnodup) hkinds' hT'
    (fun r hr => oldPlace_terminal T hT' r (labelStarts_mem hr)) rfl hraildual

end SymPlGH.Record.Direct
