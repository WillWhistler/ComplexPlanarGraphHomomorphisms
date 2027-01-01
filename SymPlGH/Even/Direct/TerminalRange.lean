module

public import SymPlGH.Even.Direct.TerminalTables

/-!
# The sources of the tables of the route lie in their words

Lemmas 14.13 and 14.37 (the unit and the split of the enlarged COPY
continue the rails, an enlarged strip continues its leg and bends its far word, an enlarged leaf continues its source
word).

With the table sources of the route on letters (`letterSrcAt`), the source of every continued output of a table of a
shaped state is a place of its words, an input or an output (`TableRange`): a transport continues its travelling word
from the input before, the unit and the strip read places of their own words, the split reads its target of six
letters, and the leaf reads its source of two letters more than its target (`tablesRange_of_shaped`). So every table
continues every letter at most once (`tablesOnce_of_shaped`, from the tables of the kinds `tableOnce_letterSrcAt_*`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The sources of a table lie in its words**, with the letter sources `src`, between its source word `u` and its
target word `v`. -/
def TableRange (src : ℕ → ℕ → ℕ → ℕ → Option ℕ) (l : ℕ) (u v : Word) : Prop :=
  ∀ j < v.length, ∀ i, src l u.length v.length j = some i → i < u.length + v.length

section Kinds

variable {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}

/-- A table without letter sources has its range. -/
theorem tableRange_none {l : ℕ} {u v : Word} (h : ∀ n m j, letterSrcAt transportLabel coreOf l n m j = none) :
    TableRange (letterSrcAt transportLabel coreOf) l u v := by
  intro j _ i hsrc
  rw [h] at hsrc
  exact absurd hsrc (by simp)

/-- A transport continues its outputs from the inputs before. -/
theorem tableRange_transport {l : ℕ} (hl : l = transportLabel) (u v : Word) :
    TableRange (letterSrcAt transportLabel coreOf) l u v := by
  intro j hj i hsrc
  simp only [letterSrcAt, hl, ↓reduceIte, tableSrcAt] at hsrc
  split_ifs at hsrc with h0
  obtain rfl := Option.some.inj hsrc
  omega

/-- The unit of the enlarged COPY reads its first two places. -/
theorem tableRange_cu {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.cu s)) (u v : Word) :
    TableRange (letterSrcAt transportLabel coreOf) l u v := by
  intro j hj i hsrc
  rw [letterSrcAt_of_ne_sl (by intro s'; rw [hc]; simp)] at hsrc
  simp only [tableSrcAt, hl, ↓reduceIte, hc] at hsrc
  match j, hsrc with
  | 0, h => obtain rfl := Option.some.inj h; omega
  | 2, h => obtain rfl := Option.some.inj h; omega
  | 1, h => simp [cuSrc] at h
  | j + 3, h => simp [cuSrc] at h

/-- The split of an enlarged leg reads places of its words, its target of six letters. -/
theorem tableRange_dp {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.dp s)) (a : ℕ) :
    TableRange (letterSrcAt transportLabel coreOf) l (IslandShape.dp a).source (IslandShape.dp a).target := by
  intro j hj i hsrc
  rw [letterSrcAt_of_ne_sl (by intro s'; rw [hc]; simp)] at hsrc
  simp only [tableSrcAt, hl, ↓reduceIte, hc] at hsrc
  have hj6 : j < 6 := by simpa [IslandShape.target, enlargedLegWord] using hj
  have ht6 : (IslandShape.dp a).target.length = 6 := by simp [IslandShape.target, enlargedLegWord]
  rw [ht6]
  interval_cases j <;> simp [dpSrc] at hsrc <;> omega

/-- An enlarged strip continues its leg and bends its far word. -/
theorem tableRange_sl {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.sl s)) (u v : Word) :
    TableRange (letterSrcAt transportLabel coreOf) l u v := by
  intro j hj i hsrc
  rw [letterSrcAt_sl hl hc] at hsrc
  simp only [slLetterSrc] at hsrc
  split_ifs at hsrc <;> obtain rfl := Option.some.inj hsrc <;> omega

/-- An enlarged leaf continues its source word, two letters longer than its target. -/
theorem tableRange_dl {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.dl s)) (a : ℕ)
    (Z : Word) :
    TableRange (letterSrcAt transportLabel coreOf) l (IslandShape.dl a Z).source (IslandShape.dl a Z).target := by
  intro j hj i hsrc
  rw [letterSrcAt_of_ne_sl (by intro s'; rw [hc]; simp)] at hsrc
  simp only [tableSrcAt, hl, ↓reduceIte, hc, Option.some.injEq] at hsrc
  subst hsrc
  simp only [IslandShape.source, IslandShape.target] at hj ⊢
  simp
  omega

end Kinds

/-- **A recipe whose coupons of list `1` continue every letter at most once has its tables once.** -/
theorem Expr.tablesOnce_of_triples {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} :
    ∀ r : SymPlGH.Record.Direct.Expr, (∀ c ∈ recipeTriples r, listOne c.1 = true →
      Expr.TableOnce tsrc c.1 (ws.word c.2.1).length (ws.word c.2.2).length) → r.TablesOnce ws listOne tsrc
  | .coupon l s t, h => fun hl => h (l, s, t) (by simp [recipeTriples]) hl
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp f g, h => ⟨Expr.tablesOnce_of_triples f fun c hc => h c (List.mem_append_left _ hc),
      Expr.tablesOnce_of_triples g fun c hc => h c (List.mem_append_right _ hc)⟩
  | .tensor f g, h => ⟨Expr.tablesOnce_of_triples f fun c hc => h c (List.mem_append_left _ hc),
      Expr.tablesOnce_of_triples g fun c hc => h c (List.mem_append_right _ hc)⟩

section Shaped

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (types : ℕ → List (Word × Word))
  {transportLabel : ℕ} {tr : Letter → ℕ → ℕ} {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop}
  {cur : ℕ → Prop}

/-- **The sources of the tables of the owner recipes of a shaped state lie in their words** (Lemmas 14.13 and 14.37),
with the table sources of the route on letters. -/
theorem tablesRange_of_shaped {p : MacroState}
    (hshaped : p.ListOneShaped T transportLabel tr rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      TableRange (letterSrcAt transportLabel (routeCoreOf T T.islandLabel)) c.1 (p.1.1.word c.2.1)
        (p.1.1.word c.2.2) := by
  intro v hv r hr c hc
  obtain ⟨-, -, -, hisl, -⟩ := hshaped v hv r hr c hc
  by_cases hl : c.1 = transportLabel
  · exact tableRange_transport hl _ _
  · cases hk : routeCoreOf T T.islandLabel c.1 with
    | none => exact tableRange_none fun n m j => by simp [letterSrcAt, hl, hk, tableSrcAt]
    | some k =>
        obtain ⟨s, hs⟩ := mem_islandLabels_of_routeCoreOf T hk
        have hsh := coreShapeAt_of_coreShapeOf hnd hk (hisl s hs)
        cases k with
        | cu s' => exact tableRange_cu hl hk _ _
        | dp s' =>
            obtain ⟨h1, h2⟩ := Prod.mk.inj hsh
            rw [h1, h2]
            exact tableRange_dp hl hk _
        | sl s' => exact tableRange_sl hl hk _ _
        | dl s' =>
            obtain ⟨Z, -, hZ⟩ := hsh
            obtain ⟨h1, h2⟩ := Prod.mk.inj hZ
            rw [h1, h2]
            exact tableRange_dl hl hk _ Z
        | cl s' ch => exact tableRange_none fun n m j => by simp [letterSrcAt, hl, hk, tableSrcAt]

/-- **The tables of the owner recipes of a shaped state continue every letter at most once** (Lemma 14.23: the strands
are paths), with the table sources of the route on letters: a transport keeps the length of its word, the unit of the
enlarged COPY reads two letters, the split three, an enlarged strip bends its far word around its leg, an enlarged leaf
reads two letters more than it writes, and every other table starts all its outputs. -/
theorem tablesOnce_of_shaped (listOne : ℕ → Bool) {p : MacroState}
    (hshaped : p.ListOneShaped T transportLabel tr rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      r.TablesOnce p.1.1 listOne (letterSrcAt transportLabel (routeCoreOf T T.islandLabel)) := by
  intro v hv r hr
  refine Expr.tablesOnce_of_triples r fun c hc _ => ?_
  obtain ⟨htr, -, -, hisl, -⟩ := hshaped v hv r hr c hc
  by_cases hl : c.1 = transportLabel
  · obtain ⟨X, M, -, -, hs, ht⟩ := htr hl
    rw [hs, ht, hl]
    have : (X ++ [(M, false)]).length = ((trW tr X M, false) :: X).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    rw [← this]
    exact tableOnce_letterSrcAt_transport _
  · cases hk : routeCoreOf T T.islandLabel c.1 with
    | none => exact tableOnce_letterSrcAt_fresh hl (Or.inl hk) _ _
    | some k =>
        obtain ⟨s, hs⟩ := mem_islandLabels_of_routeCoreOf T hk
        have hsh := coreShapeAt_of_coreShapeOf hnd hk (hisl s hs)
        cases k with
        | cu s' =>
            obtain ⟨h1, -⟩ := Prod.mk.inj hsh
            rw [h1]
            exact tableOnce_letterSrcAt_cu hl hk _
        | dp s' =>
            obtain ⟨h1, -⟩ := Prod.mk.inj hsh
            rw [h1]
            exact tableOnce_letterSrcAt_dp hl hk _
        | sl s' =>
            obtain ⟨Y, -, hY⟩ := hsh
            obtain ⟨h1, h2⟩ := Prod.mk.inj hY
            rw [h1, h2]
            have : (IslandShape.sl (T.L.strand s') Y).target.length =
                (IslandShape.sl (T.L.strand s') Y).source.length + 2 * Y.length := by
              simp only [IslandShape.source, IslandShape.target, enlargedLegWord, List.length_append,
                length_dualWord, List.length_cons, List.length_nil]
              omega
            rw [this]
            exact tableOnce_letterSrcAt_sl hl hk _ _
        | dl s' =>
            obtain ⟨Z, -, hZ⟩ := hsh
            obtain ⟨h1, h2⟩ := Prod.mk.inj hZ
            rw [h1, h2]
            have : (IslandShape.dl (T.L.strand s') Z).source.length =
                (IslandShape.dl (T.L.strand s') Z).target.length + 2 := by
              simp only [IslandShape.source, IslandShape.target, List.length_append, List.length_cons,
                List.length_nil]
              omega
            rw [this]
            exact tableOnce_letterSrcAt_dl hl hk _
        | cl s' ch => exact tableOnce_letterSrcAt_fresh hl (Or.inr ⟨s', ch, hk⟩) _ _

end Shaped

/-! ## The respelled state -/

/-- **A respelled recipe has the coupons of its recipe**, with their labels and the words they read. -/
theorem Expr.RespellRel.triples {ws ws' : WordProgram} : ∀ (r r' : SymPlGH.Record.Direct.Expr),
    Expr.RespellRel ws ws' r r' → ∀ c' ∈ recipeTriples r', ∃ c ∈ recipeTriples r, c'.1 = c.1 ∧
      ws'.word c'.2.1 = ws.word c.2.1 ∧ ws'.word c'.2.2 = ws.word c.2.2
  | .coupon l s t, r', h, c', hc' => by
      cases r' <;> try exact h.elim
      rename_i l' s' t'
      simp only [recipeTriples, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨rfl, hs, ht⟩ := h
      exact ⟨(l, s, t), by simp [recipeTriples], rfl, hs.word, ht.word⟩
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
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.triples f f' h.1 c' hc'
        exact ⟨c, List.mem_append_left _ hc, e⟩
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.triples g g' h.2 c' hc'
        exact ⟨c, List.mem_append_right _ hc, e⟩
  | .tensor f g, r', h, c', hc' => by
      cases r' <;> try exact h.elim
      rename_i f' g'
      rcases List.mem_append.mp hc' with hc' | hc'
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.triples f f' h.1 c' hc'
        exact ⟨c, List.mem_append_left _ hc, e⟩
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.triples g g' h.2 c' hc'
        exact ⟨c, List.mem_append_right _ hc, e⟩

/-- **The sources of the tables of the respelled state lie in their words** when those of the state do. -/
theorem respellState_tablesRange (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {p : MacroState}
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length)
    (h : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      TableRange tsrc c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2)) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      TableRange tsrc c.1 ((respellState p).1.1.word c.2.1) ((respellState p).1.1.word c.2.2) := by
  intro v' hv' r' hr' c' hc'
  obtain ⟨v, hv, -, hrel⟩ := exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  rcases hrel with ⟨l, hl, rfl⟩ | ⟨r, r'', hr, hr'', hR, -⟩
  · rw [hr'] at hl
    cases hl
  · rw [hr'] at hr''
    cases hr''
    obtain ⟨c, hc, e1, e2, e3⟩ := Expr.RespellRel.triples r r' hR c' hc'
    rw [e1, e2, e3]
    exact h v hv r hr c hc

end SymPlGH.Record.Direct
