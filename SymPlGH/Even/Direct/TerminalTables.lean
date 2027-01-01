module

public import SymPlGH.Even.Direct.TerminalStrands
public import SymPlGH.Even.Direct.RouteCore.RouteCoreShape
public import SymPlGH.Even.Direct.Route.RouteListOne
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsTrace
public import SymPlGH.Even.Direct.IslandLabels
public import SymPlGH.Even.Direct.Replay.ReplayRespell

/-!
# The tables of the route continue their letters

Lemma 14.13 (a transport from `X M` to `N' X` continues its travelling word), Lemma 14.37
(the unit and the split of the enlarged COPY continue the rails, an enlarged strip continues
its leg and bends its far word, an enlarged leaf continues its source word) and Lemma 14.23 (a strand carries one
letter).

With the table sources of the route on letters (`letterSrcAt`), every continued output of a table of a shaped state is
the letter of its source: an input, or across a bend the dual of an output (`TableLetters`). A transport keeps its
travelling word; the unit, the split, the strip and the leaf of an island core read their shapes; the other tables
continue no output. So the owner recipes of a shaped state have tables continuing their letters
(`tablesContinue_of_shaped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A table continues its letters** with the letter sources `src`, between its source word `u` and its target word
`v`: a continued output is the letter of its source, an input or, across a bend, the dual of an output. -/
def TableLetters (src : ℕ → ℕ → ℕ → ℕ → Option ℕ) (l : ℕ) (u v : Word) : Prop :=
  ∀ j < v.length, ∀ i, i < u.length + v.length → src l u.length v.length j = some i →
    v.getD j (0, false) = if i < u.length then u.getD i (0, false) else dualLetter (v.getD (i - u.length) (0, false))

/-- **A recipe whose tables continue their letters** continues them at every table. -/
theorem Expr.tablesContinue_of (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) :
    ∀ r : SymPlGH.Record.Direct.Expr, (∀ c ∈ recipeTriples r, listOne c.1 = true →
      TableLetters tsrc c.1 (ws.word c.2.1) (ws.word c.2.2)) → r.TablesContinue ws listOne tsrc
  | .coupon l s t, h => fun hl j hj i hi hsrc => h (l, s, t) (by simp [recipeTriples]) hl j hj i hi hsrc
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp f g, h => ⟨Expr.tablesContinue_of ws listOne tsrc f fun c hc => h c (List.mem_append_left _ hc),
      Expr.tablesContinue_of ws listOne tsrc g fun c hc => h c (List.mem_append_right _ hc)⟩
  | .tensor f g, h => ⟨Expr.tablesContinue_of ws listOne tsrc f fun c hc => h c (List.mem_append_left _ hc),
      Expr.tablesContinue_of ws listOne tsrc g fun c hc => h c (List.mem_append_right _ hc)⟩

section Kinds

variable {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}

/-- **A table without a source continues no output.** -/
theorem tableLetters_none {l : ℕ} {u v : Word}
    (h : ∀ n m j, letterSrcAt transportLabel coreOf l n m j = none) :
    TableLetters (letterSrcAt transportLabel coreOf) l u v := by
  intro j _ i _ hsrc
  rw [h] at hsrc
  exact absurd hsrc (by simp)

/-- **A transport continues its travelling word** (Section 14): from `X M` to `N' X`, the output `j + 1` is the input
`j`. -/
theorem tableLetters_transport {l : ℕ} (hl : l = transportLabel) (X : Word) (M N' : Letter) :
    TableLetters (letterSrcAt transportLabel coreOf) l (X ++ [M]) (N' :: X) := by
  intro j hj i hi hsrc
  simp only [letterSrcAt, hl, ↓reduceIte, tableSrcAt] at hsrc
  split_ifs at hsrc with h0
  simp only [Option.some.injEq] at hsrc
  subst hsrc
  have hjX : j - 1 < X.length := by simp at hj; omega
  have hlt : j - 1 < (X ++ [M]).length := by simp; omega
  simp only [hlt, ↓reduceIte]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < X.length by omega)]

/-- **The unit of the enlarged COPY continues its rails** (Lemma 14.37): from `Aᵛ A` to `Aᵛ Aᵛ A`. -/
theorem tableLetters_cu {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.cu s)) (a : ℕ) :
    TableLetters (letterSrcAt transportLabel coreOf) l (IslandShape.cu a).source (IslandShape.cu a).target := by
  intro j hj i hi hsrc
  rw [letterSrcAt_of_ne_sl (by intro s'; rw [hc]; simp)] at hsrc
  simp only [tableSrcAt, hl, ↓reduceIte, hc] at hsrc
  have hj3 : j < 3 := by simpa [IslandShape.target, enlargedLegWord] using hj
  simp only [IslandShape.source, IslandShape.target, enlargedLegWord] at hsrc ⊢
  interval_cases j <;> simp [cuSrc] at hsrc <;> subst hsrc <;> rfl

/-- **The split of an enlarged leg continues its rails** (Lemma 14.37): from `Aᵛ Aᵛ A` to `Aᵛ Aᵛ A Aᵛ Aᵛ A`, the
inner rails bent onto each other. -/
theorem tableLetters_dp {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.dp s)) (a : ℕ) :
    TableLetters (letterSrcAt transportLabel coreOf) l (IslandShape.dp a).source (IslandShape.dp a).target := by
  intro j hj i hi hsrc
  rw [letterSrcAt_of_ne_sl (by intro s'; rw [hc]; simp)] at hsrc
  simp only [tableSrcAt, hl, ↓reduceIte, hc] at hsrc
  have hj6 : j < 6 := by simpa [IslandShape.target, enlargedLegWord] using hj
  simp only [IslandShape.source, IslandShape.target, enlargedLegWord] at hsrc ⊢
  interval_cases j <;> simp [dpSrc] at hsrc <;> subst hsrc <;> rfl

/-- **An enlarged leaf continues its source word** (Lemma 14.37): from `Aᵛ Z A` to `Z`, the output `j` is the input
`j + 1`. -/
theorem tableLetters_dl {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.dl s)) (a : ℕ)
    (Z : Word) :
    TableLetters (letterSrcAt transportLabel coreOf) l (IslandShape.dl a Z).source (IslandShape.dl a Z).target := by
  intro j hj i hi hsrc
  rw [letterSrcAt_of_ne_sl (by intro s'; rw [hc]; simp)] at hsrc
  simp only [tableSrcAt, hl, ↓reduceIte, hc, Option.some.injEq] at hsrc
  subst hsrc
  simp only [IslandShape.source, IslandShape.target] at hj ⊢
  have hlt : j + 1 < ([(a, true)] ++ (Z ++ [(a, false)])).length := by simp; omega
  simp only [hlt, ↓reduceIte]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- The dual word at an index is the dual of the mirrored letter. -/
theorem getD_dualWord (Y : Word) {o : ℕ} (ho : o < Y.length) :
    (WordNode.dualWord Y).getD o (0, false) = dualLetter (Y.getD (Y.length - 1 - o) (0, false)) := by
  have h1 : Y.length - 1 - o < Y.length := by omega
  have ho' : o < (Y.map fun x : Letter => (x.1, !x.2)).length := by simpa using ho
  simp [WordNode.dualWord, List.getD_eq_getElem?_getD, List.getElem?_reverse ho', List.getElem?_map,
    List.getElem?_eq_getElem h1, dualLetter]

/-- **An enlarged strip continues its leg and bends its far word** (Lemma 14.37): from `Aᵛ Aᵛ A` to `Y Aᵛ Aᵛ A Yᵛ`. -/
theorem tableLetters_sl {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.sl s)) (a : ℕ)
    (Y : Word) :
    TableLetters (letterSrcAt transportLabel coreOf) l (enlargedLegWord a)
      (Y ++ (enlargedLegWord a ++ WordNode.dualWord Y)) := by
  intro j hj i hi hsrc
  rw [letterSrcAt_sl hl hc] at hsrc
  have hL3 : (enlargedLegWord a).length = 3 := rfl
  set L := enlargedLegWord a with hL
  set k := Y.length with hk
  have hlen : (Y ++ (L ++ WordNode.dualWord Y)).length = 2 * k + 3 := by
    simp [WordNode.dualWord, hL3, hk]; omega
  rw [hlen, hL3] at hsrc
  rw [hlen] at hj
  simp only [hL3]
  have hmk : (2 * k + 3 - 3) / 2 = k := by omega
  simp only [slLetterSrc, hmk] at hsrc
  have left : ∀ o < k, (Y ++ (L ++ WordNode.dualWord Y)).getD o (0, false) = Y.getD o (0, false) := by
    intro o ho
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show o < Y.length by omega)]
  have mid : ∀ o, k ≤ o → o < k + 3 →
      (Y ++ (L ++ WordNode.dualWord Y)).getD o (0, false) = L.getD (o - k) (0, false) := by
    intro o h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show Y.length ≤ o by omega),
      ← hk, List.getElem?_append_left (show o - k < L.length by omega)]
  have right : ∀ o, k + 3 ≤ o → o < 2 * k + 3 →
      (Y ++ (L ++ WordNode.dualWord Y)).getD o (0, false) = dualLetter (Y.getD (2 * k + 2 - o) (0, false)) := by
    intro o h1 h2
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by rw [hL3]; omega), hL3,
      getD_dualWord Y (by omega)]
    congr 2
    omega
  by_cases hA : j < k
  · simp only [hA, ↓reduceIte, Option.some.injEq] at hsrc
    subst hsrc
    have hge : ¬ (3 + (2 * k + 3 - 1 - j) < 3) := by omega
    simp only [hge, ↓reduceIte]
    rw [left j hA, right _ (by omega) (by omega)]
    have e : 2 * k + 2 - (3 + (2 * k + 3 - 1 - j) - 3) = j := by omega
    rw [e]
    obtain ⟨x, f⟩ := Y.getD j (0, false)
    simp [dualLetter]
  · by_cases hB : j < k + 3
    · simp only [hA, hB, ↓reduceIte, Option.some.injEq] at hsrc
      subst hsrc
      have hlt : j - k < 3 := by omega
      simp only [hlt, ↓reduceIte]
      exact mid j (by omega) hB
    · simp only [hA, hB, show j < 2 * k + 3 by omega, ↓reduceIte, Option.some.injEq] at hsrc
      subst hsrc
      have hge : ¬ (3 + (2 * k + 3 - 1 - j) < 3) := by omega
      simp only [hge, ↓reduceIte]
      rw [right j (by omega) hj, left _ (by omega)]
      congr 2
      omega

end Kinds

section Shaped

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (types : ℕ → List (Word × Word))

/-- **A core label of the route is an island label** of one side. -/
theorem mem_islandLabels_of_routeCoreOf {l : ℕ} {k : CoreKind} (h : routeCoreOf T T.islandLabel l = some k) :
    ∃ s, l ∈ T.islandLabels s := by
  obtain ⟨rfl, hk⟩ := routeCoreOf_mem h
  cases k with
  | cu s => exact ⟨s, by cases s <;> simp [coreLabel, ReplayTable.islandLabel, ReplayTable.islandLabels,
      PhysicalLabels.strand]⟩
  | dp s => exact ⟨s, by cases s <;> simp [coreLabel, ReplayTable.islandLabel, ReplayTable.islandLabels,
      PhysicalLabels.strand]⟩
  | sl s => exact ⟨s, by cases s <;> simp [coreLabel, ReplayTable.islandLabel, ReplayTable.islandLabels,
      PhysicalLabels.strand]⟩
  | dl s => exact ⟨s, by cases s <;> simp [coreLabel, ReplayTable.islandLabel, ReplayTable.islandLabels,
      PhysicalLabels.strand]⟩
  | cl s ch =>
      have hch : ch ∈ T.charts s := by
        unfold coreKinds at hk
        obtain ⟨s', -, hs'⟩ := List.mem_flatMap.mp hk
        rcases List.mem_append.mp hs' with h' | h'
        · simp at h'
        · obtain ⟨ch', hch', e⟩ := List.mem_map.mp h'
          simp only [CoreKind.cl.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact hch'
      refine ⟨s, ?_⟩
      show T.islandClose (T.L.strand s) ch ∈ T.islandLabels s
      unfold ReplayTable.islandLabels
      exact List.mem_append_right _ (List.mem_map.mpr ⟨ch, hch, rfl⟩)

variable {transportLabel : ℕ} {tr : Letter → ℕ → ℕ} {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop}
  {cur : ℕ → Prop}

/-- **The owner recipes of a shaped state continue their letters at their tables** (Lemmas 14.13 and 14.37), with the
table sources of the route on letters. -/
theorem tablesContinue_of_shaped (listOne : ℕ → Bool) {p : MacroState}
    (hshaped : p.ListOneShaped T transportLabel tr rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      r.TablesContinue p.1.1 listOne (letterSrcAt transportLabel (routeCoreOf T T.islandLabel)) := by
  intro v hv r hr
  refine Expr.tablesContinue_of p.1.1 listOne _ r fun c hc _ => ?_
  obtain ⟨htr, -, -, hisl, -⟩ := hshaped v hv r hr c hc
  by_cases hl : c.1 = transportLabel
  · obtain ⟨X, M, -, -, hs, ht⟩ := htr hl
    rw [hs, ht]
    exact tableLetters_transport hl X _ _
  · cases hk : routeCoreOf T T.islandLabel c.1 with
    | none => exact tableLetters_none fun n m j => by simp [letterSrcAt, hl, hk, tableSrcAt]
    | some k =>
        obtain ⟨s, hs⟩ := mem_islandLabels_of_routeCoreOf T hk
        have hsh := coreShapeAt_of_coreShapeOf hnd hk (hisl s hs)
        cases k with
        | cu s' =>
            obtain ⟨h1, h2⟩ := Prod.mk.inj hsh
            rw [h1, h2]
            exact tableLetters_cu hl hk _
        | dp s' =>
            obtain ⟨h1, h2⟩ := Prod.mk.inj hsh
            rw [h1, h2]
            exact tableLetters_dp hl hk _
        | sl s' =>
            obtain ⟨Y, -, hY⟩ := hsh
            obtain ⟨h1, h2⟩ := Prod.mk.inj hY
            rw [h1, h2]
            exact tableLetters_sl hl hk _ Y
        | dl s' =>
            obtain ⟨Z, -, hZ⟩ := hsh
            obtain ⟨h1, h2⟩ := Prod.mk.inj hZ
            rw [h1, h2]
            exact tableLetters_dl hl hk _ Z
        | cl s' ch => exact tableLetters_none fun n m j => by simp [letterSrcAt, hl, hk, tableSrcAt]

end Shaped

/-! ## The respelled state -/

/-- **Recipes of one shape continue their letters alike**: the copies read the words of the occurrences they copy. -/
theorem Expr.RespellRel.tables_continue {ws ws' : WordProgram} (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) :
    ∀ {r r' : SymPlGH.Record.Direct.Expr}, Expr.RespellRel ws ws' r r' → r.TablesContinue ws listOne tsrc →
      r'.TablesContinue ws' listOne tsrc
  | .coupon l s t, .coupon l' s' t', h, hc => by
      obtain ⟨rfl, hs, ht⟩ := h
      intro hl j hj i hi hsrc
      have hws := hs.word
      have hwt := ht.word
      simp only [Expr.letterOf]
      rw [hwt] at hj
      rw [hws, hwt] at hi hsrc ⊢
      exact hc hl j hj i hi hsrc
  | .identity _, .identity _, _, _ => trivial
  | .cup _, .cup _, _, _ => trivial
  | .cap _, .cap _, _, _ => trivial
  | .comp _ _, .comp _ _, h, hc => ⟨Expr.RespellRel.tables_continue listOne tsrc h.1 hc.1,
      Expr.RespellRel.tables_continue listOne tsrc h.2 hc.2⟩
  | .tensor _ _, .tensor _ _, h, hc => ⟨Expr.RespellRel.tables_continue listOne tsrc h.1 hc.1,
      Expr.RespellRel.tables_continue listOne tsrc h.2 hc.2⟩
  | .coupon _ _ _, .identity _, h, _ => h.elim
  | .coupon _ _ _, .cup _, h, _ => h.elim
  | .coupon _ _ _, .cap _, h, _ => h.elim
  | .coupon _ _ _, .comp _ _, h, _ => h.elim
  | .coupon _ _ _, .tensor _ _, h, _ => h.elim
  | .identity _, .coupon _ _ _, h, _ => h.elim
  | .identity _, .cup _, h, _ => h.elim
  | .identity _, .cap _, h, _ => h.elim
  | .identity _, .comp _ _, h, _ => h.elim
  | .identity _, .tensor _ _, h, _ => h.elim
  | .cup _, .coupon _ _ _, h, _ => h.elim
  | .cup _, .identity _, h, _ => h.elim
  | .cup _, .cap _, h, _ => h.elim
  | .cup _, .comp _ _, h, _ => h.elim
  | .cup _, .tensor _ _, h, _ => h.elim
  | .cap _, .coupon _ _ _, h, _ => h.elim
  | .cap _, .identity _, h, _ => h.elim
  | .cap _, .cup _, h, _ => h.elim
  | .cap _, .comp _ _, h, _ => h.elim
  | .cap _, .tensor _ _, h, _ => h.elim
  | .comp _ _, .coupon _ _ _, h, _ => h.elim
  | .comp _ _, .identity _, h, _ => h.elim
  | .comp _ _, .cup _, h, _ => h.elim
  | .comp _ _, .cap _, h, _ => h.elim
  | .comp _ _, .tensor _ _, h, _ => h.elim
  | .tensor _ _, .coupon _ _ _, h, _ => h.elim
  | .tensor _ _, .identity _, h, _ => h.elim
  | .tensor _ _, .cup _, h, _ => h.elim
  | .tensor _ _, .cap _, h, _ => h.elim
  | .tensor _ _, .comp _ _, h, _ => h.elim

/-- **The owner recipes of the respelled state continue their letters** when those of the state do. -/
theorem respellState_tablesContinue (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {p : MacroState}
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length)
    (h : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesContinue p.1.1 listOne tsrc) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → r.TablesContinue (respellState p).1.1 listOne tsrc := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, -, hrel⟩ := exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  rcases hrel with ⟨l, hl, rfl⟩ | ⟨r, r'', hr, hr'', hR, -⟩
  · rw [hr'] at hl
    cases hl
  · rw [hr'] at hr''
    cases hr''
    exact Expr.RespellRel.tables_continue listOne tsrc hR (h v hv r hr)

end SymPlGH.Record.Direct
