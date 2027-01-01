module

public import SymPlGH.Paper.Section14PlusWrapLeafTable

/-!
# The coordinates of an expansion, from the postfix tokens (proof of Lemma 14.36)

Every atom of an expansion has a fixed number of labels (a coupon and an identity one, a reader two), so the number of
labels of the expansion of a compressed expression is the sum of the weights of its postfix tokens (`ecAr`,
`arity_eq_ecAr`), where the weights of the tables, the cups and the caps are given (`ecW`). Read in the order of the
tokens, every token carries the coordinate of its label in the expansion (`ecAnn`): the variables of the text are the
coordinates of the occurrences, the readers and the letters of the selections (`ecVars`, `vars_eq_ecVars`), the turn
coordinates those of the tables, the cups and the caps shifted by their coordinates (`ecTurns`, `wordCoords_eq_ecTurns`).

The annotated tokens are computed by one pass over the tokens with a stack (`ecStep`, `foldl_ecStep_tokens`). The
subexpression at a position is found on the reversed tokens by dropping tokens (`ecDrop`): the reversed annotated tokens
of the subexpression follow, shifted by the coordinate of the position (`drop_ecDrop_ann`), and the number of its labels
is the sum of the weights of its tokens (`subArity_eq`, `offAt_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-! ## The weights of the tokens -/

section Weights

variable (lw : CToken → ℕ)

/-- **The weight of a token**: the number of labels its constructor adds to the expansion; `lw` at the tables, the cups
and the caps, two at a reader, three at a letter of a selection (its reader and the tensor product before it), one at
every other token. -/
def ecW (t : CToken) : ℕ :=
  if t.1 = 1 then 2 else if t.1 = 2 ∨ t.1 = 4 ∨ t.1 = 5 then lw t else if t.1 = 7 then 3 else 1

/-- The sum of the weights of a list of tokens. -/
def ecArT (ts : List CToken) : ℕ := (ts.map (ecW lw)).sum

/-- **The number of labels of a compressed expression**: the sum of the weights of its tokens. -/
def ecAr (c : CExpr S) : ℕ := ecArT lw c.tokens

theorem ecArT_append (a b : List CToken) : ecArT lw (a ++ b) = ecArT lw a + ecArT lw b := by
  simp [ecArT]

theorem ecArT_reverse (a : List CToken) : ecArT lw a.reverse = ecArT lw a := by
  simp [ecArT, List.map_reverse, List.sum_reverse]

theorem ecAr_comp (f g : CExpr S) : ecAr lw (.comp f g) = 1 + ecAr lw f + ecAr lw g := by
  simp only [ecAr, CExpr.tokens, ecArT_append]
  simp [ecArT, ecW]
  omega

theorem ecAr_tensor (f g : CExpr S) : ecAr lw (.tensor f g) = 1 + ecAr lw f + ecAr lw g := by
  simp only [ecAr, CExpr.tokens, ecArT_append]
  simp [ecArT, ecW]
  omega

theorem ecAr_select (ls : List (Fin n)) : ecAr lw (.select ls : CExpr S) = 3 * ls.length + 1 := by
  simp only [ecAr, ecArT, CExpr.tokens, List.map_cons, List.sum_cons, List.map_map]
  have : ∀ l : List (Fin n), ((l.map (ecW lw ∘ CExpr.letterTok)).sum) = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.sum_cons, ih, ecW, CExpr.letterTok]; omega
  rw [this]
  simp [ecW]
  omega

/-- The hypothesis on the weights of the tables, the cups and the caps: the numbers of labels of their expansions. -/
def EcLeafW (X : CompressedExpansion S) (ws : WordProgram) : Prop :=
  (∀ l s t E ps, CExpr.expandVars X ws (.table l s t) = some (E, ps) → Expr.arity E.2.2 = lw (2, l, s, t)) ∧
  (∀ w E ps, CExpr.expandVars X ws (.cup w) = some (E, ps) → Expr.arity E.2.2 = lw (cupTok w)) ∧
  (∀ w E ps, CExpr.expandVars X ws (.cap w) = some (E, ps) → Expr.arity E.2.2 = lw (capTok w))

theorem arity_readsOn_ec : ∀ w : List (Fin n), Expr.arity (readsOn (S := S) w) = 3 * w.length + 1
  | [] => rfl
  | a :: w => by
      simp only [readsOn, arity_castSource, Expr.arity, arity_readsOn_ec w, List.length_cons]
      omega

variable {lw}

/-- **The number of labels of an expansion is the sum of the weights of the tokens.** -/
theorem arity_eq_ecAr {X : CompressedExpansion S} {ws : WordProgram} (hw : EcLeafW lw X ws) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      Expr.arity E.2.2 = ecAr lw c
  | .occ k, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ecAr, ecArT, CExpr.tokens, ecW, Expr.arity]
  | .read a, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ecAr, ecArT, CExpr.tokens, ecW, Expr.arity]
  | .table l s t, E, ps, h => by
      rw [hw.1 l s t E ps h]
      simp [ecAr, ecArT, CExpr.tokens, ecW]
  | .identity w, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ecAr, ecArT, CExpr.tokens, ecW, Expr.arity]
  | .cup w, E, ps, h => by
      rw [hw.2.1 w E ps h]
      simp [ecAr, ecArT, CExpr.tokens, ecW]
  | .cap w, E, ps, h => by
      rw [hw.2.2 w E ps h]
      simp [ecAr, ecArT, CExpr.tokens, ecW]
  | .select ls, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ecAr_select]
      exact arity_readsOn_ec ls
  | .comp f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
      · simp [hf] at h
      rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨v', w, eg⟩, pg⟩
      · simp [hf, hg] at h
      simp only [hf, hg] at h
      split_ifs at h with hv
      subst hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e1 := arity_eq_ecAr hw f hf
      have e2 := arity_eq_ecAr hw g hg
      simp only at e1 e2
      simp only [Expr.arity, arity_castSource, ecAr_comp, e1, e2]
  | .tensor f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
      · simp [hf] at h
      rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨u', v', eg⟩, pg⟩
      · simp [hf, hg] at h
      simp only [hf, hg, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e1 := arity_eq_ecAr hw f hf
      have e2 := arity_eq_ecAr hw g hg
      simp only at e1 e2
      simp only [Expr.arity, ecAr_tensor, e1, e2]

end Weights

/-! ## The coordinates of the tokens -/

section Annot

variable (lw : CToken → ℕ)

/-- Shift the coordinate of an annotated token. -/
def ecSh (k : ℕ) (e : CToken × ℕ) : CToken × ℕ := (e.1, e.2 + k)

theorem ecSh_ecSh (a b : ℕ) (e : CToken × ℕ) : ecSh b (ecSh a e) = ecSh (a + b) e := by
  simp [ecSh, Nat.add_assoc]

theorem map_ecSh_ecSh (a b : ℕ) (l : List (CToken × ℕ)) : (l.map (ecSh a)).map (ecSh b) = l.map (ecSh (a + b)) := by
  simp [List.map_map, Function.comp_def, ecSh_ecSh]

theorem map_ecSh_zero (l : List (CToken × ℕ)) : l.map (ecSh 0) = l := by
  rw [show ecSh 0 = id from funext fun e => by simp [ecSh]]
  exact List.map_id l

/-- The annotated letters of a selection from the letter `k`: the letter `k` at the coordinate of its reader,
`3 k + 2`. -/
def ecSelAt : ℕ → List (Fin n) → List (CToken × ℕ)
  | _, [] => []
  | k, a :: ls => (CExpr.letterTok a, 3 * k + 2) :: ecSelAt (k + 1) ls

/-- The annotated letters of a selection. -/
abbrev ecSel (ls : List (Fin n)) : List (CToken × ℕ) := ecSelAt 0 ls

theorem ecSelAt_succ : ∀ (k : ℕ) (ls : List (Fin n)), ecSelAt (k + 1) ls = (ecSelAt k ls).map (ecSh 3)
  | _, [] => rfl
  | k, a :: ls => by
      simp only [ecSelAt, List.map_cons, ecSh, ecSelAt_succ (k + 1) ls]
      congr 2

/-- **The tokens with the coordinates of their labels** in the expansion, in the order of the tokens: a leaf at `0`,
the letters of a selection at their readers, a composition or tensor product at `0` with its arms after it, the second
arm after the labels of the first. -/
def ecAnn : CExpr S → List (CToken × ℕ)
  | .occ k => [((0, k.val, (0, false), (0, false)), 0)]
  | .read a => [((1, a.val, (0, false), (0, false)), 0)]
  | .table l s t => [((2, l, s, t), 0)]
  | .identity w => [(idTok w, 0)]
  | .cup w => [(cupTok w, 0)]
  | .cap w => [(capTok w, 0)]
  | .select ls => ((6, 0, (0, false), (0, false)), 0) :: ecSel ls
  | .comp f g => (ecAnn f).map (ecSh 1) ++ (ecAnn g).map (ecSh (1 + ecAr lw f)) ++ [(compTok, 0)]
  | .tensor f g => (ecAnn f).map (ecSh 1) ++ (ecAnn g).map (ecSh (1 + ecAr lw f)) ++ [(tensTok, 0)]

theorem map_fst_ecSelAt : ∀ (k : ℕ) (ls : List (Fin n)), (ecSelAt k ls).map Prod.fst = ls.map CExpr.letterTok
  | _, [] => rfl
  | k, a :: ls => by simp [ecSelAt, map_fst_ecSelAt (k + 1) ls]

theorem map_fst_ecSel (ls : List (Fin n)) : (ecSel ls).map Prod.fst = ls.map CExpr.letterTok :=
  map_fst_ecSelAt 0 ls

/-- **The annotated tokens are the tokens.** -/
theorem map_fst_ecAnn : ∀ c : CExpr S, (ecAnn lw c).map Prod.fst = c.tokens
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select ls => by simp [ecAnn, CExpr.tokens, map_fst_ecSel]
  | .comp f g => by
      simp [ecAnn, CExpr.tokens, List.map_append, List.map_map, Function.comp_def, ecSh,
        ← map_fst_ecAnn f, ← map_fst_ecAnn g]
  | .tensor f g => by
      simp [ecAnn, CExpr.tokens, List.map_append, List.map_map, Function.comp_def, ecSh,
        ← map_fst_ecAnn f, ← map_fst_ecAnn g]

theorem length_ecAnn (c : CExpr S) : (ecAnn lw c).length = c.tokens.length := by
  rw [← map_fst_ecAnn lw c, List.length_map]

/-! ## The variables -/

/-- The coordinate of the variable of an annotated token: an occurrence at its label, a reader at its slot, a letter of
a selection at its reader. -/
def ecVarOf (e : CToken × ℕ) : Option ℕ :=
  if e.1.1 = 0 then some e.2 else if e.1.1 = 1 then some (e.2 + 1) else if e.1.1 = 7 then some e.2 else none

/-- **The coordinates of the variables**, in the order of the tokens. -/
def ecVars (l : List (CToken × ℕ)) : List ℕ := l.filterMap ecVarOf

theorem ecVarOf_sh (k : ℕ) (e : CToken × ℕ) : ecVarOf (ecSh k e) = (ecVarOf e).map (· + k) := by
  unfold ecVarOf ecSh
  split_ifs <;> simp <;> omega

theorem ecVars_map_sh (k : ℕ) (l : List (CToken × ℕ)) : ecVars (l.map (ecSh k)) = (ecVars l).map (· + k) := by
  unfold ecVars
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext e
  simp only [Function.comp_apply, ecVarOf_sh]

theorem ecVars_append (a b : List (CToken × ℕ)) : ecVars (a ++ b) = ecVars a ++ ecVars b :=
  List.filterMap_append

theorem readsSlots_eq_ecSel : ∀ ls : List (Fin n), readsSlots ls = ecVars (ecSel ls)
  | [] => rfl
  | a :: ls => by
      have ih := readsSlots_eq_ecSel ls
      have e : ecSel (a :: ls) = [(CExpr.letterTok a, 2)] ++ (ecSel ls).map (ecSh 3) := by
        simp only [ecSel, ecSelAt, ecSelAt_succ]
        rfl
      rw [e, readsSlots, ih, ecVars_append, ecVars_map_sh]
      rfl

variable {lw}

/-- **The variables of an expansion are the coordinates of the variables of the annotated tokens.** -/
theorem vars_eq_ecVars {X : CompressedExpansion S} {ws : WordProgram} (hw : EcLeafW lw X ws) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ps = ecVars (ecAnn lw c)
  | .occ k, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .read a, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .table l s t, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | .identity w, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .cup w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | .cap w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h
      rfl
  | .select ls, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      have e0 : ecVars [(((6 : ℕ), (0 : ℕ), ((0 : ℕ), false), ((0 : ℕ), false)), (0 : ℕ))] = [] := rfl
      rw [show ecAnn lw (.select ls : CExpr S) = [((6, 0, (0, false), (0, false)), 0)] ++ ecSel ls from rfl,
        ecVars_append, e0, List.nil_append]
      exact readsSlots_eq_ecSel ls
  | .comp f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
      · simp [hf] at h
      rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨v', w, eg⟩, pg⟩
      · simp [hf, hg] at h
      simp only [hf, hg] at h
      split_ifs at h with hv
      subst hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have a1 := arity_eq_ecAr hw f hf
      simp only at a1
      rw [vars_eq_ecVars hw f hf, vars_eq_ecVars hw g hg, a1]
      simp only [ecAnn, ecVars_append, ecVars_map_sh]
      exact (List.append_nil _).symm
  | .tensor f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
      · simp [hf] at h
      rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨u', v', eg⟩, pg⟩
      · simp [hf, hg] at h
      simp only [hf, hg, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have a1 := arity_eq_ecAr hw f hf
      simp only at a1
      rw [vars_eq_ecVars hw f hf, vars_eq_ecVars hw g hg, a1]
      simp only [ecAnn, ecVars_append, ecVars_map_sh]
      exact (List.append_nil _).symm

end Annot

/-! ## The turn coordinates -/

section Turns

variable (lw : CToken → ℕ) (lt : CToken → List ℕ)

/-- The turn coordinates of an annotated token: those `lt` of a table, a cup or a cap, shifted by its coordinate. -/
def ecTurnOf (e : CToken × ℕ) : List ℕ :=
  if e.1.1 = 2 ∨ e.1.1 = 4 ∨ e.1.1 = 5 then (lt e.1).map (· + e.2) else []

/-- **The turn coordinates**, in the order of the tokens. -/
def ecTurns (l : List (CToken × ℕ)) : List ℕ := l.flatMap (ecTurnOf lt)

theorem ecTurns_append (a b : List (CToken × ℕ)) : ecTurns lt (a ++ b) = ecTurns lt a ++ ecTurns lt b :=
  List.flatMap_append

theorem ecTurnOf_sh (k : ℕ) (e : CToken × ℕ) : ecTurnOf lt (ecSh k e) = (ecTurnOf lt e).map (· + k) := by
  unfold ecTurnOf ecSh
  split_ifs <;> simp [List.map_map, Function.comp_def, Nat.add_assoc]

theorem ecTurns_map_sh (k : ℕ) (l : List (CToken × ℕ)) :
    ecTurns lt (l.map (ecSh k)) = (ecTurns lt l).map (· + k) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      simp only [List.map_cons, ecTurns, List.flatMap_cons, List.map_append] at ih ⊢
      rw [ecTurnOf_sh, ih]

theorem ecTurns_ecSelAt : ∀ (k : ℕ) (ls : List (Fin n)), ecTurns lt (ecSelAt k ls) = []
  | _, [] => rfl
  | k, a :: ls => by
      simp only [ecSelAt, ecTurns, List.flatMap_cons] at *
      rw [show ecTurnOf lt (CExpr.letterTok a, 3 * k + 2) = [] from rfl]
      exact ecTurns_ecSelAt (k + 1) ls

/-- The hypothesis on the turn coordinates of the word nodes: those `lt` of the tables, the cups and the caps, none at an
identity. -/
def EcLeafT (X : CompressedExpansion S) (ws : WordProgram) (wp : CExpr S → List ℕ) : Prop :=
  (∀ l s t, wp (.table l s t) = lt (2, l, s, t)) ∧ (∀ w, wp (.cup w) = lt (cupTok w)) ∧
    (∀ w, wp (.cap w) = lt (capTok w)) ∧ ∀ w, wp (.identity w) = []

variable {lw lt}

/-- **The turn coordinates of an expansion are the turn coordinates of the annotated tokens.** -/
theorem wordCoords_eq_ecTurns {X : CompressedExpansion S} {ws : WordProgram} {wp : CExpr S → List ℕ}
    (hw : EcLeafW lw X ws) (ht : EcLeafT lt X ws wp) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      wordCoords ws X wp c = ecTurns lt (ecAnn lw c)
  | .occ _, _, _, _ => rfl
  | .read _, _, _, _ => rfl
  | .table l s t, _, _, _ => by
      simp only [wordCoords, ecAnn, ecTurns, List.flatMap_cons, List.flatMap_nil, List.append_nil, ecTurnOf]
      simp [ht.1]
  | .identity w, _, _, _ => by
      simp only [wordCoords, ht.2.2.2]
      rfl
  | .cup w, _, _, _ => by
      simp only [wordCoords, ecAnn, ecTurns, List.flatMap_cons, List.flatMap_nil, List.append_nil, ecTurnOf]
      simp [ht.2.1, cupTok]
  | .cap w, _, _, _ => by
      simp only [wordCoords, ecAnn, ecTurns, List.flatMap_cons, List.flatMap_nil, List.append_nil, ecTurnOf]
      simp [ht.2.2.1, capTok]
  | .select ls, _, _, _ => by
      show [] = ecTurns lt ([((6, 0, (0, false), (0, false)), 0)] ++ ecSel ls)
      rw [ecTurns_append, ecTurns_ecSelAt]
      rfl
  | .comp f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
      · simp [hf] at h
      rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨v', w, eg⟩, pg⟩
      · simp [hf, hg] at h
      have a1 := arity_eq_ecAr hw f hf
      simp only at a1
      have e0 : ∀ t : CToken, t.1 = 8 ∨ t.1 = 9 → ecTurns lt [(t, (0 : ℕ))] = [] := by
        intro t ht8
        simp only [ecTurns, List.flatMap_cons, List.flatMap_nil, List.append_nil, ecTurnOf]
        rw [if_neg (by omega)]
      simp only [wordCoords, arityC_eq ws hf, a1, wordCoords_eq_ecTurns hw ht f hf, wordCoords_eq_ecTurns hw ht g hg,
        ecAnn, ecTurns_append, ecTurns_map_sh, e0 compTok (Or.inl rfl), e0 tensTok (Or.inr rfl), List.append_nil]
  | .tensor f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      rcases hf : CExpr.expandVars X ws f with _ | ⟨⟨u, v, ef⟩, pf⟩
      · simp [hf] at h
      rcases hg : CExpr.expandVars X ws g with _ | ⟨⟨u', v', eg⟩, pg⟩
      · simp [hf, hg] at h
      have a1 := arity_eq_ecAr hw f hf
      simp only at a1
      have e0 : ∀ t : CToken, t.1 = 8 ∨ t.1 = 9 → ecTurns lt [(t, (0 : ℕ))] = [] := by
        intro t ht8
        simp only [ecTurns, List.flatMap_cons, List.flatMap_nil, List.append_nil, ecTurnOf]
        rw [if_neg (by omega)]
      simp only [wordCoords, arityC_eq ws hf, a1, wordCoords_eq_ecTurns hw ht f hf, wordCoords_eq_ecTurns hw ht g hg,
        ecAnn, ecTurns_append, ecTurns_map_sh, e0 compTok (Or.inl rfl), e0 tensTok (Or.inr rfl), List.append_nil]

end Turns

/-! ## The annotated tokens in one pass -/

section Pass

variable (lw : CToken → ℕ)

/-- A frame of the stack: the number of labels of a subexpression and its annotated tokens. -/
abbrev EcFrame := ℕ × List (CToken × ℕ)

/-- **One step of the pass** on a token with its weight: a composition or tensor product joins the two top frames, a
letter of a selection extends the top frame, every other token pushes its frame. -/
def ecStep (st : List EcFrame) (e : CToken × ℕ) : List EcFrame :=
  if e.1.1 = 8 ∨ e.1.1 = 9 then
    (1 + (st.getD 1 (0, [])).1 + (st.getD 0 (0, [])).1,
      (st.getD 1 (0, [])).2.map (ecSh 1) ++ (st.getD 0 (0, [])).2.map (ecSh (1 + (st.getD 1 (0, [])).1)) ++
        [(e.1, 0)]) :: st.drop 2
  else if e.1.1 = 7 then
    ((st.getD 0 (0, [])).1 + 3, (st.getD 0 (0, [])).2 ++ [(e.1, (st.getD 0 (0, [])).1 + 1)]) :: st.drop 1
  else (e.2, [(e.1, 0)]) :: st

/-- A token with its weight. -/
def ecWt (t : CToken) : CToken × ℕ := (t, ecW lw t)

theorem foldl_ecStep_letters (st : List EcFrame) :
    ∀ (ls : List (Fin n)) (k : ℕ) (L : List (CToken × ℕ)),
      ((ls.map CExpr.letterTok).map (ecWt lw)).foldl ecStep ((3 * k + 1, L) :: st) =
        (3 * (k + ls.length) + 1, L ++ ecSelAt k ls) :: st
  | [], k, L => by simp [ecSelAt]
  | a :: ls, k, L => by
      simp only [List.map_cons, List.foldl_cons]
      have e : ecStep ((3 * k + 1, L) :: st) (ecWt lw (CExpr.letterTok a)) =
          (3 * (k + 1) + 1, L ++ [(CExpr.letterTok a, 3 * k + 2)]) :: st := by
        simp only [ecStep, ecWt, CExpr.letterTok]
        simp only [show ((7 : ℕ) = 8 ∨ (7 : ℕ) = 9) = False from by decide, if_false, if_true, List.getD_cons_zero,
          List.drop_succ_cons, List.drop_zero]
        congr 2 <;> omega
      rw [e, foldl_ecStep_letters st ls (k + 1)]
      simp only [ecSelAt, List.append_assoc, List.singleton_append, List.length_cons]
      congr 2
      omega

/-- **The pass over the tokens of an expression pushes its number of labels and its annotated tokens.** -/
theorem foldl_ecStep_tokens : ∀ (c : CExpr S) (st : List EcFrame),
    (c.tokens.map (ecWt lw)).foldl ecStep st = (ecAr lw c, ecAnn lw c) :: st
  | .occ _, st => by simp [CExpr.tokens, ecStep, ecWt, ecAr, ecArT, ecAnn]
  | .read _, st => by simp [CExpr.tokens, ecStep, ecWt, ecAr, ecArT, ecAnn]
  | .table _ _ _, st => by simp [CExpr.tokens, ecStep, ecWt, ecAr, ecArT, ecAnn]
  | .identity _, st => by simp [CExpr.tokens, ecStep, ecWt, ecAr, ecArT, ecAnn, idTok]
  | .cup _, st => by simp [CExpr.tokens, ecStep, ecWt, ecAr, ecArT, ecAnn, cupTok]
  | .cap _, st => by simp [CExpr.tokens, ecStep, ecWt, ecAr, ecArT, ecAnn, capTok]
  | .select ls, st => by
      simp only [CExpr.tokens, List.map_cons, List.foldl_cons]
      have e : ecStep st (ecWt lw (6, 0, (0, false), (0, false))) = (3 * 0 + 1, [((6, 0, (0, false), (0, false)), 0)])
          :: st := by
        simp [ecStep, ecWt, ecW]
      rw [e, foldl_ecStep_letters lw st ls 0, ecAr_select]
      simp only [Nat.zero_add, ecAnn, List.singleton_append]
  | .comp f g, st => by
      simp only [CExpr.tokens, List.map_append, List.foldl_append, foldl_ecStep_tokens f, foldl_ecStep_tokens g]
      simp [ecStep, ecWt, ecAr_comp, ecAnn, compTok, ecW]
  | .tensor f g, st => by
      simp only [CExpr.tokens, List.map_append, List.foldl_append, foldl_ecStep_tokens f, foldl_ecStep_tokens g]
      simp [ecStep, ecWt, ecAr_tensor, ecAnn, tensTok, ecW]

end Pass

/-! ## The subexpression at a position -/

section Walk

variable {α : Type} (tk : α → CToken)

/-- **One step on reversed (annotated) tokens** into an arm: the tokens from the arm on (the second arm first, the
first arm after it); nothing at a step the constructor does not have. -/
def ecDropStep (l : List α) (s : Step) : List α :=
  if ((l.head?.map tk).getD noTok).1 = stepTag s then
    if stepRight s then l.drop 1 else (l.drop 1).drop (rTreeLen ((l.drop 1).map tk))
  else []

/-- The steps of a path on reversed (annotated) tokens. -/
def ecWalk (p : List Step) (l : List α) : List α := p.foldl (ecDropStep tk) l

/-- The part of a compressed expression at a position. -/
def ecSub : CExpr S → List Step → Option (CExpr S)
  | c, [] => some c
  | .comp f _, Step.compL :: p => ecSub f p
  | .comp _ g, Step.compR :: p => ecSub g p
  | .tensor f _, Step.tens_l :: p => ecSub f p
  | .tensor _ g, Step.tens_r :: p => ecSub g p
  | _, _ :: _ => none

variable (lw : CToken → ℕ)

/-- **The coordinate of the part at a position**, from the weights of the tokens. -/
def ecOff : CExpr S → List Step → ℕ
  | _, [] => 0
  | .comp f _, Step.compL :: p => 1 + ecOff f p
  | .comp f g, Step.compR :: p => 1 + ecAr lw f + ecOff g p
  | .tensor f _, Step.tens_l :: p => 1 + ecOff f p
  | .tensor f g, Step.tens_r :: p => 1 + ecAr lw f + ecOff g p
  | _, _ :: _ => 0

theorem ecWalk_nil_list (p : List Step) : ecWalk tk p ([] : List α) = [] := by
  induction p with
  | nil => rfl
  | cons s p ih =>
      show ecWalk tk p (ecDropStep tk [] s) = []
      have : ecDropStep tk ([] : List α) s = [] := by
        cases s <;> simp [ecDropStep, stepTag, noTok]
      rw [this, ih]

theorem reverse_ecAnn_comp (f g : CExpr S) :
    (ecAnn lw (.comp f g)).reverse =
      (compTok, 0) :: (((ecAnn lw g).map (ecSh (1 + ecAr lw f))).reverse ++ ((ecAnn lw f).map (ecSh 1)).reverse) := by
  simp [ecAnn]

theorem reverse_ecAnn_tensor (f g : CExpr S) :
    (ecAnn lw (.tensor f g)).reverse =
      (tensTok, 0) :: (((ecAnn lw g).map (ecSh (1 + ecAr lw f))).reverse ++ ((ecAnn lw f).map (ecSh 1)).reverse) := by
  simp [ecAnn]

theorem map_fst_rev_sh (c : CExpr S) (k : ℕ) : (((ecAnn lw c).map (ecSh k)).reverse).map Prod.fst = c.tokens.reverse := by
  rw [List.map_reverse, List.map_map, show (Prod.fst ∘ ecSh k) = Prod.fst from rfl, map_fst_ecAnn]

/-- **The reversed annotated tokens from the part at a position on**: those of the part, shifted by its coordinate,
then the rest. -/
theorem ecWalk_ann : ∀ (c : CExpr S) (p : List Step) (c' : CExpr S), ecSub c p = some c' →
    ∀ (o : ℕ) (R : List (CToken × ℕ)), ∃ R',
      ecWalk Prod.fst p (((ecAnn lw c).map (ecSh o)).reverse ++ R) =
        ((ecAnn lw c').map (ecSh (o + ecOff lw c p))).reverse ++ R'
  | c, [], c', h, o, R => by
      simp only [ecSub, Option.some.injEq] at h
      subst h
      exact ⟨R, by simp [ecWalk, ecOff]⟩
  | .comp f g, s :: p, c', h, o, R => by
      have hr : ((ecAnn lw (.comp f g)).map (ecSh o)).reverse ++ R =
          (compTok, o) :: (((ecAnn lw g).map (ecSh (1 + ecAr lw f + o))).reverse ++
            (((ecAnn lw f).map (ecSh (1 + o))).reverse ++ R)) := by
        rw [List.map_reverse.symm.trans (congrArg _ rfl), ← List.map_reverse, reverse_ecAnn_comp]
        simp [List.map_map, Function.comp_def, ecSh, Nat.add_assoc, Nat.add_comm o] <;> rfl
      cases s with
      | compL =>
          simp only [ecSub] at h
          have hd : ecDropStep Prod.fst (((ecAnn lw (.comp f g)).map (ecSh o)).reverse ++ R) Step.compL =
              ((ecAnn lw f).map (ecSh (1 + o))).reverse ++ R := by
            rw [hr]
            simp only [ecDropStep, List.head?_cons, Option.map_some, Option.getD_some, compTok, stepTag, stepRight,
              if_true, Bool.false_eq_true, if_false, List.drop_succ_cons, List.drop_zero, List.map_append,
              map_fst_rev_sh, rTreeLen_tokens, List.length_reverse]
            rw [List.drop_left' (by simp [length_ecAnn])]
          obtain ⟨R', hR'⟩ := ecWalk_ann f p c' h (1 + o) R
          refine ⟨R', ?_⟩
          show ecWalk Prod.fst p (ecDropStep Prod.fst _ Step.compL) = _
          rw [hd, hR', ecOff]
          congr 4
          omega
      | compR =>
          simp only [ecSub] at h
          have hd : ecDropStep Prod.fst (((ecAnn lw (.comp f g)).map (ecSh o)).reverse ++ R) Step.compR =
              ((ecAnn lw g).map (ecSh (1 + ecAr lw f + o))).reverse ++ (((ecAnn lw f).map (ecSh (1 + o))).reverse ++ R) := by
            rw [hr]
            simp [ecDropStep, compTok, stepTag, stepRight]
          obtain ⟨R', hR'⟩ := ecWalk_ann g p c' h (1 + ecAr lw f + o) _
          refine ⟨R', ?_⟩
          show ecWalk Prod.fst p (ecDropStep Prod.fst _ Step.compR) = _
          rw [hd, hR', ecOff]
          congr 4
          omega
      | tens_l => simp [ecSub] at h
      | tens_r => simp [ecSub] at h
  | .tensor f g, s :: p, c', h, o, R => by
      have hr : ((ecAnn lw (.tensor f g)).map (ecSh o)).reverse ++ R =
          (tensTok, o) :: (((ecAnn lw g).map (ecSh (1 + ecAr lw f + o))).reverse ++
            (((ecAnn lw f).map (ecSh (1 + o))).reverse ++ R)) := by
        rw [← List.map_reverse, reverse_ecAnn_tensor]
        simp [List.map_map, Function.comp_def, ecSh, Nat.add_assoc, Nat.add_comm o] <;> rfl
      cases s with
      | tens_l =>
          simp only [ecSub] at h
          have hd : ecDropStep Prod.fst (((ecAnn lw (.tensor f g)).map (ecSh o)).reverse ++ R) Step.tens_l =
              ((ecAnn lw f).map (ecSh (1 + o))).reverse ++ R := by
            rw [hr]
            simp only [ecDropStep, List.head?_cons, Option.map_some, Option.getD_some, tensTok, stepTag, stepRight,
              if_true, Bool.false_eq_true, if_false, List.drop_succ_cons, List.drop_zero, List.map_append,
              map_fst_rev_sh, rTreeLen_tokens, List.length_reverse]
            rw [List.drop_left' (by simp [length_ecAnn])]
          obtain ⟨R', hR'⟩ := ecWalk_ann f p c' h (1 + o) R
          refine ⟨R', ?_⟩
          show ecWalk Prod.fst p (ecDropStep Prod.fst _ Step.tens_l) = _
          rw [hd, hR', ecOff]
          congr 4
          omega
      | tens_r =>
          simp only [ecSub] at h
          have hd : ecDropStep Prod.fst (((ecAnn lw (.tensor f g)).map (ecSh o)).reverse ++ R) Step.tens_r =
              ((ecAnn lw g).map (ecSh (1 + ecAr lw f + o))).reverse ++ (((ecAnn lw f).map (ecSh (1 + o))).reverse ++ R) := by
            rw [hr]
            simp [ecDropStep, tensTok, stepTag, stepRight]
          obtain ⟨R', hR'⟩ := ecWalk_ann g p c' h (1 + ecAr lw f + o) _
          refine ⟨R', ?_⟩
          show ecWalk Prod.fst p (ecDropStep Prod.fst _ Step.tens_r) = _
          rw [hd, hR', ecOff]
          congr 4
          omega
      | compL => simp [ecSub] at h
      | compR => simp [ecSub] at h
  | .occ _, _ :: _, _, h, _, _ => by simp [ecSub] at h
  | .read _, _ :: _, _, h, _, _ => by simp [ecSub] at h
  | .table _ _ _, _ :: _, _, h, _, _ => by simp [ecSub] at h
  | .identity _, _ :: _, _, h, _, _ => by simp [ecSub] at h
  | .cup _, _ :: _, _, h, _, _ => by simp [ecSub] at h
  | .cap _, _ :: _, _, h, _, _ => by simp [ecSub] at h
  | .select _, _ :: _, _, h, _, _ => by simp [ecSub] at h

end Walk

end SymPlGH.Paper.Section14Composite
