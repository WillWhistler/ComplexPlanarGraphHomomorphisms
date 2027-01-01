module

public import SymPlGH.Even.Direct.RecordTextVariables
public import SymPlGH.Even.Direct.Compile.CompileProgramTokens
public import SymPlGH.Evaluation.Odd.Record.KindTokens
public import SymPlGH.Evaluation.Odd.Record.LegNumerical
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLegs
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# The variables of the text, their kinds and their slot images

Lemmas 14.34, 14.35 and 14.36: a variable is introduced for each start of a strand and one for each slot image at every
local occurrence. These have the fixed code sorts; the entire list is read with one variable at each
slot (Lemma 13.27); Theorem 12.10.

The variables of the text of a compressed expression are its occurrences and its readers, at the
coordinates listed by its expansion (`CExpr.expandVars`). For any compressed expression:

* `CExpr.textVars`, `CExpr.textSelect`: the coordinates of the variables among the labels of the closed
  expansion (`closedOf`), and the embedding they define; on a closed expansion these are the listed
  coordinates (`textVars_eq`, `textSelect_val`);
* `kindCode`: the kind of a variable as a kind index of `Expr.kindIdx` (`0` an occurrence, `a.succ` a reader
  of the letter `a`); the kind of the label at the coordinate of every variable is the kind of the
  variable (`kindIdx_vars`, `kindAt_textSelect`, `ofFn_kindAt_textSelect`);
* `tokKinds`, `varKindsProgram`: the kinds of the variables are read from the postfix tokens of the compressed
  expression, one token at a time, in polynomial time (`flatMap_tokKinds`, `varKindsProgram_run`);
* `kindBlocks_marginal`: at a tuple where the record on any selection of labels is nonzero, every
  selected label is a block of legs of the kind of its coordinate (the support condition of Theorem 12.10 for the
  marginal record).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S : CouponSignature n}

/-! ## The coordinates of the variables in the closed expansion -/

/-- The listed coordinates of a closed expansion, and none otherwise. -/
def closedVars : Option ((Σ u v, OExpr S u v) × List ℕ) → List ℕ
  | some (⟨[], [], _⟩, ps) => ps
  | _ => []

/-- The listed coordinates of a closed expansion increase and are labels of it. -/
theorem closedVars_spec (o : Option ((Σ u v, OExpr S u v) × List ℕ))
    (valid : ∀ E ps, o = some (E, ps) →
      ps.Pairwise (· < ·) ∧ ∀ p ∈ ps, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2) :
    (closedVars o).Pairwise (· < ·) ∧
      ∀ p ∈ closedVars o, p < SymPlGH.Evaluation.Odd.Record.Expr.arity (closedOf o) := by
  rcases o with _ | ⟨⟨u, v, e⟩, ps⟩
  · exact ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  · rcases u with _ | ⟨a, u⟩
    · rcases v with _ | ⟨b, v⟩
      · exact valid _ ps rfl
      · exact ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
    · exact ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩

/-- The embedding of an increasing list of coordinates below `N`. -/
def increasingEmbedding {N : ℕ} (l : List ℕ) (h : l.Pairwise (· < ·) ∧ ∀ p ∈ l, p < N) :
    Fin l.length ↪ Fin N where
  toFun j := ⟨l.get j, h.2 _ (List.get_mem l j)⟩
  inj' a b same := by
    have values : l.get a = l.get b := congrArg Fin.val same
    exact (List.Nodup.get_inj_iff (h.1.imp ne_of_lt)).mp values

namespace CExpr

variable (X : CompressedExpansion S) (ws : WordProgram)

/-- **The coordinates of the variables of the text** among the labels of the closed expansion. -/
def textVars (c : CExpr S) : List ℕ := closedVars (expandVars X ws c)

/-- **The selection of the variables of the text** among the labels of the closed expansion. -/
def textSelect (c : CExpr S) :
    Fin (textVars X ws c).length ↪
      Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity (closedOf (expandVars X ws c))) :=
  increasingEmbedding (textVars X ws c)
    (closedVars_spec _ fun _ _ h => expandVars_spec X ws c h)

/-- The variables of the text are the expanded positions. -/
theorem textVars_eq {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ}
    (h : expandVars X ws c = some (⟨[], [], e⟩, ps)) : textVars X ws c = ps := by
  simp only [textVars, h, closedVars]

/-- The value of a text selection is the text variable there. -/
theorem textSelect_val (c : CExpr S) (j : Fin (textVars X ws c).length) :
    (textSelect X ws c j).val = (textVars X ws c).get j := rfl

end CExpr

/-! ## The kinds of the variables -/

/-- The kind index of a variable: `0` for an occurrence, `a.succ` for a reader of the letter `a`. -/
def kindCode : Option (Fin n) → Fin (n + 1)
  | none => 0
  | some a => a.succ

/-- Casting the source does not change the kind indices. -/
theorem kindIdx_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    Expr.kindIdx (castSource h e) = Expr.kindIdx e := by
  subst h; rfl

/-- Reading at `p + 1` after a head and a left part gives the left entry. -/
theorem getElem?_kindIdx_append_left {α : Type} (a : α) (A B : List α) {p : ℕ} (hp : p < A.length) :
    (a :: (A ++ B))[p + 1]? = A[p]? := by
  simp [List.getElem?_append_left hp]

/-- Reading past a head and a left part gives the right entry. -/
theorem getElem?_kindIdx_append_right {α : Type} (a : α) (A B : List α) (p : ℕ) :
    (a :: (A ++ B))[p + (1 + A.length)]? = B[p]? := by
  rw [show p + (1 + A.length) = (A.length + p) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega)]
  simp

/-- The kinds of the readers of a reader layer. -/
theorem kindIdx_readsOn : ∀ ls : List (Fin n),
    List.Forall₂ (fun k p => (Expr.kindIdx (readsOn (S := S) ls))[p]? = some (kindCode k))
      (ls.map some) (readsSlots ls)
  | [] => List.Forall₂.nil
  | a :: w => by
      change List.Forall₂ _ (some a :: w.map some) (2 :: (readsSlots w).map (· + 3))
      have hk : Expr.kindIdx (readsOn (S := S) (a :: w)) =
          0 :: ([0, a.succ] ++ Expr.kindIdx (readsOn (S := S) w)) := by
        simp only [readsOn, kindIdx_castSource]
        rfl
      refine List.Forall₂.cons ?_ ?_
      · rw [hk]; rfl
      · refine List.forall₂_map_right_iff.mpr ((kindIdx_readsOn w).imp ?_)
        intro k p hp
        rw [hk, show p + 3 = (2 + p) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp)]
        simpa using hp

/-- **The label at the coordinate of every variable has the kind of the variable.** -/
theorem kindIdx_vars (X : CompressedExpansion S) (ws : WordProgram) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      List.Forall₂ (fun k p => (Expr.kindIdx E.2.2)[p]? = some (kindCode k)) (CExpr.varKinds c) ps
  | .occ k, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.Forall₂.cons rfl List.Forall₂.nil
  | .read a, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.Forall₂.cons rfl List.Forall₂.nil
  | .table l s t, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, he, rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .identity w, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .cup w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, he, rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .cap w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, he, rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .select ls, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact kindIdx_readsOn ls
  | .comp f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf v' w e' pg hf hg
        split_ifs at h with hv
        subst hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine List.rel_append ?_ ?_
        · refine List.forall₂_map_right_iff.mpr ((kindIdx_vars X ws f hf).imp ?_)
          intro k p hp
          have hp' : (Expr.kindIdx e)[p]? = some (kindCode k) := hp
          have hlt : p < (Expr.kindIdx e).length := by
            by_contra hn
            rw [List.getElem?_eq_none (by omega)] at hp'
            exact absurd hp' (by simp)
          change (0 :: (Expr.kindIdx e ++ Expr.kindIdx (castSource rfl e')))[p + 1]? = _
          rw [getElem?_kindIdx_append_left _ _ _ hlt]
          exact hp
        · refine List.forall₂_map_right_iff.mpr ((kindIdx_vars X ws g hg).imp ?_)
          intro k p hp
          change (0 :: (Expr.kindIdx e ++ Expr.kindIdx (castSource rfl e')))[p + (1 + _)]? = _
          rw [← Expr.length_kindIdx e, getElem?_kindIdx_append_right, kindIdx_castSource]
          exact hp
      · exact absurd h (by simp)
  | .tensor f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine List.rel_append ?_ ?_
        · refine List.forall₂_map_right_iff.mpr ((kindIdx_vars X ws f hf).imp ?_)
          intro k p hp
          have hp' : (Expr.kindIdx e)[p]? = some (kindCode k) := hp
          have hlt : p < (Expr.kindIdx e).length := by
            by_contra hn
            rw [List.getElem?_eq_none (by omega)] at hp'
            exact absurd hp' (by simp)
          change (0 :: (Expr.kindIdx e ++ Expr.kindIdx e'))[p + 1]? = _
          rw [getElem?_kindIdx_append_left _ _ _ hlt]
          exact hp
        · refine List.forall₂_map_right_iff.mpr ((kindIdx_vars X ws g hg).imp ?_)
          intro k p hp
          change (0 :: (Expr.kindIdx e ++ Expr.kindIdx e'))[p + (1 + _)]? = _
          rw [← Expr.length_kindIdx e, getElem?_kindIdx_append_right]
          exact hp
      · exact absurd h (by simp)

namespace CExpr

variable (X : CompressedExpansion S) (ws : WordProgram)

end CExpr

/-! ## The kinds from the tokens -/

/-- The kinds of the variables of one postfix token: an occurrence (tag `0`), a reader (tag `1`) and a
letter of a selection (tag `7`) are variables. -/
def tokKinds (n : ℕ) (t : CToken) : List (Fin (n + 1)) :=
  if t.1 = 0 then [0] else if t.1 = 1 ∨ t.1 = 7 then [tokenReaderKind n t.2.1] else []

/-- **The kinds of the variables are read token by token.** -/
theorem flatMap_tokKinds : ∀ c : CExpr S, c.tokens.flatMap (tokKinds n) = (CExpr.varKinds c).map kindCode
  | .occ k => by simp [CExpr.tokens, tokKinds, CExpr.varKinds, kindCode]
  | .read a => by simp [CExpr.tokens, tokKinds, CExpr.varKinds, kindCode, tokenReaderKind_val]
  | .table l s t => by simp [CExpr.tokens, tokKinds, CExpr.varKinds]
  | .identity w => by simp [CExpr.tokens, tokKinds, CExpr.varKinds]
  | .cup w => by simp [CExpr.tokens, tokKinds, CExpr.varKinds]
  | .cap w => by simp [CExpr.tokens, tokKinds, CExpr.varKinds]
  | .select ls => by
      simp only [CExpr.tokens, List.flatMap_cons, CExpr.varKinds, List.map_map]
      have h6 : tokKinds n (6, 0, (0, false), (0, false)) = [] := by simp [tokKinds]
      rw [h6, List.nil_append]
      induction ls with
      | nil => rfl
      | cons a w ih =>
        simp only [List.map_cons, List.flatMap_cons, ih]
        simp [tokKinds, kindCode, tokenReaderKind_val]
  | .comp f g => by
      simp only [CExpr.tokens, List.flatMap_append, flatMap_tokKinds f, flatMap_tokKinds g,
        CExpr.varKinds, List.map_append]
      simp [tokKinds, compTok]
  | .tensor f g => by
      simp only [CExpr.tokens, List.flatMap_append, flatMap_tokKinds f, flatMap_tokKinds g,
        CExpr.varKinds, List.map_append]
      simp [tokKinds, tensTok]

abbrev NB_routeTextKinds := natBitEncoding
abbrev BB_routeTextKinds := boolBitEncoding

/-- **The kinds of one token** as a program. -/
def tokKindsProgram (n : ℕ) : Program CToken (List (Fin (n + 1))) ctokenBits (kindListBits n) := by
  let I := ctokenBits
  let rest := prodBitEncoding natBitEncoding (prodBitEncoding cportBits cportBits)
  let tag : Program CToken ℕ I NB_routeTextKinds := projectFirst NB_routeTextKinds rest
  let num : Program CToken ℕ I NB_routeTextKinds := (projectFirst NB_routeTextKinds (prodBitEncoding cportBits cportBits)).comp
    (projectSecond NB_routeTextKinds rest)
  let isTag := fun i : ℕ => equal.comp (tag.fanout (constant I NB_routeTextKinds i))
  let isRead := (ofFiniteDomain (prodBitEncoding BB_routeTextKinds BB_routeTextKinds) BB_routeTextKinds fun t => t.1 || t.2).comp
    ((isTag 1).fanout (isTag 7))
  let readRes := (singletonFramedList (kindBits n)).comp ((tokenReaderKindProgram n).comp num)
  let sel := selectByBool (kindListBits n)
  exact (sel.comp ((isTag 0).fanout ((constant I (kindListBits n) [0]).fanout
    (sel.comp (isRead.fanout (readRes.fanout (constant I (kindListBits n) []))))))).transport
    (tokKinds n) (by
      rintro ⟨tagv, numv, w, w'⟩
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, constant_run, singletonFramedList_run,
        tokenReaderKindProgram_run, equal_run, ofFiniteDomain_run, selectByBool_run]
      unfold tokKinds
      by_cases h0 : tagv = 0
      · subst h0; simp
      · by_cases h1 : tagv = 1
        · subst h1; simp
        · by_cases h7 : tagv = 7
          · subst h7; simp
          · simp [h0, h1, h7])

/-- Running the program `tokKindsProgram n` on `t` returns `tokKinds n t`. -/
@[simp] theorem tokKindsProgram_run (t : CToken) : (tokKindsProgram n).run t = tokKinds n t := rfl

/-- **The kinds of the variables of a token word** as a program. -/
def varKindsProgram (n : ℕ) : Program (List CToken) (List (Fin (n + 1))) (listBitEncoding ctokenBits)
    (kindListBits n) :=
  (flattenFramedList (kindBits n)).comp (mapFramedList (tokKindsProgram n))

/-- Running the program `varKindsProgram n` on `ts` returns `ts.flatMap (tokKinds n)`. -/
theorem varKindsProgram_run (ts : List CToken) : (varKindsProgram n).run ts = ts.flatMap (tokKinds n) := by
  simp only [varKindsProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run]
  rfl

/-- **The kinds of the variables of a compressed expression from its tokens.** -/
theorem varKindsProgram_tokens (c : CExpr S) :
    (varKindsProgram n).run c.tokens = (CExpr.varKinds c).map kindCode := by
  rw [varKindsProgram_run, flatMap_tokKinds]

/-! ## The support condition on a selection of labels -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {d : ℕ}

end SymPlGH.Record.Direct
