module

public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchWalk
public import SymPlGH.Paper.Section14RecordPlusDecoRunMarkers

/-!
# The leaves of `D⁺` for the search, as programs (Section 14.10, Lemma 14.47; Lemma 14.23)

The search reads the leaves of the expansion `D⁺` from its tokens: each leaf with its token, the variable of its
first reader and its number of variables (`searchLeaves`, `leafInfo_eq`). From them, and from the lengths of the words,
come the letters of the readers (`varLetters_info`), the residual letters (`resLetters_info`; the places of a port at
the program of the expansion need three levels, `resPos_plus_three`), the free selections (one pass with a stack over
the tokens, `frees_fold`) and the seeds of the search (`seedsOf_info`). All of them are programs (`leafInfoP`,
`varLettersP`, `resLettersP`, `freesP`, `seedsOfP`, with their `_run` lemmas); the pass is one fold whose state
grows by at most one leaf number per token (`freeStep_size`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run andP andP_run wordNodeCodeProgram
  wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run enumProgram enumProgram_run idxsProgram idxsProgram_run flatMapWithProgram flatMapWithProgram_run memP memP_run wordLens
  word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run leP leP_run notP notP_run addP addP_run subP subP_run optCaseE optCaseE_run)

/-! ## The leaves with their variables -/

section Info

variable {n : ℕ} {S : CouponSignature n}

/-- A leaf for the search: its number, its token, the variable of its first reader and its number of variables. -/
abbrev LInfo := ℕ × CToken × ℕ × ℕ

/-- **The leaves of an expression from its tokens**, with their variables. -/
def searchLeaves (ts : List CToken) : List LInfo :=
  (ts.filter isLeafTok).mapIdx fun o t => (o, t, varTokFrom ts 0 o, varTokFrom ts 0 (o + 1) - varTokFrom ts 0 o)

theorem sum_nVars_leaves : ∀ (c : CExpr S) (o : ℕ), ((leavesFrom c o).map fun e => nVars e.2).sum = nVars c
  | .comp f g, o => by
      simp [leavesFrom, sum_nVars_leaves f, sum_nVars_leaves g, nVars, SymPlGH.Record.Direct.CExpr.varKinds]
  | .tensor f g, o => by
      simp [leavesFrom, sum_nVars_leaves f, sum_nVars_leaves g, nVars, SymPlGH.Record.Direct.CExpr.varKinds]
  | .occ _, _ | .read _, _ | .select _, _ | .table _ _ _, _ | .identity _, _ | .cup _, _ | .cap _, _ => by
      simp [leavesFrom]

theorem sum_filter_succ {α : Type} (f : α → ℕ) : ∀ (l : List (ℕ × α)), (l.map Prod.fst).Nodup → ∀ e ∈ l,
    ((l.filter fun x => decide (x.1 < e.1 + 1)).map fun x => f x.2).sum =
      ((l.filter fun x => decide (x.1 < e.1)).map fun x => f x.2).sum + f e.2
  | [], _, e, h => by simp at h
  | a :: l, hnd, e, he => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      obtain ⟨ha, hnd⟩ := hnd
      rcases List.mem_cons.mp he with rfl | he
      · have hc : ∀ x ∈ l, decide (x.1 < e.1 + 1) = decide (x.1 < e.1) := by
          intro x hx
          have : x.1 ≠ e.1 := fun h => ha ⟨x, hx, h⟩
          by_cases h : x.1 < e.1 <;> simp [h] <;> omega
        rw [List.filter_cons, List.filter_cons, List.filter_congr hc]
        simp only [show e.1 < e.1 + 1 from by omega, decide_true, ↓reduceIte, lt_irrefl, decide_false,
          Bool.false_eq_true, List.map_cons, List.sum_cons]
        omega
      · have hne : a.1 ≠ e.1 := fun h => ha ⟨e, he, h.symm⟩
        have ih := sum_filter_succ f l hnd e he
        rw [List.filter_cons, List.filter_cons]
        by_cases h : a.1 < e.1
        · simp only [show a.1 < e.1 + 1 by omega, h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
          omega
        · simp only [show ¬ a.1 < e.1 + 1 by omega, h, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

theorem leaves_nodup (c : CExpr S) : ((leavesFrom c 0).map Prod.fst).Nodup := by
  rw [leaves_fst]; exact List.nodup_range'

/-- **The variable after a leaf** is the variable of the leaf and its number of variables. -/
theorem varIndex_succ (c : CExpr S) (e : ℕ × CExpr S) (he : e ∈ leavesFrom c 0) :
    varIndex c (e.1 + 1) = varIndex c e.1 + nVars e.2 := by
  unfold varIndex
  exact sum_filter_succ (fun d => (CExpr.varKinds d).length) _ (leaves_nodup c) e he

/-- The letters of the readers of a leaf, from the variable `vb` of its first reader. -/
def leafVars (o vb : ℕ) : CExpr S → List ((ℕ × ℕ) × ℕ)
  | .read _ => [((o, 1), vb)]
  | .select ls => (List.range ls.length).map fun j => ((o, ls.length + j), vb + j)
  | _ => []

theorem sum_filter_lt_of_le {α : Type} (f : α → ℕ) (l : List (ℕ × α)) (m : ℕ) (h : ∀ x ∈ l, m ≤ x.1) :
    ((l.filter fun x => decide (x.1 < m)).map fun x => f x.2).sum = 0 := by
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by have := h x hx; simp; omega)]; rfl

theorem sum_filter_lt_of_ge {α : Type} (f : α → ℕ) (l : List (ℕ × α)) (m : ℕ) (h : ∀ x ∈ l, x.1 < m) :
    ((l.filter fun x => decide (x.1 < m)).map fun x => f x.2).sum = (l.map fun x => f x.2).sum := by
  rw [List.filter_eq_self.mpr (fun x hx => by simpa using h x hx)]

/-- **The letters of the readers, leaf by leaf.** -/
theorem varLetters_leaves : ∀ (c : CExpr S) (vb o : ℕ), varLetters c vb o =
    (leavesFrom c o).flatMap fun e =>
      leafVars e.1 (vb + (((leavesFrom c o).filter fun x => decide (x.1 < e.1)).map fun x => nVars x.2).sum) e.2
  | .comp f g, vb, o | .tensor f g, vb, o => by
      simp only [varLetters, leavesFrom, List.flatMap_append, varLetters_leaves f, varLetters_leaves g]
      congr 1
      · apply List.flatMap_congr
        intro e he
        have hb := leavesFrom_fst_bounds f o he
        rw [List.filter_append, List.map_append, List.sum_append,
          sum_filter_lt_of_le (fun d => nVars d) (leavesFrom g (o + leafCount f)) e.1
            (fun x hx => by have := leavesFrom_fst_bounds g _ hx; omega), Nat.add_zero]
      · apply List.flatMap_congr
        intro e he
        have hb := leavesFrom_fst_bounds g _ he
        rw [List.filter_append, List.map_append, List.sum_append,
          sum_filter_lt_of_ge (fun d => nVars d) (leavesFrom f o) e.1
            (fun x hx => by have := leavesFrom_fst_bounds f o hx; omega)]
        have := sum_nVars_leaves f o
        rw [this, Nat.add_assoc]
  | .occ _, vb, o | .read _, vb, o | .select _, vb, o | .table _ _ _, vb, o | .identity _, vb, o
  | .cup _, vb, o | .cap _, vb, o => by simp [varLetters, leavesFrom, leafVars]

/-- **The leaves with their variables, from the tokens.** -/
theorem leafInfo_eq (c : CExpr S) : searchLeaves c.tokens =
    (leavesFrom c 0).map fun e => (e.1, nodeTok e.2, varIndex c e.1, nVars e.2) := by
  apply List.ext_getElem?
  intro k
  have ht := leafTok_getElem c k
  simp only [searchLeaves, List.getElem?_mapIdx, List.getElem?_map, ← ht, Option.map_map]
  cases hk : (leavesFrom c 0)[k]? with
  | none => rfl
  | some e =>
      have hmem := List.mem_of_getElem? hk
      have hfk : e.1 = k := by
        have := congrArg (fun l => l[k]?) (leaves_fst c)
        have hlt : k < (leavesFrom c 0).length := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.getElem?_map, hk, Option.map_some, List.getElem?_range' hlt] at this
        simpa using this
      have hs := varIndex_succ c e hmem
      rw [hfk] at hs
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Prod.mk.injEq]
      refine ⟨hfk.symm, trivial, ?_, ?_⟩
      · rw [← varIndex_tokens, hfk]
      · rw [← varIndex_tokens, ← varIndex_tokens, hs]; omega

end Info

/-! ## The letters of the readers -/

/-- **The letters of the readers of a leaf, from its token.** -/
def leafVarsT (q : LInfo) : List ((ℕ × ℕ) × ℕ) :=
  if q.2.1.1 = 1 then [((q.1, 1), q.2.2.1)]
  else if q.2.1.1 = 6 then (List.range q.2.2.2).map fun j => ((q.1, q.2.2.2 + j), q.2.2.1 + j) else []

section VarInfo

variable {n : ℕ} {S : CouponSignature n}

theorem leafVars_tok (o vb : ℕ) (d : CExpr S) (h1 : ∀ f g, d ≠ .comp f g) (h2 : ∀ f g, d ≠ .tensor f g) :
    leafVars o vb d = leafVarsT (o, nodeTok d, vb, nVars d) := by
  cases d with
  | comp f g => exact absurd rfl (h1 f g)
  | tensor f g => exact absurd rfl (h2 f g)
  | select ls => simp [leafVars, leafVarsT, nodeTok, CExpr.tokens, nVars, SymPlGH.Record.Direct.CExpr.varKinds]
  | _ => simp [leafVars, leafVarsT, nodeTok, CExpr.tokens]

/-- **The letters of the readers from the leaves with their variables.** -/
theorem varLetters_info (c : CExpr S) : (searchLeaves c.tokens).flatMap leafVarsT = varLetters c 0 0 := by
  rw [varLetters_leaves, leafInfo_eq, List.flatMap_map]
  apply List.flatMap_congr
  intro e he
  obtain ⟨n1, n2⟩ := leaf_not_comp c 0 e he
  rw [leafVars_tok _ _ _ n1 n2, Nat.zero_add]
  rfl

end VarInfo

/-! ## The residual letters -/

section Three

variable {P : PlusData} (Cat : PlusCatalogue P) (w : WordProgram)

/-- The places of a word from letter nodes from `n0` on, at the program of the expansion. -/
abbrev resPosPlus (u a : ℕ) : List ℕ := resPos (Cat.plusProgram w) (Cat.n0 w) u a

theorem resPos_plus_one (a u v : ℕ) (ha : a < Cat.n1 w) (hu : 1 ≤ u) (hv : 1 ≤ v) : resPosPlus Cat w u a = resPosPlus Cat w v a := by
  obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  simp only [resPosPlus, resPos]
  by_cases h0 : a < Cat.n0 w
  · simp [h0]
  simp only [h0, ite_false]
  rcases getD_low_ge Cat w a (by omega) ha with h | ⟨c, o, h⟩ <;> rw [h]

theorem resPos_plus_two (a u v : ℕ) (ha : a < 2 * Cat.n1 w) (hu : 2 ≤ u) (hv : 2 ≤ v) :
    resPosPlus Cat w u a = resPosPlus Cat w v a := by
  by_cases hn1 : a < Cat.n1 w
  · exact resPos_plus_one Cat w a u v hn1 (by omega) (by omega)
  obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  have h0 : ¬ a < Cat.n0 w := by have := n0_lt_n1_plus Cat w; omega
  simp only [resPosPlus, resPos, h0, ite_false]
  have hq : a - Cat.n1 w < Cat.n1 w := by omega
  have hd := Cat.getD_dual w (a - Cat.n1 w) hq
  rw [show Cat.n1 w + (a - Cat.n1 w) = a by omega] at hd
  rw [hd]
  have e := resPos_plus_one Cat w (a - Cat.n1 w) u v hq (by omega) (by omega)
  simp only [resPosPlus] at e
  simp only [e]

theorem resPos_plus_fuel (a u v : ℕ) (hu : Cat.plusRank w a ≤ u) (hv : Cat.plusRank w a ≤ v) :
    resPosPlus Cat w u a = resPosPlus Cat w v a := by
  unfold PlusCatalogue.plusRank at hu hv
  by_cases hn2 : a < 2 * Cat.n1 w
  · by_cases hn1 : a < Cat.n1 w
    · simp only [hn1, ite_true] at hu hv
      exact resPos_plus_one Cat w a u v hn1 hu hv
    · simp only [hn1, hn2, ite_true, ite_false] at hu hv
      exact resPos_plus_two Cat w a u v hn2 hu hv
  simp only [hn2, ite_false] at hu hv
  have hn1 : ¬ a < Cat.n1 w := by omega
  simp only [hn1, ite_false] at hu hv
  obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  have h0 : ¬ a < Cat.n0 w := by have := n0_lt_n1_plus Cat w; omega
  simp only [resPosPlus, resPos, h0, ite_false]
  rcases getD_high_cat Cat w a (by omega) with h | ⟨x, y, h, hx, hy⟩
  · rw [h]
  · rw [h]
    have ex := resPos_plus_two Cat w x u v hx (by omega) (by omega)
    have ey := resPos_plus_two Cat w y u v hy (by omega) (by omega)
    simp only [resPosPlus] at ex ey
    simp only [ex, ey]

/-- **The places of a word from letter nodes from `n0` on, at the program of the expansion, need three levels.** -/
theorem resPos_plus_three (a : ℕ) :
    resPos (Cat.plusProgram w) (Cat.n0 w) (a + 1) a = resPos (Cat.plusProgram w) (Cat.n0 w) 3 a := by
  have h1 : 1 ≤ Cat.n1 w := by unfold PlusCatalogue.n1; omega
  apply resPos_plus_fuel
  · unfold PlusCatalogue.plusRank; split_ifs <;> omega
  · unfold PlusCatalogue.plusRank; split_ifs <;> omega

end Three

/-- The listed places of a port, with three levels. -/
def portRes3 (ws : WordProgram) (n0 : ℕ) (p : ℕ × Bool) : List ℕ :=
  (resPos ws n0 3 p.1).map fun q => if p.2 then (ws.word p.1).length - 1 - q else q

/-- **The residual letters of a leaf, from its token**, with three levels for the places of its ports. -/
def leafResT (ws : WordProgram) (lens : List ℕ) (n0 : ℕ) (q : LInfo) : List (ℕ × ℕ) :=
  if q.2.1.1 = 1 then [(q.1, 0), (q.1, 1)]
  else if q.2.1.1 = 6 then (List.range (q.2.2.2 + q.2.2.2)).map fun j => (q.1, j)
  else (portsOfTok lens q.2.1).flatMap fun bp => (portRes3 ws n0 bp.2).map fun j => (q.1, bp.1 + j)

section ResInfo

variable {P : PlusData} (Cat : PlusCatalogue P) (w : WordProgram) {n : ℕ} {S : CouponSignature n}

theorem portRes_plus (p : ℕ × Bool) : portRes (Cat.plusProgram w) (Cat.n0 w) p = portRes3 (Cat.plusProgram w) (Cat.n0 w) p := by
  unfold portRes portRes3; rw [resPos_plus_three]

/-- **The residual letters of an expression over the program of the expansion, from the leaves with their
variables.** -/
theorem resLetters_info (c : CExpr S) :
    (searchLeaves c.tokens).flatMap (leafResT (Cat.plusProgram w) (wordLens (Cat.plusProgram w)) (Cat.n0 w)) =
      resLetters (Cat.plusProgram w) (Cat.n0 w) c := by
  rw [leafInfo_eq, List.flatMap_map]
  unfold resLetters
  apply List.flatMap_congr
  intro e he
  obtain ⟨n1, n2⟩ := leaf_not_comp c 0 e he
  have hp := leafPorts_eq (Cat.plusProgram w) c 0 e he
  obtain ⟨o, d⟩ := e
  cases d with
  | comp f g => exact absurd rfl (n1 f g)
  | tensor f g => exact absurd rfl (n2 f g)
  | read a => simp [leafResT, nodeTok, CExpr.tokens]
  | select ls => simp [leafResT, nodeTok, CExpr.tokens, nVars, SymPlGH.Record.Direct.CExpr.varKinds]
  | _ =>
      simp only at hp
      simp only [leafResT, nodeTok, CExpr.tokens, List.headD_cons, hp, portRes_plus] <;> simp

end ResInfo

/-! ## The free selections, by one pass with a stack -/

/-- An entry of the stack of the pass: the kind of a subexpression (`0` a local tensor, `1` a selection, `2` a
selection beside an identity, `3` an identity, `4` any other) and the leaves of its free selections. -/
abbrev FE := ℕ × List ℕ

/-- The default entry. -/
abbrev fe0 : FE := (4, [])

/-- The kind of the leaf of a token. -/
def kindOfTok (t : CToken) : ℕ := if t.1 = 0 then 0 else if t.1 = 6 then 1 else if t.1 = 3 then 3 else 4

/-- A composite of the two entries on top of the stack. -/
def compF (st : List FE) : List FE :=
  let g := st.getD 0 fe0
  let f := st.getD 1 fe0
  (4, f.2 ++ (if f.1 = 0 ∧ (g.1 = 1 ∨ g.1 = 2) then [] else g.2)) :: st.drop 2

/-- A tensor product of the two entries on top of the stack. -/
def tensF (st : List FE) : List FE :=
  let g := st.getD 0 fe0
  let f := st.getD 1 fe0
  (if f.1 = 1 ∧ g.1 = 3 then 2 else 4, f.2 ++ g.2) :: st.drop 2

/-- **One step of the pass** at a token with the number of its leaf. -/
def freeStep (st : List FE) (x : ℕ × CToken) : List FE :=
  if x.2.1 ≤ 6 then (kindOfTok x.2, if x.2.1 = 6 then [x.1] else []) :: st
  else if x.2.1 = 8 then compF st
  else if x.2.1 = 9 then tensF st
  else st

section Frees

variable {n : ℕ} {S : CouponSignature n}

/-- The kind of an expression for the free selections. -/
def kindE : CExpr S → ℕ
  | .occ _ => 0
  | .select _ => 1
  | .identity _ => 3
  | .tensor f g => if kindE f = 1 ∧ kindE g = 3 then 2 else 4
  | _ => 4

theorem selAfterOcc_kind (f g : CExpr S) : selAfterOcc f g = decide (kindE f = 0 ∧ (kindE g = 1 ∨ kindE g = 2)) := by
  cases f <;> cases g <;> simp [selAfterOcc, kindE]
  all_goals rename_i a b
  all_goals cases a <;> cases b <;> simp [selAfterOcc, kindE]
  all_goals split_ifs <;> simp_all

theorem letters_freeFold (o : ℕ) (st : List FE) : ∀ ls : List (Fin n),
    (withLeafIdx o (ls.map CExpr.letterTok)).foldl freeStep st = st
  | [] => rfl
  | a :: ls => by
      simp only [List.map_cons, withLeafIdx, List.foldl_cons]
      rw [show freeStep st (o, CExpr.letterTok a) = st by simp [freeStep, CExpr.letterTok]]
      rw [show (o + if isLeafTok (CExpr.letterTok a) then 1 else 0) = o by simp [isLeafTok, CExpr.letterTok]]
      exact letters_freeFold o st ls

/-- **The pass pushes the kind and the free selections of an expression.** -/
theorem frees_fold : ∀ (c : CExpr S) (o : ℕ) (st : List FE),
    (withLeafIdx o c.tokens).foldl freeStep st = (kindE c, (freeSelects c o).map Prod.fst) :: st
  | .comp f g, o, st => by
      simp only [CExpr.tokens, withLeafIdx_append, List.foldl_append, frees_fold f, countP_leaf_tokens,
        frees_fold g, withLeafIdx, List.foldl_cons, List.foldl_nil]
      simp only [freeStep, compTok, compF, kindE, freeSelects, selAfterOcc_kind]
      simp only [show ¬ (8 ≤ 6) by omega, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
        List.drop_zero, List.map_append]
      split_ifs <;> simp_all
  | .tensor f g, o, st => by
      simp only [CExpr.tokens, withLeafIdx_append, List.foldl_append, frees_fold f, countP_leaf_tokens,
        frees_fold g, withLeafIdx, List.foldl_cons, List.foldl_nil]
      simp [freeStep, tensTok, tensF, kindE, freeSelects]
  | .select ls, o, st => by
      simp only [CExpr.tokens, withLeafIdx, List.foldl_cons]
      rw [show (o + if isLeafTok (6, 0, (0, false), (0, false)) then 1 else 0) = o + 1 by simp [isLeafTok],
        letters_freeFold]
      simp [freeStep, kindOfTok, kindE, freeSelects]
  | .occ _, o, st | .read _, o, st | .table _ _ _, o, st | .identity _, o, st | .cup _, o, st | .cap _, o, st => by
      simp [CExpr.tokens, withLeafIdx, freeStep, kindOfTok, kindE, freeSelects]

/-- **The leaves of the free selections of an expression from its tokens.** -/
theorem frees_tokens (c : CExpr S) :
    (((withLeafIdx 0 c.tokens).foldl freeStep []).headD fe0).2 = (freeSelects c 0).map Prod.fst := by
  rw [frees_fold]; rfl

end Frees

/-! ## The seeds -/

/-- The tuple of a seed: the start, the letter left behind, the current letter, and the tuples of the steps. -/
abbrev SeedC := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List SSC

/-- The tuple of a seed. -/
def seedCode (sd : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List StartStep) : SeedC :=
  (sd.1, sd.2.1, sd.2.2.1, sd.2.2.2.map StartStep.code)

/-- **The seeds at a leaf, from its token.** -/
def leafSeedsT (ws : WordProgram) (lens : List ℕ) (free : List ℕ) (q : LInfo) : List SeedC :=
  if q.2.1.1 = 1 then [((q.1, 1), (q.1, 0), (q.1, 1), []), ((q.1, 1), (q.1, 1), (q.1, 0), [(4, q.1, 0, false)])]
  else if q.2.1.1 = 6 ∧ q.2.2.2 = 1 then ((q.1, 1), (q.1, 0), (q.1, 1), []) ::
      (if q.1 ∈ free then [((q.1, 1), (q.1, 1), (q.1, 0), [(4, q.1, 0, false)])] else [])
  else if q.2.1.1 = 2 ∧ q.2.1.2.2.1.2 = false then
    [((q.1, lens.getD q.2.1.2.2.1.1 0), (q.1, tableContC ws lens q.2.1.2.2.1 (lens.getD q.2.1.2.2.1.1 0) 0),
      (q.1, lens.getD q.2.1.2.2.1.1 0), [])]
  else []

section Seeds

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

theorem leafSeeds_tok (free : List ℕ) (o : ℕ) (vb : ℕ) (d : CExpr R₀.signature) (h1 : ∀ f g, d ≠ .comp f g)
    (h2 : ∀ f g, d ≠ .tensor f g) :
    (leafSeeds ws free (o, d)).map seedCode = leafSeedsT ws (wordLens ws) free (o, nodeTok d, vb, nVars d) := by
  cases d with
  | comp f g => exact absurd rfl (h1 f g)
  | tensor f g => exact absurd rfl (h2 f g)
  | read a => simp [leafSeeds, leafSeedsT, nodeTok, CExpr.tokens, seedCode, StartStep.code]
  | select ls =>
      rcases ls with _ | ⟨a, _ | ⟨b, ls⟩⟩
      · simp [leafSeeds, leafSeedsT, nodeTok, CExpr.tokens, nVars, SymPlGH.Record.Direct.CExpr.varKinds]
      · by_cases hf : o ∈ free <;>
          simp [leafSeeds, leafSeedsT, nodeTok, CExpr.tokens, nVars, SymPlGH.Record.Direct.CExpr.varKinds, hf,
            seedCode, StartStep.code]
      · simp [leafSeeds, leafSeedsT, nodeTok, CExpr.tokens, nVars, SymPlGH.Record.Direct.CExpr.varKinds]
  | table l s t =>
      rcases s with ⟨s1, _ | _⟩ <;>
        simp [leafSeeds, leafSeedsT, nodeTok, CExpr.tokens, seedCode, length_portWordAt_lens, tableCont_eq]
  | _ => simp [leafSeeds, leafSeedsT, nodeTok, CExpr.tokens]

/-- **The seeds of an expression from the leaves with their variables and the free selections.** -/
theorem seedsOf_info (c : CExpr R₀.signature) :
    (seedsOf ws c).map seedCode =
      (searchLeaves c.tokens).flatMap (leafSeedsT ws (wordLens ws) ((freeSelects c 0).map Prod.fst)) := by
  rw [leafInfo_eq, List.flatMap_map, seedsOf, List.map_flatMap]
  apply List.flatMap_congr
  intro e he
  obtain ⟨n1, n2⟩ := leaf_not_comp c 0 e he
  exact leafSeeds_tok ws _ e.1 _ e.2 n1 n2

end Seeds

/-! ## The programs -/

/-- The encoding of a leaf for the search. -/
abbrev LIB : BitEncoding LInfo := prodBitEncoding NB (prodBitEncoding ctokenBits (prodBitEncoding NB NB))

/-- The encoding of an entry of the stack of the pass. -/
abbrev FEB : BitEncoding FE := prodBitEncoding NB LNB

/-- The encoding of the stack of the pass. -/
abbrev FSB : BitEncoding (List FE) := listBitEncoding FEB

/-- The encoding of a seed. -/
abbrev SeedCB : BitEncoding SeedC := prodBitEncoding NNB (prodBitEncoding NNB (prodBitEncoding NNB (listBitEncoding SSCB)))

section Prog

variable {Z : Type} {eZ : BitEncoding Z}

/-- The tokens with the numbers of their leaves, as a program. -/
def withLeafIdxP (toks : Program Z (List CToken) eZ TB) : Program Z (List (ℕ × CToken)) eZ (listBitEncoding lTB) :=
  mapWithProgram (enumProgram toks)
    ((sumP (mapWithProgram (takeP ((projectFirst NB ctokenBits).comp (entProgram _)) (inProgram toks))
        (ifProgram (isLeafTokP (entProgram ctokenBits)) (natProgram 1) (natProgram 0)))).fanout
      ((projectSecond NB ctokenBits).comp (entProgram _)))

theorem withLeafIdxP_run (toks : Program Z (List CToken) eZ TB) (z : Z) :
    (withLeafIdxP toks).run z = withLeafIdx 0 (toks.run z) := by
  rw [withLeafIdx_eq]
  simp only [withLeafIdxP, mapWithProgram_run, enumProgram_run, sumP_run, takeP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, Program.fanout_run, ifProgram_run, isLeafTokP_run, natProgram_run, Nat.zero_add]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx]

/-- **One step of the pass, as a program.** -/
def freeStepP : Program (List FE × (ℕ × CToken)) (List FE) (prodBitEncoding FSB lTB) FSB :=
  let st : Program (List FE × (ℕ × CToken)) (List FE) (prodBitEncoding FSB lTB) FSB := projectFirst FSB lTB
  let x : Program (List FE × (ℕ × CToken)) (ℕ × CToken) (prodBitEncoding FSB lTB) lTB := projectSecond FSB lTB
  let o := (projectFirst NB ctokenBits).comp x
  let t := (projectSecond NB ctokenBits).comp x
  let tg := tagP t
  let g := getDP (natProgram 0) st fe0
  let f := getDP (natProgram 1) st fe0
  let g1 := (projectFirst NB LNB).comp g
  let g2 := (projectSecond NB LNB).comp g
  let f1 := (projectFirst NB LNB).comp f
  let f2 := (projectSecond NB LNB).comp f
  let rest := SymPlGH.Record.Direct.CoreProg.dropP (natProgram 2) st
  ifProgram (leP tg (natProgram 6))
    (EvenProg.consP ((ifProgram (isNatProgram tg 0) (natProgram 0) (ifProgram (isNatProgram tg 6) (natProgram 1) (ifProgram (isNatProgram tg 3) (natProgram 3) (natProgram 4)))).fanout
      (ifProgram (isNatProgram tg 6) (singleProgram o) (constant _ _ []))) st)
    (ifProgram (isNatProgram tg 8)
      (EvenProg.consP ((natProgram 4).fanout (appP f2 (ifProgram (andP (isNatProgram f1 0) (orB (isNatProgram g1 1) (isNatProgram g1 2)))
        (constant _ _ []) g2))) rest)
      (ifProgram (isNatProgram tg 9)
        (EvenProg.consP ((ifProgram (andP (isNatProgram f1 1) (isNatProgram g1 3)) (natProgram 2) (natProgram 4)).fanout (appP f2 g2)) rest)
        st))

theorem freeStepP_run (st : List FE) (x : ℕ × CToken) : freeStepP.run (st, x) = freeStep st x := by
  obtain ⟨o, t⟩ := x
  simp only [freeStepP, freeStep, kindOfTok, compF, tensF, ifProgram_run, leP_run, isNatProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, natProgram_run, tagP, EvenProg.consP_run, Program.fanout_run, singleProgram_run,
    constant_run, appP_run, getDP_run, andP_run, orB, SymPlGH.Record.Direct.CoreProg.dropP_run]
  by_cases h6 : t.1 ≤ 6
  · simp only [h6, decide_true, ↓reduceIte]
    by_cases h0 : t.1 = 0 <;> by_cases h66 : t.1 = 6 <;> by_cases h3 : t.1 = 3 <;> simp_all
  · simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h8 : t.1 = 8
    · simp only [h8, decide_true, ↓reduceIte]
      split_ifs <;> simp_all
    · simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h9 : t.1 = 9
      · simp only [h9, decide_true, ↓reduceIte]
        split_ifs <;> simp_all
      · simp [h9]

theorem natSize_le_four {k : ℕ} (h : k ≤ 4) : NB.size k ≤ 3 :=
  (natBitEncoding_size_mono h).trans natSize_four

theorem fe_size_ge (e : FE) : LNB.size e.2 + 1 ≤ FEB.size e := by
  simp only [FEB, prodBitEncoding_size]; omega

theorem getD2_size (st : List FE) : FSB.size (st.drop 2) + 2 * (FEB.size (st.getD 0 fe0) + 1) +
    2 * (FEB.size (st.getD 1 fe0) + 1) ≤ FSB.size st + 4 * (FEB.size fe0 + 1) := by
  rcases st with _ | ⟨g, _ | ⟨f, rest⟩⟩ <;>
    simp only [FSB, List.drop_nil, List.drop_succ_cons, List.drop_zero, List.getD_nil, List.getD_cons_zero,
      List.getD_cons_succ, listBitEncoding_size_cons'] <;> omega

theorem fe0_size : FEB.size fe0 ≤ 12 := by
  simp only [FEB, fe0, prodBitEncoding_size, lsize_nil]
  have := natSize_le_four (le_refl 4); omega

theorem top_size (k : ℕ) (hk : k ≤ 4) (f g : FE) (rest : List FE) (b : Bool) :
    FSB.size ((k, f.2 ++ (if b then [] else g.2)) :: rest) ≤ FSB.size rest + 2 * (FEB.size g + 1) +
      2 * (FEB.size f + 1) + 16 := by
  have h1 := lsize_append_le NB f.2 (if b then [] else g.2)
  have h2 : LNB.size (if b then [] else g.2) ≤ LNB.size g.2 + 2 := by
    split
    · simp [listBitEncoding_size, listEncodingTokenCount]
    · omega
  have h3 := fe_size_ge g
  have h4 := fe_size_ge f
  have h5 := natSize_le_four hk
  simp only [FSB, listBitEncoding_size_cons', FEB, prodBitEncoding_size] at h3 h4 ⊢
  try simp only [NB, LNB] at *
  omega

theorem compF_size (st : List FE) : FSB.size (compF st) ≤ FSB.size st + 80 := by
  have hd := getD2_size st
  have h0 := fe0_size
  unfold compF
  dsimp only
  have := top_size 4 le_rfl (st.getD 1 fe0) (st.getD 0 fe0) (st.drop 2)
    (decide ((st.getD 1 fe0).1 = 0 ∧ ((st.getD 0 fe0).1 = 1 ∨ (st.getD 0 fe0).1 = 2)))
  simp only [decide_eq_true_eq] at this
  omega

theorem tensF_size (st : List FE) : FSB.size (tensF st) ≤ FSB.size st + 80 := by
  have hd := getD2_size st
  have h0 := fe0_size
  unfold tensF
  dsimp only
  have := top_size (if (st.getD 1 fe0).1 = 1 ∧ (st.getD 0 fe0).1 = 3 then 2 else 4) (by split <;> omega)
    (st.getD 1 fe0) (st.getD 0 fe0) (st.drop 2) false
  simp only [Bool.false_eq_true, ↓reduceIte] at this
  omega

/-- **A step of the pass grows the stack by at most one leaf number.** -/
theorem freeStep_size (st : List FE) (x : ℕ × CToken) : FSB.size (freeStep st x) ≤ FSB.size st + 2 * lTB.size x + 80 := by
  have hx : 2 * NB.size x.1 + 1 ≤ lTB.size x := by simp only [lTB, prodBitEncoding_size]; omega
  by_cases h1 : x.2.1 ≤ 6
  · have hk : kindOfTok x.2 ≤ 4 := by unfold kindOfTok; split_ifs <;> omega
    have h5 := natSize_le_four hk
    have h6 : LNB.size (if x.2.1 = 6 then [x.1] else []) ≤ 2 * NB.size x.1 + 4 := by
      by_cases h : x.2.1 = 6
      · simp only [h, ↓reduceIte, lsize_singleton, le_refl]
      · simp [h, listBitEncoding_size, listEncodingTokenCount]
    have e : freeStep st x = (kindOfTok x.2, if x.2.1 = 6 then [x.1] else []) :: st := by
      unfold freeStep; simp only [h1, ↓reduceIte]
    rw [e, FSB, listBitEncoding_size_cons', FEB, prodBitEncoding_size]
    simp only at h6 ⊢
    omega
  · have hc := compF_size st
    have ht := tensF_size st
    unfold freeStep
    simp only [h1, ↓reduceIte]
    split_ifs <;> omega

/-- **The pass as a program**: the stack after all the tokens with the numbers of their leaves. -/
def freesFoldP (toks : Program Z (List CToken) eZ TB) : Program Z (List FE) eZ FSB :=
  (linFold FSB lTB freeStepP 2 80 (fun st x => by rw [freeStepP_run]; exact freeStep_size st x)).comp
    ((constant _ FSB []).fanout (withLeafIdxP toks))

/-- **The leaves of the free selections, as a program.** -/
def freesP (toks : Program Z (List CToken) eZ TB) : Program Z (List ℕ) eZ LNB :=
  (projectSecond NB LNB).comp (getDP (natProgram 0) (freesFoldP toks) fe0)

theorem freesP_run {n : ℕ} {S : CouponSignature n} (toks : Program Z (List CToken) eZ TB) (c : CExpr S) (z : Z)
    (hc : toks.run z = c.tokens) : (freesP toks).run z = (freeSelects c 0).map Prod.fst := by
  rw [← frees_tokens]
  simp only [freesP, freesFoldP, Program.comp_run, projectSecond_run, getDP_run, natProgram_run, Program.fanout_run,
    constant_run, linFold_run, withLeafIdxP_run, hc, freeStepP_run, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD]
  rw [List.head?_eq_getElem?]

/-- **The leaves with their variables, as a program.** -/
def leafInfoP (toks : Program Z (List CToken) eZ TB) : Program Z (List LInfo) eZ (listBitEncoding LIB) :=
  let o : Program ((ℕ × CToken) × Z) ℕ (prodBitEncoding lTB eZ) NB := (projectFirst NB ctokenBits).comp (entProgram _)
  let vi (k : Program ((ℕ × CToken) × Z) ℕ (prodBitEncoding lTB eZ) NB) := varIndexP (inProgram toks) k
  mapWithProgram (enumProgram (filterWithProgram toks (isLeafTokP (entProgram _))))
    (o.fanout (((projectSecond NB ctokenBits).comp (entProgram _)).fanout
      ((vi o).fanout (subP (vi (addP o (natProgram 1))) (vi o)))))

theorem leafInfoP_run {n : ℕ} {S : CouponSignature n} (toks : Program Z (List CToken) eZ TB) (c : CExpr S) (z : Z)
    (hc : toks.run z = c.tokens) : (leafInfoP toks).run z = searchLeaves c.tokens := by
  simp only [leafInfoP, searchLeaves, mapWithProgram_run, enumProgram_run, filterWithProgram_run, isLeafTokP_run, entProgram_run,
    Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, subP_run, addP_run, natProgram_run]
  have hv : ∀ (a : ℕ × CToken) (k : Program ((ℕ × CToken) × Z) ℕ (prodBitEncoding lTB eZ) NB),
      (varIndexP (inProgram toks) k).run (a, z) = varIndex c (k.run (a, z)) := fun a k => varIndexP_run (inProgram toks) k c (a, z) hc
  simp only [hv, ← varIndex_tokens, hc]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- The positions below a number at most the length of a list, as a program. -/
def rangeLP {A : Type} {eA : BitEncoding A} (k : Program Z ℕ eZ NB) (l : Program Z (List A) eZ (listBitEncoding eA)) :
    Program Z (List ℕ) eZ LNB :=
  (idxsProgram eA).comp (takeP k l)

@[simp] theorem rangeLP_run {A : Type} {eA : BitEncoding A} (k : Program Z ℕ eZ NB)
    (l : Program Z (List A) eZ (listBitEncoding eA)) (z : Z) :
    (rangeLP k l).run z = List.range (min (k.run z) (l.run z).length) := by
  simp [rangeLP, Nat.min_comm]

variable {W : Type} {eW : BitEncoding W} (q : Program W LInfo eW LIB)

/-- The number of a leaf. -/
abbrev qO : Program W ℕ eW NB := (projectFirst NB _).comp q
/-- The token of a leaf. -/
abbrev qT : Program W CToken eW ctokenBits := (projectFirst ctokenBits _).comp ((projectSecond NB _).comp q)
/-- The variable of the first reader of a leaf. -/
abbrev qV : Program W ℕ eW NB := (projectFirst NB NB).comp ((projectSecond ctokenBits _).comp ((projectSecond NB _).comp q))
/-- The number of variables of a leaf. -/
abbrev qN : Program W ℕ eW NB := (projectSecond NB NB).comp ((projectSecond ctokenBits _).comp ((projectSecond NB _).comp q))

/-- **The letters of the readers of a leaf, as a program**, the positions bounded by the length of a list. -/
def leafVarsTP {A : Type} {eA : BitEncoding A} (bl : Program W (List A) eW (listBitEncoding eA)) :
    Program W (List ((ℕ × ℕ) × ℕ)) eW (listBitEncoding (prodBitEncoding NNB NB)) :=
  ifProgram (isNatProgram (tagP (qT q)) 1) (singleProgram (((qO q).fanout (natProgram 1)).fanout (qV q)))
    (ifProgram (isNatProgram (tagP (qT q)) 6)
      (mapWithProgram (rangeLP (qN q) bl) ((((inProgram (qO q)).fanout (addP (inProgram (qN q)) (entProgram NB)))).fanout
        (addP (inProgram (qV q)) (entProgram NB))))
      (constant _ _ []))

theorem leafVarsTP_run {A : Type} {eA : BitEncoding A} (bl : Program W (List A) eW (listBitEncoding eA)) (w : W)
    (hb : (q.run w).2.2.2 ≤ (bl.run w).length) : (leafVarsTP q bl).run w = leafVarsT (q.run w) := by
  unfold leafVarsTP leafVarsT
  simp only [ifProgram_run, isNatProgram_run, tagP, Program.comp_run, projectFirst_run, projectSecond_run, singleProgram_run,
    Program.fanout_run, natProgram_run, mapWithProgram_run, rangeLP_run, Nat.min_eq_left hb, inProgram_run, addP_run, entProgram_run,
    constant_run]
  split_ifs <;> simp_all

end Prog

/-! ## The listed places of a port as a program -/

/-- The right child of a concatenation shifts the places by the first child, when it is earlier. -/
def resShiftP : Program (ℕ × QC) ℕ (prodBitEncoding NB qCB) NB :=
  addP (entProgram NB) (ifProgram (ltP (inProgram chA) (inProgram chQ)) (inProgram (cLen chX chA)) (natProgram 0))

/-- The child of a dual reflects the places. -/
def resReflP : Program (ℕ × QC) ℕ (prodBitEncoding NB qCB) NB :=
  subP (subP (inProgram (cLen chX chA)) (natProgram 1)) (entProgram NB)

/-- The second child of the node of the input. -/
abbrev resChB : Program QC ℕ qCB NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (cCode chX chQ))

/-- **`fuel` levels of `resPos` as a program.** -/
def resPosP : ℕ → Program QC (List ℕ) qCB LNB
  | 0 => constant _ _ []
  | k + 1 =>
      ifProgram (ltP chQ (cN0 chX)) (constant _ _ [])
        (ifProgram (isNatProgram chT 3)
          (appP (ifProgram (ltP chA chQ) ((resPosP k).comp (chA.fanout chX)) (constant _ _ []))
            (ifProgram (ltP resChB chQ) (mapWithProgram ((resPosP k).comp (resChB.fanout chX)) resShiftP) (constant _ _ [])))
          (ifProgram (isNatProgram chT 4)
            (ifProgram (ltP chA chQ) (mapWithProgram ((resPosP k).comp (chA.fanout chX)) resReflP) (constant _ _ []))
            (ifProgram (orB (isNatProgram chT 1) (isNatProgram chT 2)) (singleProgram (natProgram 0)) (constant _ _ []))))

theorem resPosP_run (ws : WordProgram) (n0 : ℕ) (ts : List CToken) :
    ∀ (k P : ℕ), (resPosP k).run (P, (ws, (wordLens ws, (n0, ts)))) = resPos ws n0 k P
  | 0, P => by simp [resPosP, resPos]
  | k + 1, P => by
      have ih := resPosP_run ws n0 ts k
      simp only [resPosP, resPos]
      by_cases h0 : P < n0
      · simp [h0]
      simp only [ifProgram_run, ltP_run, Program.comp_run, projectFirst_run, projectSecond_run, h0, decide_false,
        Bool.false_eq_true, ite_false]
      have hg : ∀ nd : WordNode ℕ ℕ, ws.getD P .empty = nd → ws[P]?.getD .empty = nd := fun nd h => by
        rw [← List.getD_eq_getElem?_getD]; exact h
      cases h : ws.getD P .empty with
      | cat a b =>
          have h' := hg _ h
          simp only [isNatProgram_run, getDP_run, wordNodeCodeProgram_run, h, Direct.wordNodeCode, decide_true,
            ite_true, appP_run, ifProgram_run, ltP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
            projectSecond_run, mapWithProgram_run, ih, constant_run]
          by_cases ha : a < P <;> by_cases hb : b < P <;>
            simp [ha, hb, resShiftP, word_length, h', Direct.wordNodeCode]
      | dual a =>
          have h' := hg _ h
          simp only [isNatProgram_run, getDP_run, wordNodeCodeProgram_run, h, Direct.wordNodeCode]
          by_cases ha : a < P <;>
            simp [ha, resReflP, word_length, ih, h', Direct.wordNodeCode]
      | empty => simp [hg _ h, Direct.wordNodeCode, orB]
      | letter c o => cases o <;> simp [hg _ h, Direct.wordNodeCode, orB]

/-! ## The leaf programs -/

section LeafProg

variable {n : ℕ} {S : CouponSignature n}

theorem nVars_le_tokens : ∀ c : CExpr S, nVars c ≤ c.tokens.length
  | .comp f g | .tensor f g => by
      have := nVars_le_tokens f; have := nVars_le_tokens g
      simp only [nVars, SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens, List.length_append,
        List.length_cons, List.length_nil] at *
      omega
  | .select ls => by simp [nVars, SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens]
  | .occ _ | .read _ | .table _ _ _ | .identity _ | .cup _ | .cap _ => by
      simp [nVars, SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens]

theorem leafInfo_nv_le (c : CExpr S) (q : LInfo) (hq : q ∈ searchLeaves c.tokens) : q.2.2.2 ≤ c.tokens.length := by
  rw [leafInfo_eq] at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  have h1 := le_sum_of_mem_nat (List.mem_map_of_mem (f := fun e : ℕ × CExpr S => nVars e.2) he)
  rw [sum_nVars_leaves] at h1
  exact h1.trans (nVars_le_tokens c)

end LeafProg

section Prog2

variable {W : Type} {eW : BitEncoding W} (cx : Program W CCtx eW CCtxB) (q : Program W LInfo eW LIB)

/-- **The listed places of a port, with three levels, as a program.** -/
def portRes3P (p : Program W (ℕ × Bool) eW PB) : Program W (List ℕ) eW LNB :=
  mapWithProgram ((resPosP 3).comp (((projectFirst NB BB).comp p).fanout cx))
    (ifProgram (inProgram ((projectSecond NB BB).comp p)) (subP (subP (inProgram (cLen cx ((projectFirst NB BB).comp p))) (natProgram 1))
      (entProgram NB)) (entProgram NB))

theorem portRes3P_run (p : Program W (ℕ × Bool) eW PB) (ws : WordProgram) (n0 : ℕ) (ts : List CToken) (w : W)
    (hc : cx.run w = (ws, (wordLens ws, (n0, ts)))) : (portRes3P cx p).run w = portRes3 ws n0 (p.run w) := by
  simp only [portRes3P, portRes3, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, hc,
    resPosP_run, ifProgram_run, inProgram_run, projectSecond_run, subP_run, getDP_run, natProgram_run, entProgram_run, word_length]

/-- **The residual letters of a leaf, as a program**, the positions bounded by the length of a list. -/
def leafResTP {A : Type} {eA : BitEncoding A} (bl : Program W (List A) eW (listBitEncoding eA)) :
    Program W (List (ℕ × ℕ)) eW (listBitEncoding NNB) :=
  ifProgram (isNatProgram (tagP (qT q)) 1)
    (EvenProg.consP ((qO q).fanout (natProgram 0)) (singleProgram ((qO q).fanout (natProgram 1))))
    (ifProgram (isNatProgram (tagP (qT q)) 6)
      (mapWithProgram (rangeLP (addP (qN q) (qN q)) bl) ((inProgram (qO q)).fanout (entProgram NB)))
      (flatMapWithProgram (portsOfTokP (cLens cx) (qT q))
        (mapWithProgram (portRes3P (inProgram cx) ((projectSecond NB PB).comp (entProgram BPB)))
          ((inProgram (inProgram (qO q))).fanout (addP (inProgram ((projectFirst NB PB).comp (entProgram BPB))) (entProgram NB))))))

theorem leafResTP_run {A : Type} {eA : BitEncoding A} (bl : Program W (List A) eW (listBitEncoding eA))
    (ws : WordProgram) (n0 : ℕ) (ts : List CToken) (w : W) (hc : cx.run w = (ws, (wordLens ws, (n0, ts))))
    (hb : (q.run w).2.2.2 + (q.run w).2.2.2 ≤ (bl.run w).length) :
    (leafResTP cx q bl).run w = leafResT ws (wordLens ws) n0 (q.run w) := by
  unfold leafResTP leafResT
  simp only [ifProgram_run, isNatProgram_run, tagP, Program.comp_run, projectFirst_run, projectSecond_run, EvenProg.consP_run,
    singleProgram_run, Program.fanout_run, natProgram_run, mapWithProgram_run, rangeLP_run, addP_run, Nat.min_eq_left hb, inProgram_run,
    entProgram_run, flatMapWithProgram_run, portsOfTokP_run, hc]
  by_cases h1 : (q.run w).2.1.1 = 1
  · simp [h1]
  by_cases h6 : (q.run w).2.1.1 = 6
  · simp [h6]
  simp only [h1, h6, decide_false, Bool.false_eq_true, ↓reduceIte]
  apply List.flatMap_congr
  intro bp _
  rw [portRes3P_run (inProgram cx) _ ws n0 ts (bp, w) hc]
  rfl

/-- **The seeds at a leaf, as a program.** -/
def leafSeedsTP (free : Program W (List ℕ) eW LNB) : Program W (List SeedC) eW (listBitEncoding SeedCB) :=
  let o := qO q
  let s := (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (qT q)))
  let ms := getDP ((projectFirst NB BB).comp s) (cLens cx) 0
  let pr (a b : Program W ℕ eW NB) : Program W (ℕ × ℕ) eW NNB := a.fanout b
  let sd (x y z : Program W (ℕ × ℕ) eW NNB) (l : Program W (List SSC) eW (listBitEncoding SSCB)) :
      Program W SeedC eW SeedCB := x.fanout (y.fanout (z.fanout l))
  let rd : Program W (List SSC) eW (listBitEncoding SSCB) :=
    singleProgram ((natProgram 4).fanout (o.fanout ((natProgram 0).fanout (constant _ BB false))))
  let seed1 := sd (pr o (natProgram 1)) (pr o (natProgram 0)) (pr o (natProgram 1)) (constant _ _ [])
  let seed2 := sd (pr o (natProgram 1)) (pr o (natProgram 1)) (pr o (natProgram 0)) rd
  ifProgram (isNatProgram (tagP (qT q)) 1) (EvenProg.consP seed1 (singleProgram seed2))
    (ifProgram (andP (isNatProgram (tagP (qT q)) 6) (isNatProgram (qN q) 1))
      (EvenProg.consP seed1 (ifProgram (memP o free) (singleProgram seed2) (constant _ _ [])))
      (ifProgram (andP (isNatProgram (tagP (qT q)) 2) (notP ((projectSecond NB BB).comp s)))
        (singleProgram (sd (pr o ms) (pr o (tableContCP (cWs cx) (cLens cx) s ms (natProgram 0))) (pr o ms) (constant _ _ [])))
        (constant _ _ [])))

theorem leafSeedsTP_run (free : Program W (List ℕ) eW LNB) (w : W) :
    (leafSeedsTP cx q free).run w = leafSeedsT (cx.run w).1 (cx.run w).2.1 (free.run w) (q.run w) := by
  rcases hq : q.run w with ⟨o, ⟨tg, l, ⟨s1, s2⟩, ⟨t1, t2⟩⟩, vi, nv⟩
  unfold leafSeedsTP leafSeedsT
  simp only [ifProgram_run, isNatProgram_run, tagP, Program.comp_run, projectFirst_run, projectSecond_run, EvenProg.consP_run,
    singleProgram_run, Program.fanout_run, natProgram_run, constant_run, andP_run, notP_run, memP_run, getDP_run,
    tableContCP_run, hq]
  by_cases h1 : tg = 1
  · simp [h1]
  by_cases h6 : tg = 6 ∧ nv = 1
  · by_cases hm : o ∈ free.run w <;> simp [h1, h6, hm]
  by_cases h2 : tg = 2 ∧ s2 = false
  · simp [h1, h6, h2]
  simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  simp_all

end Prog2

/-! ## The lists of the search as programs -/

section Lists

variable {Z : Type} {eZ : BitEncoding Z} (cx : Program Z CCtx eZ CCtxB)

/-- **The letters of the readers, as a program**, from the context of the chains of the expression. -/
def varLettersP : Program Z (List ((ℕ × ℕ) × ℕ)) eZ (listBitEncoding (prodBitEncoding NNB NB)) :=
  flatMapWithProgram (leafInfoP (cToks cx)) (leafVarsTP (entProgram LIB) (inProgram (cToks cx)))

theorem varLettersP_run {n : ℕ} {S : CouponSignature n} (c : CExpr S) (z : Z) (hc : (cx.run z).2.2.2 = c.tokens) :
    (varLettersP cx).run z = varLetters c 0 0 := by
  rw [← varLetters_info]
  simp only [varLettersP, flatMapWithProgram_run, leafInfoP_run (cToks cx) c z (by simpa using hc)]
  apply List.flatMap_congr
  intro q hq
  rw [leafVarsTP_run (entProgram LIB) (inProgram (cToks cx)) (q, z)]
  · rfl
  · simpa [hc] using leafInfo_nv_le c q hq

/-- **The residual letters, as a program**, from the context of the chains of the expression. -/
def resLettersP : Program Z (List (ℕ × ℕ)) eZ (listBitEncoding NNB) :=
  flatMapWithProgram (leafInfoP (cToks cx)) (leafResTP (inProgram cx) (entProgram LIB) (inProgram (appP (cToks cx) (cToks cx))))

theorem resLettersP_run {P : PlusData} (Cat : PlusCatalogue P) (w : WordProgram) {n : ℕ} {S : CouponSignature n}
    (c : CExpr S) (z : Z) (hc : cx.run z = cctxOf (Cat.plusProgram w) c (Cat.n0 w)) :
    (resLettersP cx).run z = resLetters (Cat.plusProgram w) (Cat.n0 w) c := by
  rw [← resLetters_info]
  have ht : (cToks cx).run z = c.tokens := by simp [hc, cctxOf]
  simp only [resLettersP, flatMapWithProgram_run, leafInfoP_run (cToks cx) c z ht]
  apply List.flatMap_congr
  intro q hq
  rw [leafResTP_run (inProgram cx) (entProgram LIB) (inProgram (appP (cToks cx) (cToks cx))) (Cat.plusProgram w) (Cat.n0 w) c.tokens
    (q, z) (by simpa [cctxOf] using hc)]
  · rfl
  · have := leafInfo_nv_le c q hq
    simp only [inProgram_run, appP_run, ht, List.length_append, entProgram_run]
    omega

/-- **The seeds of the search, as a program**, from the context of the chains of the expression. -/
def seedsOfP : Program Z (List SeedC) eZ (listBitEncoding SeedCB) :=
  flatMapWithProgram (leafInfoP (cToks cx)) (leafSeedsTP (inProgram cx) (entProgram LIB) (inProgram (freesP (cToks cx))))

theorem seedsOfP_run {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)
    (c : CExpr R₀.signature) (n0 : ℕ) (z : Z) (hc : cx.run z = cctxOf ws c n0) :
    (seedsOfP cx).run z = (seedsOf ws c).map seedCode := by
  rw [seedsOf_info]
  have ht : (cToks cx).run z = c.tokens := by simp [hc, cctxOf]
  simp only [seedsOfP, flatMapWithProgram_run, leafInfoP_run (cToks cx) c z ht]
  apply List.flatMap_congr
  intro q _
  rw [leafSeedsTP_run]
  simp only [inProgram_run, entProgram_run, freesP_run (cToks cx) c z ht, hc, cctxOf]

end Lists

end SymPlGH.Paper.Section14Record
