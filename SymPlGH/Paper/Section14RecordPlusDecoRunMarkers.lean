module

public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs

/-!
# The markers and the variables of a compressed expression, from its tokens (Section 14.10)

The markers of a compressed expression (`markers`) are the tokens of its table entries that cross a dualized port with
itself, with the numbers of their leaves (`markers_tokens`). The variable of the leaf `o` (`varIndex`) is the number of
the tokens of variables (local tensors, readers and the letters of selections) whose leaf comes before `o`
(`varIndex_tokens`): the leaf of a token is the number of tokens of leaves up to it, less one. Both are computed by
programs on the tokens (`markersP`, `varIndexP`).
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
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run leP leP_run notP notP_run addP addP_run)

section Toks

variable {n : ℕ} {S : CouponSignature n}

/-! ## The markers -/

/-- The marker of the token of a word node at the leaf `o`: a table entry crossing a dualized port with itself. -/
def markerT (e : ℕ × ℕ × CToken) : Option (ℕ × ℕ × (ℕ × Bool)) :=
  if e.2.2.1 = 2 ∧ e.2.2.2.2.1.2 = true ∧ e.2.2.2.2.2.2 = true ∧ e.2.2.2.2.1 = e.2.2.2.2.2 then
    some (e.2.1, e.2.2.2.1, e.2.2.2.2.1)
  else none

/-- The marker of a leaf. -/
def markerOf (e : ℕ × CExpr S) : Option (ℕ × ℕ × (ℕ × Bool)) :=
  match e.2 with
  | .table l s t => if s.2 && t.2 && s == t then some (e.1, l, s) else none
  | _ => none

theorem markers_eq_leaves (c : CExpr S) : markers c = (leavesFrom c 0).filterMap markerOf := rfl

/-- The markers of the leaves are those of the word nodes. -/
theorem leaves_markers_wordNodes : ∀ (c : CExpr S) (off o : ℕ),
    (leavesFrom c o).filterMap markerOf = (wordNodesFrom c off o).filterMap fun e => markerOf (e.2.1, e.2.2)
  | .comp f g, off, o => by
      simp only [leavesFrom, wordNodesFrom, List.filterMap_append, leaves_markers_wordNodes f off o,
        leaves_markers_wordNodes g (off + nWord f) (o + leafCount f)]
  | .tensor f g, off, o => by
      simp only [leavesFrom, wordNodesFrom, List.filterMap_append, leaves_markers_wordNodes f off o,
        leaves_markers_wordNodes g (off + nWord f) (o + leafCount f)]
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl

theorem markerT_nodeTok : ∀ (c : CExpr S) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
    markerT (e.1, e.2.1, nodeTok e.2.2) = markerOf (e.2.1, e.2.2)
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact markerT_nodeTok f _ _ e h
      · exact markerT_nodeTok g _ _ e h
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact markerT_nodeTok f _ _ e h
      · exact markerT_nodeTok g _ _ e h
  | .table l s t, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he
      simp only [markerT, markerOf, nodeTok, CExpr.tokens, List.headD_cons]
      by_cases h1 : s.2 = true <;> by_cases h2 : t.2 = true <;> by_cases h3 : s = t <;> simp [h1, h2, h3]
  | .identity _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [markerT, markerOf, nodeTok, CExpr.tokens]
  | .cup _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [markerT, markerOf, nodeTok, CExpr.tokens]
  | .cap _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [markerT, markerOf, nodeTok, CExpr.tokens]
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

/-- **The markers from the tokens.** -/
theorem markers_tokens (c : CExpr S) : markers c = (wordToksFrom c.tokens 0 0).filterMap markerT := by
  rw [markers_eq_leaves, leaves_markers_wordNodes c 0 0, wordToksFrom_tokens, List.filterMap_map]
  apply List.filterMap_congr rfl
  intro e he
  exact (markerT_nodeTok c 0 0 e he).symm

/-! ## The variables -/

/-- A token of a variable: a local tensor, a reader or a letter of a selection. -/
def isVarTok (t : CToken) : Bool := t.1 = 0 || t.1 = 1 || t.1 = 7

/-- **The number of tokens of variables at leaves before `o`**, from the number `L` of tokens of leaves so far. -/
def varTokFrom : List CToken → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | t :: ts, L, o => (if isVarTok t ∧ L + (if isLeafTok t then 1 else 0) ≤ o then 1 else 0) +
      varTokFrom ts (L + if isLeafTok t then 1 else 0) o

theorem varTokFrom_append : ∀ (a b : List CToken) (L o : ℕ),
    varTokFrom (a ++ b) L o = varTokFrom a L o + varTokFrom b (L + a.countP isLeafTok) o
  | [], b, L, o => by simp [varTokFrom]
  | t :: a, b, L, o => by
      rw [List.cons_append, varTokFrom, varTokFrom, varTokFrom_append a b, List.countP_cons]
      have e : L + (if isLeafTok t then 1 else 0) + a.countP isLeafTok =
          L + (a.countP isLeafTok + if isLeafTok t then 1 else 0) := by omega
      rw [e]; omega

theorem varTokFrom_letterToks (ls : List (Fin n)) (L o : ℕ) :
    varTokFrom (ls.map CExpr.letterTok) L o = if L ≤ o then ls.length else 0 := by
  induction ls with
  | nil => simp [varTokFrom]
  | cons a ls ih =>
      have e1 : isLeafTok (CExpr.letterTok a) = false := by simp [isLeafTok, CExpr.letterTok]
      have e2 : isVarTok (CExpr.letterTok a) = true := by simp [isVarTok, CExpr.letterTok]
      simp only [List.map_cons, varTokFrom, e1, e2, Bool.false_eq_true, if_false, Nat.add_zero, ih,
        List.length_cons, true_and]
      by_cases h : L ≤ o <;> simp [h] <;> omega

/-- The variables of the leaves before `o` of an expression whose first leaf is `L`. -/
theorem varTokFrom_tokens : ∀ (c : CExpr S) (L o : ℕ),
    varTokFrom c.tokens L o = (((leavesFrom c L).filter fun e => e.1 < o).map fun e => (SymPlGH.Record.Direct.CExpr.varKinds e.2).length).sum
  | .comp f g, L, o => by
      rw [CExpr.tokens, varTokFrom_append, varTokFrom_append, varTokFrom_tokens f, varTokFrom_tokens g,
        countP_leaf_tokens]
      simp [leavesFrom, varTokFrom, isVarTok]
  | .tensor f g, L, o => by
      rw [CExpr.tokens, varTokFrom_append, varTokFrom_append, varTokFrom_tokens f, varTokFrom_tokens g,
        countP_leaf_tokens]
      simp [leavesFrom, varTokFrom, isVarTok]
  | .select ls, L, o => by
      simp only [CExpr.tokens, varTokFrom, varTokFrom_letterToks, leavesFrom, SymPlGH.Record.Direct.CExpr.varKinds]
      by_cases h : L < o
      · simp [h, isVarTok, isLeafTok, show L + 1 ≤ o by omega, SymPlGH.Record.Direct.CExpr.varKinds]
      · simp [h, isVarTok, isLeafTok, show ¬ L + 1 ≤ o by omega, SymPlGH.Record.Direct.CExpr.varKinds]
  | .occ _, L, o => by
      simp only [CExpr.tokens, varTokFrom, leavesFrom, SymPlGH.Record.Direct.CExpr.varKinds]
      by_cases h : L < o <;> simp [h, isVarTok, isLeafTok, SymPlGH.Record.Direct.CExpr.varKinds] <;> omega
  | .read _, L, o => by
      simp only [CExpr.tokens, varTokFrom, leavesFrom, SymPlGH.Record.Direct.CExpr.varKinds]
      by_cases h : L < o <;> simp [h, isVarTok, isLeafTok, SymPlGH.Record.Direct.CExpr.varKinds] <;> omega
  | .table _ _ _, L, o => by
      by_cases h : L < o <;> simp [h, CExpr.tokens, varTokFrom, leavesFrom, SymPlGH.Record.Direct.CExpr.varKinds, isVarTok]
  | .identity _, L, o => by
      by_cases h : L < o <;> simp [h, CExpr.tokens, varTokFrom, leavesFrom, SymPlGH.Record.Direct.CExpr.varKinds, isVarTok]
  | .cup _, L, o => by
      by_cases h : L < o <;> simp [h, CExpr.tokens, varTokFrom, leavesFrom, SymPlGH.Record.Direct.CExpr.varKinds, isVarTok]
  | .cap _, L, o => by
      by_cases h : L < o <;> simp [h, CExpr.tokens, varTokFrom, leavesFrom, SymPlGH.Record.Direct.CExpr.varKinds, isVarTok]

/-- **The variable of a leaf from the tokens.** -/
theorem varIndex_tokens (c : CExpr S) (o : ℕ) : varIndex c o = varTokFrom c.tokens 0 o := by
  rw [varTokFrom_tokens]; rfl

/-- **The number of tokens of variables at leaves before `o`, in closed form.** -/
theorem varTokFrom_eq : ∀ (ts : List CToken) (L o : ℕ),
    varTokFrom ts L o = ((ts.mapIdx fun j t => (j, t)).map fun p =>
      if isVarTok p.2 ∧ L + (ts.take (p.1 + 1)).countP isLeafTok ≤ o then 1 else 0).sum
  | [], _, _ => rfl
  | t :: ts, L, o => by
      rw [varTokFrom, varTokFrom_eq ts, List.mapIdx_cons, List.map_cons, List.sum_cons]
      refine congrArg₂ (· + ·) (by simp) ?_
      rw [map_mapIdx', map_mapIdx']
      congr 1
      congr 1
      funext j u
      simp only [List.take_succ_cons, List.countP_cons]
      have e : L + (if isLeafTok t then 1 else 0) + (ts.take (j + 1)).countP isLeafTok =
          L + ((ts.take (j + 1)).countP isLeafTok + if isLeafTok t then 1 else 0) := by omega
      rw [e]

end Toks

/-! ## The programs -/

section Prog

variable {I : Type} {eI : BitEncoding I} (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))

/-- The encoding of a marker. -/
abbrev MKB : BitEncoding (ℕ × ℕ × (ℕ × Bool)) := prodBitEncoding NB (prodBitEncoding NB PB)

theorem filterMap_eq_flatMap {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => (f a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [List.filterMap_cons, h, ih]

/-- **The markers of an expression as a program on its tokens.** -/
def markersP : Program I (List (ℕ × ℕ × (ℕ × Bool))) eI (listBitEncoding MKB) :=
  let t := exTok (eI := eI)
  let s := (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let u := (projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let o := (projectFirst NB ctokenBits).comp ((projectSecond NB _).comp (entProgram wTB))
  let l := (projectFirst NB _).comp ((projectSecond NB _).comp t)
  flatMapWithProgram (wordToksP tokP)
    (ifProgram (andP (isNatProgram (tagP t) 2) (andP ((projectSecond NB BB).comp s) (andP ((projectSecond NB BB).comp u)
        (andP (notP (ltP ((projectFirst NB BB).comp s) ((projectFirst NB BB).comp u)))
          (notP (ltP ((projectFirst NB BB).comp u) ((projectFirst NB BB).comp s)))))))
      (singleProgram (o.fanout (l.fanout s)))
      (constant _ (listBitEncoding MKB) []))

theorem markersP_run {n : ℕ} {S : CouponSignature n} (c : CExpr S) (i : I) (hc : tokP.run i = c.tokens) :
    (markersP tokP).run i = markers c := by
  rw [markers_tokens, filterMap_eq_flatMap]
  unfold markersP
  rw [flatMapWithProgram_run, wordToksP_run, hc]
  congr 1
  funext e
  obtain ⟨off, o, tg, k, ⟨s1, s2⟩, ⟨u1, u2⟩⟩ := e
  simp only [ifProgram_run, andP_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run,
    notP_run, ltP_run, singleProgram_run, constant_run, Program.fanout_run, exTok, tagP, markerT]
  rcases Nat.lt_trichotomy s1 u1 with he | he | he <;>
    by_cases h2 : tg = 2 <;> by_cases hs : s2 = true <;> by_cases hu : u2 = true <;>
    simp [h2, hs, hu, he, Nat.ne_of_lt, Nat.ne_of_gt, Nat.lt_asymm, Nat.le_of_lt] <;> omega

/-- **The variable of a leaf as a program on the tokens.** -/
def varIndexP (oP : Program I ℕ eI NB) : Program I ℕ eI NB :=
  naturalListSum.comp (mapWithProgram (enumProgram tokP)
    (ifProgram (andP (orB (isNatProgram (tagP ((projectSecond NB ctokenBits).comp (entProgram _))) 0)
        (orB (isNatProgram (tagP ((projectSecond NB ctokenBits).comp (entProgram _))) 1)
          (isNatProgram (tagP ((projectSecond NB ctokenBits).comp (entProgram _))) 7)))
      (leP (naturalListSum.comp (mapWithProgram (takeP (addP ((projectFirst NB ctokenBits).comp (entProgram _)) (natProgram 1))
          (inProgram tokP)) (ifProgram (isLeafTokP (entProgram _)) (natProgram 1) (natProgram 0)))) (inProgram oP)))
      (natProgram 1) (natProgram 0)))

theorem varIndexP_run {n : ℕ} {S : CouponSignature n} (oP : Program I ℕ eI NB) (c : CExpr S) (i : I)
    (hc : tokP.run i = c.tokens) : (varIndexP tokP oP).run i = varIndex c (oP.run i) := by
  rw [varIndex_tokens, varTokFrom_eq]
  unfold varIndexP
  simp only [Program.comp_run, naturalListSum_run, mapWithProgram_run, enumProgram_run, hc]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [ifProgram_run, andP_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run,
    leP_run, naturalListSum_run, mapWithProgram_run, takeP_run, addP_run, natProgram_run, inProgram_run, isLeafTokP_run, tagP,
    hc, Nat.zero_add, countProgram_eq_sum, List.map_take]
  simp only [isVarTok, isLeafTok, decide_eq_true_eq, Bool.or_eq_true]
  simp only [constant_run]
  by_cases h0 : p.2.1 = 0 <;> by_cases h1 : p.2.1 = 1 <;> by_cases h7 : p.2.1 = 7 <;> simp [h0, h1, h7] <;> omega

end Prog

end SymPlGH.Paper.Section14Record
