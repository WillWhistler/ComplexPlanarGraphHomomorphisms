module

public import SymPlGH.Even.Direct.Compile.CompileProgramNode
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Util.SharedFacts

/-!
# The program of the expression of a node: assembly

Lemmas 14.20, 14.22 and 14.34. The tokens of the expression of a node are computed from
the windows of the word program, the ribbon address table and the bound of the recipe addresses
(`nodeTokensT`, equal to the tokens of `nodeExpr` by `nodeTokensT_eq`, a recipe address `w` read at
`min w L`; the readers of the fresh outputs of the tables from the word program) by the structured program
`nodeTokensProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K]

/-- **The tokens of the expression of a node**, from the windows, the ribbon address table and the
bound `L` of the recipe addresses. -/
def nodeTokensT (NT : NodeTables S) (_T : ReplayTable K) (b : ℕ) (wins : List WInfo) (ws : WordProgram)
    (atb : List (ℕ × ℕ)) (L : ℕ) (v : MacroVertex) : List CToken :=
  match v.1 with
  | .inl l =>
    if NT.listOne l then (NT.listOneNode ws (tableAddr atb) l v.2).tokens
    else match (boundedRow b wins (tableAddr atb) v.2).bind (NT.occNode l) with
      | some k => occTokens S k.val
      | none => [idTok (0,false)]
  | .inr recipe => recipe.serialize.flatMap (transTok (couponTokens NT b wins ws) fun w => min w L)

/-- Reading an occurrence of a bounded word is reading the occurrence of the word. -/
theorem occNode_bind {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (l : ℕ) (w : Word) :
    (if w.length ≤ b then some w else none).bind (NT.occNode l) = NT.occNode l w := by
  by_cases h : w.length ≤ b
  · simp [h]
  · simp only [h, ↓reduceIte, Option.bind_none]
    by_contra hne
    exact h (P.occNodeBound l w (Ne.symm hne))

/-- **The tokens of the expression of a node are those of `nodeExpr`.** -/
theorem nodeTokensT_eq {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (hb : 1 ≤ b) (T : ReplayTable K)
    (ws₀ ws : WordProgram) (atb : List (ℕ × ℕ)) (L : ℕ) (v : MacroVertex) :
    nodeTokensT NT T b (windowsOf b ws) ws atb L v =
      (nodeExpr NT T ws₀ ws (tableAddr atb) (fun w => min w L) v).tokens := by
  obtain ⟨kind,row⟩ := v
  cases kind with
  | inl l =>
    simp only [nodeTokensT, nodeExpr]
    cases NT.listOne l
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [boundedRow_eq, occNode_bind P]
      cases NT.occNode l (rowWord ws (tableAddr atb) row) with
      | none => rfl
      | some k => exact occTokens_val k
    · rfl
  | inr recipe =>
    simp only [nodeTokensT, nodeExpr]
    rw [tokens_translateRecipeAt]
    congr 1
    funext t
    unfold transTok
    split_ifs <;> first | rfl | exact couponTokens_eq P hb ws _ _ _

/-! ## Programs -/

/-- `(e, table) ↦ tableAddr table e`. -/
def tableAddrProgram : Program (ℕ × List (ℕ × ℕ)) ℕ (prodBitEncoding NB tableB) NB :=
  (firstValueForKey NB NB 0).comp ((projectFirst NB tableB).fanout
    (((mapFramedList (projectFirst NB NB)).comp (projectSecond NB tableB)).fanout
      ((mapFramedList (projectSecond NB NB)).comp (projectSecond NB tableB))))

/-- Running the program `tableAddrProgram` on `(e,tbl)` returns `tableAddr tbl e`. -/
@[simp] theorem tableAddrProgram_run (e : ℕ) (tbl : List (ℕ × ℕ)) : tableAddrProgram.run (e,tbl) = tableAddr tbl e := by
  have h1 : List.map (projectFirst NB NB).run tbl = tbl.map Prod.fst := rfl
  have h2 : List.map (projectSecond NB NB).run tbl = tbl.map Prod.snd := rfl
  simp only [tableAddrProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, firstValueForKey_run, h1, h2]
  rw [tableAddr, lookup_eq_tblAddr]
  rfl

/-- `(q, windows) ↦ portBW b windows q`. -/
def portBWProgram (b : ℕ) : Program ((ℕ × Bool) × List WInfo) (Option Word) (prodBitEncoding PB wIsB) oWB :=
  let I := prodBitEncoding PB wIsB
  let q : Program _ (ℕ × Bool) I PB := projectFirst _ _
  let win : Program _ WInfo I WIB := (selectFramedListGetD WIB (winfo b [])).comp
    (((projectFirst NB BB).comp q).fanout (projectSecond PB wIsB))
  let pre : Program _ Word I RB := (projectFirst RB _).comp win
  let short : Program _ Bool I BB := (projectSecond RB BB).comp ((projectSecond RB _).comp win)
  ifProgram short ((optionSome RB).comp (ifProgram ((projectSecond NB BB).comp q)
    ((mapFramedList matePort).comp ((reverseFramedList PB).comp pre)) pre)) (constant _ _ none)

/-- Running the program `portBWProgram b` on `(q,wins)` returns `portBW b wins q`. -/
@[simp] theorem portBWProgram_run (b : ℕ) (q : ℕ × Bool) (wins : List WInfo) :
    (portBWProgram b).run (q,wins) = portBW b wins q := by
  simp only [portBWProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, optionSome_run, mapFramedList_run, reverseFramedList_run, constant_run, map_matePort]
  unfold portBW boundedWord
  rw [List.getD_eq_getElem?_getD]
  cases (wins[q.1]?.getD (winfo b [])).2.2 <;> cases q.2 <;> rfl

/-- `(p, (windows, table)) ↦ portBW b windows (portAt (tableAddr table) p)`. -/
def portAtBW (b : ℕ) : Program ((ℕ × Bool) × (List WInfo × List (ℕ × ℕ))) (Option Word)
    (prodBitEncoding PB (prodBitEncoding wIsB tableB)) oWB :=
  let I := prodBitEncoding PB (prodBitEncoding wIsB tableB)
  let p : Program _ (ℕ × Bool) I PB := projectFirst _ _
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectSecond wIsB tableB).comp (projectSecond _ _)
  let wins : Program _ (List WInfo) I wIsB := (projectFirst wIsB tableB).comp (projectSecond _ _)
  (portBWProgram b).comp (((tableAddrProgram.comp (((projectFirst NB BB).comp p).fanout tbl)).fanout
    ((projectSecond NB BB).comp p)).fanout wins)

/-- Running the program `portAtBW b` on `(p,(wins,tbl))` returns `portBW b wins (portAt (tableAddr
tbl) p)`. -/
@[simp] theorem portAtBW_run (b : ℕ) (p : ℕ × Bool) (wins : List WInfo) (tbl : List (ℕ × ℕ)) :
    (portAtBW b).run (p,(wins,tbl)) = portBW b wins (portAt (tableAddr tbl) p) := by
  simp [portAtBW, projectFirst_run, projectSecond_run, portAt]

/-- Folding conjunction over a list is `all`. -/
alias foldl_and_eq_all := SymPlGH.Shared.foldl_and_eq_all

/-- Folding disjunction over a list is `any`. -/
theorem foldl_or_eq_any (l : List Bool) : l.foldl (fun a v => a || v) false = l.any id := by
  have : ∀ (c : Bool) (l : List Bool), l.foldl (fun a v => a || v) c = (c || l.any id) := by
    intro c l
    induction l generalizing c with
    | nil => simp
    | cons x l ih => rw [List.foldl_cons, ih]; simp [Bool.or_assoc]
  rw [this]
  simp

/-- **The bounded word of a row**, input `(row, (windows, table))`. -/
def boundedRowProgram (b : ℕ) : Program (List (ℕ × Bool) × (List WInfo × List (ℕ × ℕ))) (Option Word)
    (prodBitEncoding RB (prodBitEncoding wIsB tableB)) oWB :=
  let I := prodBitEncoding RB (prodBitEncoding wIsB tableB)
  let bws : Program _ (List (Option Word)) I (listBitEncoding oWB) :=
    (mapFramedList (portAtBW b)).comp (attachRetainedToFramedList PB (prodBitEncoding wIsB tableB))
  let allSome : Program _ Bool I BB := allBoolFramedListProgram.comp ((mapFramedList (optionIsSome RB)).comp bws)
  let w : Program _ Word I RB := (flattenFramedList PB).comp ((mapFramedList (optionGetD RB [])).comp bws)
  ifProgram (andP allSome (notP (lessThan.comp ((constant I NB b).fanout ((lengthFramedList PB).comp w)))))
    ((optionSome RB).comp w) (constant _ _ none)

/-- Running the program `boundedRowProgram b` on `(row,(wins,tbl))` returns `boundedRow b wins
(tableAddr tbl) row`. -/
theorem boundedRowProgram_run (b : ℕ) (row : List (ℕ × Bool)) (wins : List WInfo) (tbl : List (ℕ × ℕ)) :
    (boundedRowProgram b).run (row,(wins,tbl)) = boundedRow b wins (tableAddr tbl) row := by
  have hm : ∀ (f : Option Word → Bool), (row.map fun p => f ((portAtBW b).run (p,(wins,tbl)))) =
      row.map fun p => f (portBW b wins (portAt (tableAddr tbl) p)) := fun f => by simp
  simp only [boundedRowProgram, ifProgram_run, Program.comp_run, Program.fanout_run, andP_run, notP_run, lessThan_run,
    constant_run, lengthFramedList_run, flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run,
    allBoolFramedListProgram_run, List.map_map, Function.comp_def, optionIsSome_run, optionGetD_run, optionSome_run,
    portAtBW_run, foldl_and_eq_all]
  unfold boundedRow
  have ha : (row.map fun p => (portBW b wins (portAt (tableAddr tbl) p)).isSome).all id =
      row.all fun p => (portBW b wins (portAt (tableAddr tbl) p)).isSome := by
    simp [List.all_map]
  rw [ha]
  cases row.all fun p => (portBW b wins (portAt (tableAddr tbl) p)).isSome
  · simp
  · simp only [Bool.true_and, not_decide_lt, ↓reduceIte]
    by_cases hl : ((row.map fun p => (portBW b wins (portAt (tableAddr tbl) p)).getD []).flatten).length ≤ b
    · simp only [hl, decide_true, ↓reduceIte]
    · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Looking up `k` in a range table gives `f k` for `k < N` and the default otherwise. -/
theorem lookup_range {β : Type} (N : ℕ) (f : ℕ → β) (d : β) (k : ℕ) :
    ((List.range N).map f)[(List.range N).idxOf k]?.getD d = if k < N then f k else d := by
  split_ifs with h
  · have hm : k ∈ List.range N := List.mem_range.mpr h
    have hl := List.idxOf_lt_length_of_mem hm
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, List.getElem_idxOf]
  · have hm : k ∉ List.range N := by simpa using h
    rw [List.idxOf_eq_length hm, List.getElem?_eq_none (by simp)]
    rfl

/-- The tokens of the occurrence of a datum coupon given by its value. -/
def occTokensProgram (S : CouponSignature n) : Program ℕ (List CToken) NB TB :=
  fixedFiniteValueTableProgram NB TB (List.range S.coupons) (occTokens S) []

/-- Running the program `occTokensProgram S` on `k` returns `occTokens S k`. -/
@[simp] theorem occTokensProgram_run (k : ℕ) : (occTokensProgram S).run k = occTokens S k := by
  rw [occTokensProgram, fixedFiniteValueTableProgram_run, lookup_range]
  split_ifs with h
  · rfl
  · simp [occTokens, h]

/-- The value of the last output letter of the datum coupon of a value. -/
def lastOutProgram (S : CouponSignature n) : Program ℕ (Option ℕ) NB (optionBitEncoding NB) :=
  fixedFiniteValueTableProgram NB (optionBitEncoding NB) (List.range S.coupons) (lastOut S) none

/-- Running the program `lastOutProgram S` on `k` returns `lastOut S k`. -/
@[simp] theorem lastOutProgram_run (k : ℕ) : (lastOutProgram S).run k = lastOut S k := by
  rw [lastOutProgram, fixedFiniteValueTableProgram_run, lookup_range]
  split_ifs with h
  · rfl
  · simp [lastOut, h]

/-- The tokens of the decoder form of the datum coupon of a value before the identity of its leg. -/
def decPreProgram (S : CouponSignature n) : Program ℕ (List CToken) NB TB :=
  fixedFiniteValueTableProgram NB TB (List.range S.coupons) (decPre S) []

/-- Running the program `decPreProgram S` on `k` returns `decPre S k`. -/
@[simp] theorem decPreProgram_run (k : ℕ) : (decPreProgram S).run k = decPre S k := by
  rw [decPreProgram, fixedFiniteValueTableProgram_run, lookup_range]
  split_ifs with h
  · rfl
  · simp [decPre, h]

end SymPlGH.Record.Direct.CompileProg
