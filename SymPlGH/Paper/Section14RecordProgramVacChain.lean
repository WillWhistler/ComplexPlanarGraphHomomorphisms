module

public import SymPlGH.Paper.Section14RecordProgramVacTrees
public import SymPlGH.Paper.Section14RecordProgramOpsM2Rot
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentDefs

/-!
# The dual chain of a list of items by a machine (proof of Theorem 14.10, `The content`)

The dual chain of a list of items (`dualChain`) is read in closed form on the items taken last first, each with the
node of its program and whether its string is read as the dual of the string of its node (`chainCF`): the `k`-th
item writes the dual of its node unless it is so read, and (from the second on) the concatenation node of the chain
so far with it; the number of nodes before it is the number of earlier items written dual plus `k - 1`
(`dualChain_eq_chainCF`). `dualChainP` computes it on every input (`dualChainP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run takeP takeP_run flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run subP subP_run singleProgram
  singleProgram_run notP notP_run isNatProgram isNatProgram_run)

/-! ## The closed form -/

section Closed

variable (base : ℕ) (rs : List (ℕ × Bool))

/-- The number of items before the `k`-th written dual. -/
def chCnt (k : ℕ) : ℕ := ((rs.take k).filter fun x => !x.2).length
/-- The number of nodes written before the `k`-th item. -/
def chOff (k : ℕ) : ℕ := chCnt rs k + k - 1
/-- The `k`-th item. -/
def chAt (k : ℕ) : ℕ × Bool := rs.getD k (0, false)
/-- The node whose string is the dual of the string the `k`-th item reads. -/
def chBack (k : ℕ) : ℕ := if (chAt rs k).2 then (chAt rs k).1 else base + chOff rs k
/-- The top node of the chain up to the `k`-th item. -/
def chTop (k : ℕ) : ℕ := if k = 0 then chBack base rs 0 else base + chOff rs k + (if (chAt rs k).2 then 0 else 1)
/-- The nodes written by the `k`-th item. -/
def chNodes (k : ℕ) : List (WordNode ℕ ℕ) :=
  (if (chAt rs k).2 then [] else [.dual (chAt rs k).1]) ++
    (if k = 0 then [] else [.cat (chTop base rs (k - 1)) (chBack base rs k)])

/-- **The dual chain in closed form.** -/
def chainCF : List (WordNode ℕ ℕ) × ℕ :=
  if rs = [] then ([], 0) else ((List.range rs.length).flatMap (chNodes base rs), chTop base rs (rs.length - 1))

end Closed

section Snoc

variable (base : ℕ) (rs : List (ℕ × Bool)) (x : ℕ × Bool)

theorem chAt_snoc {k : ℕ} (hk : k < rs.length) : chAt (rs ++ [x]) k = chAt rs k := by
  simp [chAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem chAt_snoc_last : chAt (rs ++ [x]) rs.length = x := by
  simp [chAt, List.getD_eq_getElem?_getD]

theorem chCnt_snoc {k : ℕ} (hk : k ≤ rs.length) : chCnt (rs ++ [x]) k = chCnt rs k := by
  simp [chCnt, List.take_append_of_le_length hk]

theorem chOff_snoc {k : ℕ} (hk : k ≤ rs.length) : chOff (rs ++ [x]) k = chOff rs k := by
  simp [chOff, chCnt_snoc rs x hk]

theorem chBack_snoc {k : ℕ} (hk : k < rs.length) : chBack base (rs ++ [x]) k = chBack base rs k := by
  simp [chBack, chAt_snoc rs x hk, chOff_snoc rs x hk.le]

theorem chTop_snoc {k : ℕ} (hk : k < rs.length) : chTop base (rs ++ [x]) k = chTop base rs k := by
  unfold chTop
  by_cases h0 : k = 0
  · subst h0; simp [chBack_snoc base rs x hk]
  · simp [h0, chAt_snoc rs x hk, chOff_snoc rs x hk.le]

theorem chNodes_snoc {k : ℕ} (hk : k < rs.length) : chNodes base (rs ++ [x]) k = chNodes base rs k := by
  unfold chNodes
  rw [chAt_snoc rs x hk, chBack_snoc base rs x hk]
  by_cases h0 : k = 0
  · simp [h0]
  · simp only [h0, if_false, chTop_snoc base rs x (show k - 1 < rs.length by omega)]

theorem flatMap_range_congr {f g : ℕ → List (WordNode ℕ ℕ)} (n : ℕ) (h : ∀ k < n, f k = g k) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  apply List.flatMap_congr
  intro k hk
  exact h k (List.mem_range.1 hk)

theorem chNodes_length (k : ℕ) :
    (chNodes base rs k).length = (if (chAt rs k).2 then 0 else 1) + (if k = 0 then 0 else 1) := by
  unfold chNodes
  split_ifs <;> simp

theorem chCnt_succ (k : ℕ) (hk : k < rs.length) :
    chCnt rs (k + 1) = chCnt rs k + (if (chAt rs k).2 then 0 else 1) := by
  unfold chCnt chAt
  rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append, List.length_append,
    List.getD_eq_getElem _ _ hk]
  generalize rs[k] = y
  obtain ⟨a, b⟩ := y
  cases b <;> simp

theorem chain_length (n : ℕ) (hn : n ≤ rs.length) (h1 : 1 ≤ n) :
    ((List.range n).flatMap (chNodes base rs)).length = chOff rs n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, chNodes_length]
    by_cases h0 : n = 0
    · subst h0
      simp only [List.range_zero, List.flatMap_nil, List.length_nil, chOff, chCnt_succ rs 0 (by omega)]
      simp [chCnt]
    · rw [ih (by omega) (by omega)]
      unfold chOff
      rw [chCnt_succ rs n (by omega)]
      simp only [h0, if_false]
      split_ifs <;> omega

end Snoc

theorem Record.wlpItemPair_fst (r : Record) (it : RItem) : (r.wlpItemPair it).1 = it.node := rfl

theorem chNodes_last (base : ℕ) (rs : List (ℕ × Bool)) (x : ℕ × Bool) (h0 : rs.length ≠ 0) :
    chNodes base (rs ++ [x]) rs.length = (if x.2 then [] else [.dual x.1]) ++
      [.cat (chTop base rs (rs.length - 1)) (if x.2 then x.1 else base + chOff rs rs.length)] := by
  unfold chNodes
  rw [chAt_snoc_last, chTop_snoc base rs x (by omega)]
  simp only [h0, if_false, chBack, chAt_snoc_last, chOff_snoc rs x le_rfl]

theorem chTop_last (base : ℕ) (rs : List (ℕ × Bool)) (x : ℕ × Bool) (h0 : rs.length ≠ 0) :
    chTop base (rs ++ [x]) rs.length = base + chOff rs rs.length + (if x.2 then 0 else 1) := by
  unfold chTop
  simp only [h0, if_false, chAt_snoc_last, chOff_snoc rs x le_rfl]

theorem Record.itemDualFlag_eq (r : Record) (it : RItem) : r.itemDualFlag it = (r.wlpItemPair it).2 := by
  unfold Record.itemDualFlag Record.wlpItemPair
  rfl

/-- **The dual chain is its closed form** on the items taken last first. -/
theorem dualChain_eq_chainCF (r : Record) (base : ℕ) :
    ∀ l : List RItem, dualChain r base l = chainCF base (l.map r.wlpItemPair).reverse
  | [] => rfl
  | [it] => by
    unfold dualChain dualItemNode chainCF
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_ne_nil, if_false, List.length_singleton, List.range_one, List.flatMap_singleton, Nat.sub_self,
      Record.itemDualFlag_eq]
    unfold chNodes chTop chBack chAt
    by_cases hf : (r.wlpItemPair it).2 <;> simp [hf, Record.wlpItemPair_fst, chOff, chCnt]
  | it :: it' :: rest => by
    have ih := dualChain_eq_chainCF r base (it' :: rest)
    set rs := ((it' :: rest).map r.wlpItemPair).reverse with hrs
    have hne : rs ≠ [] := by simp [hrs]
    have hlen : 1 ≤ rs.length := by
      rcases h : rs with _ | ⟨a, l⟩
      · exact absurd h hne
      · simp
    have hl : ((it :: it' :: rest).map r.wlpItemPair).reverse = rs ++ [r.wlpItemPair it] := by
      simp [hrs]
    rw [hl]
    unfold dualChain
    rw [ih]
    simp only [chainCF, hne, if_false, List.append_eq_nil_iff, List.cons_ne_nil, and_false, List.length_append,
      List.length_singleton, Nat.add_sub_cancel]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      flatMap_range_congr rs.length (fun k hk => chNodes_snoc base rs (r.wlpItemPair it) hk),
      chain_length base rs rs.length le_rfl hlen]
    have hn0 : rs.length ≠ 0 := by omega
    rw [chNodes_last base rs _ hn0, chTop_last base rs _ hn0]
    unfold dualItemNode
    rw [Record.itemDualFlag_eq]
    by_cases hf : (r.wlpItemPair it).2
    · simp [hf, Record.wlpItemPair_fst]
    · simp [hf, Record.wlpItemPair_fst]

/-! ## The machine -/

section Machine

variable {J : Type} {eJ : BitEncoding J} (base : Program J ℕ eJ NB)
  (rs : Program J (List (ℕ × Bool)) eJ (listBitEncoding (prodBitEncoding NB BB)))

def chCntP (k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  lengthProgram (SymPlGH.Record.Direct.CoreProg.filterWithProgram (takeP k rs)
    (notP ((projectSecond NB BB).comp (entProgram (prodBitEncoding NB BB)))))
def chOffP (k : Program J ℕ eJ NB) : Program J ℕ eJ NB := subP (addP (chCntP rs k) k) (natProgram 1)
def chAtP (k : Program J ℕ eJ NB) : Program J (ℕ × Bool) eJ (prodBitEncoding NB BB) := getDP k rs (0, false)
def chBackP (k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  ifProgram ((projectSecond NB BB).comp (chAtP rs k)) ((projectFirst NB BB).comp (chAtP rs k)) (addP base (chOffP rs k))
def chTopP (k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  ifProgram (isNatProgram k 0) (chBackP base rs (natProgram 0))
    (addP (addP base (chOffP rs k)) (ifProgram ((projectSecond NB BB).comp (chAtP rs k)) (natProgram 0) (natProgram 1)))
def chNodesP (k : Program J ℕ eJ NB) : Program J (List (WordNode ℕ ℕ)) eJ (listBitEncoding wordNodeBits) :=
  appP (ifProgram ((projectSecond NB BB).comp (chAtP rs k)) (constant _ _ [])
      (singleProgram (dualNodeP ((projectFirst NB BB).comp (chAtP rs k)))))
    (ifProgram (isNatProgram k 0) (constant _ _ []) (singleProgram (catNodeP (chTopP base rs (subP k (natProgram 1))) (chBackP base rs k))))

@[simp] theorem chCntP_run (k : Program J ℕ eJ NB) (j : J) : (chCntP rs k).run j = chCnt (rs.run j) (k.run j) := by
  simp [chCntP, chCnt]
@[simp] theorem chOffP_run (k : Program J ℕ eJ NB) (j : J) : (chOffP rs k).run j = chOff (rs.run j) (k.run j) := by
  simp [chOffP, chOff]
@[simp] theorem chAtP_run (k : Program J ℕ eJ NB) (j : J) : (chAtP rs k).run j = chAt (rs.run j) (k.run j) := by
  simp [chAtP, chAt]
@[simp] theorem chBackP_run (k : Program J ℕ eJ NB) (j : J) : (chBackP base rs k).run j = chBack (base.run j) (rs.run j) (k.run j) := by
  simp only [chBackP, ifProgram_run, Program.comp_run, projectSecond_run, projectFirst_run, chAtP_run, addP_run, chOffP_run,
    chBack]
@[simp] theorem chTopP_run (k : Program J ℕ eJ NB) (j : J) :
    (chTopP base rs k).run j = chTop (base.run j) (rs.run j) (k.run j) := by
  simp only [chTopP, ifProgram_run, isNatProgram_run, chBackP_run, natProgram_run, addP_run, chOffP_run, Program.comp_run,
    projectSecond_run, chAtP_run, chTop]
  by_cases h : k.run j = 0 <;> simp [h]
@[simp] theorem chNodesP_run (k : Program J ℕ eJ NB) (j : J) :
    (chNodesP base rs k).run j = chNodes (base.run j) (rs.run j) (k.run j) := by
  simp only [chNodesP, appP_run, ifProgram_run, Program.comp_run, projectSecond_run, projectFirst_run, chAtP_run,
    constant_run, singleProgram_run, dualNodeP_run, isNatProgram_run, catNodeP_run, chTopP_run, subP_run, natProgram_run, chBackP_run,
    chNodes]
  by_cases h : k.run j = 0 <;> simp [h]

/-- **The dual chain in closed form, by a machine.** -/
def chainCFP : Program J (List (WordNode ℕ ℕ) × ℕ) eJ (prodBitEncoding (listBitEncoding wordNodeBits) NB) :=
  ifProgram (isNatProgram (lengthProgram rs) 0) (constant _ _ ([], 0))
    ((flatMapWithProgram (indicesP rs) (chNodesP (inProgram base) (inProgram rs) (entProgram NB))).fanout
      (chTopP base rs (subP (lengthProgram rs) (natProgram 1))))

@[simp] theorem chainCFP_run (j : J) : (chainCFP base rs).run j = chainCF (base.run j) (rs.run j) := by
  simp only [chainCFP, ifProgram_run, isNatProgram_run, lengthProgram_run, constant_run, Program.fanout_run, flatMapWithProgram_run,
    indicesP_run, chNodesP_run, inProgram_run, entProgram_run, chTopP_run, subP_run, natProgram_run, chainCF]
  by_cases h : rs.run j = [] <;> simp [h]

/-- **The dual chain of a list of items by a machine** (`dualChain`). -/
def dualChainP (r : Program J Record eJ recordData) (l : Program J (List RItem) eJ (listBitEncoding ritemBits)) :
    Program J (List (WordNode ℕ ℕ) × ℕ) eJ (prodBitEncoding (listBitEncoding wordNodeBits) NB) :=
  chainCFP base (revProgram (mapWithProgram l (itemPairP (inProgram r) (entProgram ritemBits))))

theorem dualChainP_run (r : Program J Record eJ recordData) (l : Program J (List RItem) eJ (listBitEncoding ritemBits))
    (j : J) : (dualChainP base r l).run j = dualChain (r.run j) (base.run j) (l.run j) := by
  rw [dualChain_eq_chainCF, dualChainP, chainCFP_run]
  simp [itemPairP_run]

end Machine

end SymPlGH.Paper.Section14Record
