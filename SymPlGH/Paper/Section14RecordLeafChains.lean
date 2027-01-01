module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp
public import SymPlGH.Paper.Section14RecordPushExprs
public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# The chains of closings and cups of the shaded doubled leaf, entry by entry (proof of Lemma 14.23)

The closings of the removed crossings (`slStubCloses`) and the cups placed on a box (`slCupChain`) are loops over a
list of crossings, each entry writing at most one node of the program and exactly two nodes of the expressions. The
state before the entry `j` is a function of the first `j` entries alone:

* the program is the old one followed by the duals of the direct crossings among the first `j` entries
  (`chainProg`);
* the form is the given one for `j = 0`, and otherwise the two nodes written by the entry `j - 1` (`chainForm`);
* for the closings, the reading has lost the items of the keys of the first `j` entries (`closeItems`), and the
  closing of the entry `j` stands after the letters of the items before its key (`closeAt`), read by the lengths
  of the words of the current program.

So both loops are a map over the entries of the list (`slStubCloses_eq`, `slCupChain_eq`), for every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)

/-- A record with nodes appended to its expressions. -/
theorem Record.pushExprs_eq_with (r : Record) (es : List ENode) :
    r.pushExprs es = { r with exprs := r.exprs ++ es } := by
  induction es generalizing r with
  | nil => simp [Record.pushExprs]
  | cons e es ih =>
    rw [Record.pushExprs, ih]
    simp [Record.pushExpr]

/-- **The letters of a list of items, flagged**, are the sum of the lengths of the words of their nodes. -/
theorem slLetters_map_flag (ws : WordProgram) (r : Record) (l : List RItem) :
    slLetters ws (l.map r.slItemFlag) = (l.map fun it => (wordLens ws).getD it.node 0).sum := by
  unfold slLetters itemsString
  rw [List.length_flatMap, List.map_map]
  congr 1
  apply List.map_congr_left
  intro it _
  have h : (r.slItemFlag it).1 = it.node := by
    unfold Record.slItemFlag
    split <;> rfl
  simp only [Function.comp, length_crossWord, h, word_length]

/-! ## The state before an entry -/

/-- The nodes of the program written by the first `j` entries: the duals of the direct crossings. -/
def chainDuals (Z : List (ℕ × ℕ × Bool)) (j : ℕ) : WordProgram :=
  (Z.take j).filterMap fun z => if z.2.2 then none else some (.dual z.2.1)

/-- **The program before the entry `j`.** -/
def chainProg (w : WordProgram) (Z : List (ℕ × ℕ × Bool)) (j : ℕ) : WordProgram := w ++ chainDuals Z j

/-- **The form before the entry `j`**, on `n` old nodes of the expressions. -/
def chainForm (n : ℕ) (f : BVForm) (j : ℕ) : BVForm :=
  if j = 0 then f else ⟨n + 2 * j - 1, f.right, f.left, n + 2 * j - 2⟩

/-- **The near node of the entry `j`**: its node for the inverse passage, the new dual otherwise. -/
def chainNear (w : WordProgram) (Z : List (ℕ × ℕ × Bool)) (j : ℕ) (z : ℕ × ℕ × Bool) : ℕ :=
  if z.2.2 then z.2.1 else (chainProg w Z j).length

/-- **The reading before the closing `j`**: the items of the keys of the first `j` entries are gone. -/
def closeItems (I : List RItem) (Z : List (ℕ × ℕ × Bool)) (j : ℕ) : List RItem :=
  I.filter fun it => decide (it.key ∉ (Z.take j).map Prod.fst)

/-- **The letter of the closing `j`**: the letters of the items before its key. -/
def closeAt (w : WordProgram) (I : List RItem) (Z : List (ℕ × ℕ × Bool)) (j : ℕ) (z : ℕ × ℕ × Bool) : ℕ :=
  (((closeItems I Z j).takeWhile fun it => decide (it.key ≠ z.1)).map
    fun it => (wordLens (chainProg w Z j)).getD it.node 0).sum

theorem chainProg_succ (w : WordProgram) (z : ℕ × ℕ × Bool) (Z : List (ℕ × ℕ × Bool)) (j : ℕ) :
    chainProg (chainProg w (z :: Z) 1) Z j = chainProg w (z :: Z) (j + 1) := by
  simp only [chainProg, chainDuals, List.take_succ_cons, List.take_zero, List.filterMap_cons,
    List.filterMap_nil, List.append_assoc]
  cases z.2.2 <;> simp

theorem chainProg_one (w : WordProgram) (z : ℕ × ℕ × Bool) (Z : List (ℕ × ℕ × Bool)) :
    chainProg w (z :: Z) 1 = (slNearNode w z.2.1 z.2.2).2 := by
  simp only [chainProg, chainDuals, List.take_succ_cons, List.take_zero, List.filterMap_cons, List.filterMap_nil,
    slNearNode]
  cases z.2.2 <;> simp

theorem chainNear_zero (w : WordProgram) (z : ℕ × ℕ × Bool) (Z : List (ℕ × ℕ × Bool)) :
    chainNear w (z :: Z) 0 z = (slNearNode w z.2.1 z.2.2).1 := by
  simp only [chainNear, chainProg, chainDuals, List.take_zero, List.filterMap_nil, List.append_nil, slNearNode]
  cases z.2.2 <;> simp

theorem chainNear_succ (w : WordProgram) (z y : ℕ × ℕ × Bool) (Z : List (ℕ × ℕ × Bool)) (j : ℕ) :
    chainNear (chainProg w (z :: Z) 1) Z j y = chainNear w (z :: Z) (j + 1) y := by
  simp only [chainNear, chainProg_succ]

theorem chainForm_succ (n : ℕ) (f : BVForm) (j : ℕ) :
    chainForm (n + 2) ⟨n + 1, f.right, f.left, n⟩ j = chainForm n f (j + 1) := by
  rcases j with _ | j
  · simp [chainForm]
  · simp only [chainForm]
    rw [if_neg (by omega), if_neg (by omega)]
    show (⟨_, _, _, _⟩ : BVForm) = ⟨_, _, _, _⟩
    congr 1 <;> omega

theorem closeItems_succ (I : List RItem) (z : ℕ × ℕ × Bool) (Z : List (ℕ × ℕ × Bool)) (j : ℕ) :
    closeItems (I.filter fun it => decide (it.key ≠ z.1)) Z j = closeItems I (z :: Z) (j + 1) := by
  simp only [closeItems, List.filter_filter, List.take_succ_cons, List.map_cons, List.mem_cons, not_or]
  apply List.filter_congr
  intro it _
  simp [Bool.and_comm]

theorem closeAt_succ (w : WordProgram) (I : List RItem) (z y : ℕ × ℕ × Bool) (Z : List (ℕ × ℕ × Bool)) (j : ℕ) :
    closeAt (chainProg w (z :: Z) 1) (I.filter fun it => decide (it.key ≠ z.1)) Z j y =
      closeAt w I (z :: Z) (j + 1) y := by
  simp only [closeAt, closeItems_succ, chainProg_succ]

/-! ## The two loops as maps over their entries -/

/-- **The closings of the removed crossings, entry by entry**: the program gains the duals of the direct
crossings, the expressions gain the two closing nodes of each entry at its letter and near node, the form is the
last one written, and the reading loses the items of all keys of the list. -/
theorem slStubCloses_eq : ∀ (Z : List (ℕ × ℕ × Bool)) (I : List RItem) (r : Record) (f : BVForm),
    slStubCloses Z I (r, f) =
      ({ r with program := chainProg r.program Z Z.length
                exprs := r.exprs ++ (Z.mapIdx fun j z => closeNodes (chainForm r.exprs.length f j)
                  (closeAt r.program I Z j z) (chainNear r.program Z j z)).flatten },
        chainForm r.exprs.length f Z.length, closeItems I Z Z.length)
  | [], I, r, f => by
    simp [slStubCloses, chainProg, chainDuals, chainForm, closeItems]
  | z :: Z, I, r, f => by
    obtain ⟨key, p, inv⟩ := z
    rw [slStubCloses]
    simp only [closeStep]
    rw [slStubCloses_eq Z]
    have hi : slLetters r.program ((I.takeWhile fun it => decide (it.key ≠ key)).map
        ({ r with program := r.program } : Record).slItemFlag) = closeAt r.program I ((key, p, inv) :: Z) 0
          (key, p, inv) := by
      rw [slLetters_map_flag]
      simp [closeAt, closeItems, chainProg, chainDuals]
    rw [hi]
    simp only [Record.pushExprs_eq_with, List.length_append, List.length_cons, List.mapIdx_cons, List.flatten_cons]
    have hn : r.exprs.length + [ENode.close (chainForm r.exprs.length f 0).map
        (closeAt r.program I ((key, p, inv) :: Z) 0 (key, p, inv)) (slNearNode r.program p inv).1,
        ENode.close (chainForm r.exprs.length f 0).node
        (closeAt r.program I ((key, p, inv) :: Z) 0 (key, p, inv)) (slNearNode r.program p inv).1].length =
        r.exprs.length + 2 := rfl
    have hf0 : chainForm r.exprs.length f 0 = f := rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      have e1 := chainProg_one r.program (key, p, inv) Z
      have e2 := chainNear_zero r.program (key, p, inv) Z
      simp only at e1 e2
      rw [← e1, chainProg_succ]
      congr 1
      simp only [List.append_assoc, closeNodes, hf0, ← e2]
      congr 2
      refine congrArg (fun g => (List.mapIdx g Z).flatten) ?_
      funext j y
      rw [show r.exprs.length + ([].length + 1 + 1) = r.exprs.length + 2 from rfl, chainForm_succ, chainNear_succ,
        closeAt_succ]
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have := chainForm_succ r.exprs.length f Z.length
      rw [← this]
    · exact closeItems_succ I (key, p, inv) Z Z.length

/-- **The cups of the removed crossings, entry by entry**: the program gains the duals of the direct crossings,
the expressions gain the two cup nodes of each entry at its letter and near node, the form is the last one
written. -/
theorem slCupChain_eq (ws : WordProgram) : ∀ (Z : List (ℕ × ℕ × ℕ × Bool)) (r : Record) (f : BVForm),
    slCupChain ws Z (r, f) =
      ({ r with program := chainProg r.program (Z.map Prod.snd) Z.length
                exprs := r.exprs ++ ((Z.map Prod.snd).mapIdx fun j z => cupNodes (chainForm r.exprs.length f j)
                  z.1 (chainNear r.program (Z.map Prod.snd) j z)).flatten },
        chainForm r.exprs.length f Z.length)
  | [], r, f => by
    simp [slCupChain, chainProg, chainDuals, chainForm]
  | z :: Z, r, f => by
    obtain ⟨a, k, p, inv⟩ := z
    rw [slCupChain]
    simp only [cupAtStep, closeForm]
    rw [slCupChain_eq ws Z]
    simp only [Record.pushExprs_eq_with, List.length_append, List.map_cons, List.length_cons, List.mapIdx_cons,
      List.flatten_cons, List.length_map]
    have hf0 : chainForm r.exprs.length f 0 = f := rfl
    refine Prod.ext ?_ ?_
    · simp only
      have e1 := chainProg_one r.program (k, p, inv) (Z.map Prod.snd)
      have e2 := chainNear_zero r.program (k, p, inv) (Z.map Prod.snd)
      simp only at e1 e2
      rw [← e1, chainProg_succ]
      congr 1
      simp only [List.append_assoc, cupNodes, hf0, ← e2]
      congr 2
      refine congrArg (fun g => (List.mapIdx g (Z.map Prod.snd)).flatten) ?_
      funext j y
      simp only [List.length_cons, List.length_nil]
      rw [show r.exprs.length + (0 + 1 + 1) = r.exprs.length + 2 from rfl, chainForm_succ, chainNear_succ]
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have := chainForm_succ r.exprs.length f Z.length
      rw [← this]
      rfl

end SymPlGH.Paper.Section14Record
