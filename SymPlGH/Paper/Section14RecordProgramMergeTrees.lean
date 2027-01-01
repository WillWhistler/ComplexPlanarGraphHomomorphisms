module

public import SymPlGH.Paper.Section14RecordProgramBits
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose

/-!
# The trees of the merge by machines (proof of Theorem 14.10, `The diagram`)

The chain on a corner, the key of its crossing, the tree without it and the root crossing are read off the first
tokens of a tree (`chainTo_code`, `chainKeyOf_code`, `dropEq_code`, `rootCross_code`); the leaves of a tree are
counted by a list read off it (`leavesP`). These are machines on the tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run subP subP_run)

/-! ## Closed forms on the tokens -/

/-- The chain on the corner `k`, on the tokens. -/
def chainToCode (k : ℕ) (c : List ℕ) : Bool :=
  (decide (c.getD 0 9 = 3) && decide (c.getD 1 0 = k)) ||
    (decide (c.getD 0 9 = 1) && decide (c.getD 4 9 = 3) && decide (c.getD 5 0 = k))

theorem chainTo_code (k : ℕ) (t : RTree) : t.chainTo k = chainToCode k t.code := by
  rcases t with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, z, e⟩ | c
  · simp [RTree.chainTo, chainToCode, RTree.code, RForest.code, RForest.length]
  · simp [RTree.chainTo, chainToCode, RTree.code, RForest.code, RForest.length]
  · rcases c with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ', p', inv', c'⟩ | ⟨a, b, z, e⟩ | c <;>
      simp [RTree.chainTo, chainToCode, RTree.code, RForest.code, RForest.length]
  · simp [RTree.chainTo, chainToCode, RTree.code]
  · simp [RTree.chainTo, chainToCode, RTree.code]

/-- The key of the crossing of the chain on the corner `k`, on the tokens. -/
def chainKeyCode (k : ℕ) (c : List ℕ) : Option ℕ :=
  if c.getD 0 9 = 1 ∧ c.getD 4 9 = 3 ∧ c.getD 5 0 = k then some (c.getD 1 0) else none

theorem chainKeyOf_code (k : ℕ) (t : RTree) : t.chainKeyOf k = chainKeyCode k t.code := by
  rcases t with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, z, e⟩ | c
  · simp [RTree.chainKeyOf, chainKeyCode, RTree.code, RForest.code, RForest.length]
  · simp [RTree.chainKeyOf, chainKeyCode, RTree.code, RForest.code, RForest.length]
  · rcases c with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ', p', inv', c'⟩ | ⟨a, b, z, e⟩ | c <;>
      simp [RTree.chainKeyOf, chainKeyCode, RTree.code, RForest.code, RForest.length]
  · simp [RTree.chainKeyOf, chainKeyCode, RTree.code]
  · simp [RTree.chainKeyOf, chainKeyCode, RTree.code]

theorem chainKeyCode_append (k : ℕ) (a : RTree) (l : List ℕ) : chainKeyCode k (a.code ++ l) = chainKeyCode k a.code := by
  rcases a with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, z, e⟩ | c
  · simp [chainKeyCode, RTree.code, RForest.code, RForest.length]
  · simp [chainKeyCode, RTree.code, RForest.code, RForest.length]
  · rcases c with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ', p', inv', c'⟩ | ⟨a, b, z, e⟩ | c <;>
      simp [chainKeyCode, RTree.code, RForest.code, RForest.length]
  · simp [chainKeyCode, RTree.code]
  · simp [chainKeyCode, RTree.code]

theorem chainToCode_append (k : ℕ) (a : RTree) (l : List ℕ) : chainToCode k (a.code ++ l) = chainToCode k a.code := by
  rcases a with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, z, e⟩ | c
  · simp [chainToCode, RTree.code, RForest.code, RForest.length]
  · simp [chainToCode, RTree.code, RForest.code, RForest.length]
  · rcases c with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ', p', inv', c'⟩ | ⟨a, b, z, e⟩ | c <;>
      simp [chainToCode, RTree.code, RForest.code, RForest.length]
  · simp [chainToCode, RTree.code]
  · simp [chainToCode, RTree.code]

/-- The key of the chain on `k` at the first child or as the whole tree, on the tokens. -/
def bodyKeyCode (k : ℕ) (c : List ℕ) : Option ℕ :=
  if c.getD 0 9 = 0 ∧ c.getD 1 0 ≠ 0 then chainKeyCode k (c.drop 2) else chainKeyCode k c

theorem bodyChainKey_code (k : ℕ) (t : RTree) : t.bodyChainKey k = bodyKeyCode k t.code := by
  rcases t with ⟨_ | ⟨a, cs⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, z, e⟩ | c
  · simp [RTree.bodyChainKey, bodyKeyCode, chainKeyCode, RTree.code, RForest.code, RForest.length, RTree.chainKeyOf]
  · simp only [RTree.bodyChainKey, bodyKeyCode, RTree.code, RForest.code, RForest.length]
    simp [chainKeyCode_append, chainKeyOf_code]
  all_goals simp [RTree.bodyChainKey, bodyKeyCode, RTree.code, chainKeyOf_code]

/-- The tree without the chain on the corner `k` at its first child or as the whole tree, on the tokens. -/
def dropEqCode (k : ℕ) (c : List ℕ) : List ℕ :=
  if c.getD 0 9 = 0 ∧ c.getD 1 0 ≠ 0 then
    if chainToCode k (c.drop 2) then
      (if c.getD 1 0 - 1 = 1 then c.drop (2 + if c.getD 2 9 = 3 then 2 else 6)
        else 0 :: (c.getD 1 0 - 1) :: c.drop (2 + if c.getD 2 9 = 3 then 2 else 6))
    else c
  else if chainToCode k c then [0, 0] else c

theorem chain_shape {k : ℕ} {a : RTree} (h : a.chainTo k = true) :
    a = .corner k ∨ ∃ κ p inv, a = .crossing κ p inv (.corner k) := by
  rcases a with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, z, e⟩ | c
  · simp [RTree.chainTo] at h
  · simp [RTree.chainTo] at h
  · rcases c with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ', p', inv', c'⟩ | ⟨a, b, z, e⟩ | c <;> simp [RTree.chainTo] at h
    exact Or.inr ⟨κ, p, inv, by rw [h]⟩
  · simp [RTree.chainTo] at h
  · simp [RTree.chainTo] at h; exact Or.inl (by rw [h])

theorem collapseR_code : ∀ rest : RForest, (RForest.collapseR rest).code =
    if rest.length = 1 then rest.code else 0 :: rest.length :: rest.code
  | .nil => rfl
  | .cons t .nil => by simp [RForest.collapseR, RForest.code, RForest.length]
  | .cons t (.cons u rest) => by
    simp [RForest.collapseR, RTree.code, RForest.length]

theorem dropEq_code (k : ℕ) (t : RTree) : (t.dropEq k).code = dropEqCode k t.code := by
  rcases t with ⟨_ | ⟨a, rest⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, z, e⟩ | c
  · simp [RTree.dropEq, dropEqCode, chainToCode, RTree.code, RForest.code, RForest.length, RTree.chainTo]
  · have hc : (RTree.equality (.cons a rest)).code = 0 :: (rest.length + 1) :: (a.code ++ rest.code) := by
      simp [RTree.code, RForest.code, RForest.length]
    rw [hc]
    simp only [RTree.dropEq, dropEqCode, List.getD_cons_zero, List.getD_cons_succ, Nat.add_one_ne_zero,
      not_false_eq_true, and_self, if_true, List.drop_succ_cons, List.drop_zero, chainToCode_append,
      ← chainTo_code, Nat.add_sub_cancel]
    by_cases ha : a.chainTo k = true
    · rw [if_pos ha, if_pos ha, collapseR_code]
      rcases chain_shape ha with rfl | ⟨κ, p, inv, rfl⟩
      · simp [RTree.code]
      · simp [RTree.code]
    · rw [if_neg ha]
      simp [hc, ha]
  · simp only [RTree.dropEq, dropEqCode, RTree.code, List.getD_cons_zero]
    simp only [chainTo_code, RTree.code]
    split <;> simp_all [RTree.code, RForest.code, RForest.length]
  · simp only [RTree.dropEq, dropEqCode, RTree.code, List.getD_cons_zero]
    simp only [chainTo_code, RTree.code]
    split <;> simp_all [RTree.code, RForest.code, RForest.length]
  · simp only [RTree.dropEq, dropEqCode, RTree.code, List.getD_cons_zero]
    simp only [chainTo_code, RTree.code]
    split <;> simp_all [RTree.code, RForest.code, RForest.length]

/-- The root crossing of a tree, on the tokens. -/
def rootCrossCode (c : List ℕ) : Option (ℕ × ℕ × Bool) :=
  if c.getD 0 9 = 1 then some (c.getD 1 0, c.getD 2 0, decide (c.getD 3 0 = 1)) else none

theorem rootCross_code (t : RTree) : t.rootCross? = rootCrossCode t.code := by
  rcases t with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, z, e⟩ | c
  · simp [RTree.rootCross?, rootCrossCode, RTree.code, RForest.code, RForest.length]
  · simp [RTree.rootCross?, rootCrossCode, RTree.code, RForest.code, RForest.length]
  · cases inv <;> simp [RTree.rootCross?, rootCrossCode, RTree.code]
  · simp [RTree.rootCross?, rootCrossCode, RTree.code]
  · simp [RTree.rootCross?, rootCrossCode, RTree.code]

/-- The tree without the chain on `k`, below the root crossing when `root`, on the tokens. -/
def dropAtCode (root : Bool) (k : ℕ) (c : List ℕ) : List ℕ :=
  if root ∧ c.getD 0 9 = 1 then c.take 4 ++ dropEqCode k (c.drop 4) else dropEqCode k c

theorem dropAt_code (root : Bool) (k : ℕ) (t : RTree) : (t.dropAt root k).code = dropAtCode root k t.code := by
  cases root
  · simp [RTree.dropAt, dropAtCode, dropEq_code]
  · rcases t with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, z, e⟩ | c
    · simp [RTree.dropAt, dropAtCode, dropEq_code, RTree.code, RForest.code, RForest.length]
    · simp [RTree.dropAt, dropAtCode, dropEq_code, RTree.code, RForest.code, RForest.length]
    · simp [RTree.dropAt, dropAtCode, dropEq_code, RTree.code]
    · simp [RTree.dropAt, dropAtCode, dropEq_code, RTree.code]
    · simp [RTree.dropAt, dropAtCode, dropEq_code, RTree.code]

/-- The key of the crossing of the deleted `P`, on the tokens. -/
def pKeyCode (root : Bool) (k : ℕ) (c : List ℕ) : Option ℕ :=
  if root ∧ c.getD 0 9 = 1 then bodyKeyCode k (c.drop 4) else bodyKeyCode k c

theorem pKey_code (root : Bool) (k : ℕ) (t : RTree) : t.pKey root k = pKeyCode root k t.code := by
  cases root
  · simp [RTree.pKey, pKeyCode, bodyChainKey_code]
  · rcases t with ⟨_ | ⟨u, cs⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, z, e⟩ | c
    · simp [RTree.pKey, pKeyCode, bodyChainKey_code, RTree.code, RForest.code, RForest.length]
    · simp [RTree.pKey, pKeyCode, bodyChainKey_code, RTree.code, RForest.code, RForest.length]
    · simp [RTree.pKey, pKeyCode, bodyChainKey_code, RTree.code]
    · simp [RTree.pKey, pKeyCode, bodyChainKey_code, RTree.code]
    · simp [RTree.pKey, pKeyCode, bodyChainKey_code, RTree.code]

end SymPlGH.Paper.Section14Record
