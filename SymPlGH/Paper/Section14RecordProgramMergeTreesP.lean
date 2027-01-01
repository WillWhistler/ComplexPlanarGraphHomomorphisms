module

public import SymPlGH.Paper.Section14RecordProgramMergeTrees
public import SymPlGH.Paper.Section14RecordProgramUbCode
public import SymPlGH.Paper.Section14RecordProgramLeafChains

/-!
# The machines of the trees of the merge (proof of Theorem 14.10, `The diagram`)

The chain on a corner, the tree without it below the root crossing, the key of the crossing of the deleted `P` and
the root crossing, read off the tokens (`dropAtP`, `pKeyP`, `rootCrossP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run subP subP_run notP notP_run)

section Machines

variable {J : Type} {eJ : BitEncoding J}

/-- Both tests hold. -/
def mtAndP (x y : Program J Bool eJ BB) : Program J Bool eJ BB := ifProgram x y (constant _ BB false)
/-- One of the tests holds. -/
def mtOrP (x y : Program J Bool eJ BB) : Program J Bool eJ BB := ifProgram x (constant _ BB true) y

@[simp] theorem mtAndP_run (x y : Program J Bool eJ BB) (j : J) : (mtAndP x y).run j = (x.run j && y.run j) := by
  simp only [mtAndP, ifProgram_run, constant_run]; cases x.run j <;> rfl
@[simp] theorem mtOrP_run (x y : Program J Bool eJ BB) (j : J) : (mtOrP x y).run j = (x.run j || y.run j) := by
  simp only [mtOrP, ifProgram_run, constant_run]; cases x.run j <;> rfl

/-- A token, with a default. -/
def mtTokP (c : Program J (List ℕ) eJ LNB) (i d : ℕ) : Program J ℕ eJ NB := getDP (natProgram i) c d

@[simp] theorem mtTokP_run (c : Program J (List ℕ) eJ LNB) (i d : ℕ) (j : J) : (mtTokP c i d).run j = (c.run j).getD i d := by
  simp [mtTokP]

/-- **The chain on the corner `k`**, on the tokens (`chainToCode`). -/
def chainToCP (k : Program J ℕ eJ NB) (c : Program J (List ℕ) eJ LNB) : Program J Bool eJ BB :=
  mtOrP (mtAndP (isNatProgram (mtTokP c 0 9) 3) (eqP' (mtTokP c 1 0) k))
    (mtAndP (mtAndP (isNatProgram (mtTokP c 0 9) 1) (isNatProgram (mtTokP c 4 9) 3)) (eqP' (mtTokP c 5 0) k))
where eqP' (a b : Program J ℕ eJ NB) : Program J Bool eJ BB := SymPlGH.Record.Direct.CoreProg.eqP a b

theorem chainToCP_run (k : Program J ℕ eJ NB) (c : Program J (List ℕ) eJ LNB) (j : J) :
    (chainToCP k c).run j = chainToCode (k.run j) (c.run j) := by
  simp [chainToCP, chainToCP.eqP', chainToCode, SymPlGH.Record.Direct.CoreProg.eqP_run]

/-- The tokens after the first leg that is a chain: two tokens for a corner, six for a crossing over one. -/
def mtRestP (c : Program J (List ℕ) eJ LNB) : Program J (List ℕ) eJ LNB :=
  dropP (ifProgram (isNatProgram (mtTokP c 2 9) 3) (natProgram 4) (natProgram 8)) c

/-- **The tree without the chain on `k` at its first child or as the whole tree**, on the tokens (`dropEqCode`). -/
def dropEqCP (k : Program J ℕ eJ NB) (c : Program J (List ℕ) eJ LNB) : Program J (List ℕ) eJ LNB :=
  ifProgram (mtAndP (isNatProgram (mtTokP c 0 9) 0) (notP (isNatProgram (mtTokP c 1 0) 0)))
    (ifProgram (chainToCP k (dropP (natProgram 2) c))
      (ifProgram (isNatProgram (subP (mtTokP c 1 0) (natProgram 1)) 1) (mtRestP c)
        (appP (numsP [natProgram 0, subP (mtTokP c 1 0) (natProgram 1)]) (mtRestP c)))
      c)
    (ifProgram (chainToCP k c) (numsP [natProgram 0, natProgram 0]) c)

theorem dropEqCP_run (k : Program J ℕ eJ NB) (c : Program J (List ℕ) eJ LNB) (j : J) :
    (dropEqCP k c).run j = dropEqCode (k.run j) (c.run j) := by
  unfold dropEqCode
  simp only [dropEqCP, ifProgram_run, mtAndP_run, isNatProgram_run, mtTokP_run, notP_run, chainToCP_run, dropP_run, natProgram_run,
    subP_run, mtRestP, appP_run, numsP_run, List.map_cons, List.map_nil]
  by_cases h0 : (c.run j).getD 0 9 = 0 <;> by_cases h1 : (c.run j).getD 1 0 = 0 <;> simp only [h0, h1, decide_true,
    decide_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
    if_true, if_false, Bool.false_eq_true, not_true, not_false_eq_true, and_true, and_false, true_and, false_and]
  all_goals first
    | rfl
    | (split_ifs <;> simp_all <;> omega)

/-- **The tree without the chain on `k`, below the root crossing when `root`** (`RTree.dropAt`). -/
def dropAtP (root : Program J Bool eJ BB) (k : Program J ℕ eJ NB) (t : Program J RTree eJ rtreeBits) :
    Program J RTree eJ rtreeBits :=
  rtreeP (ifProgram (mtAndP root (isNatProgram (mtTokP (rtreeCodeP t) 0 9) 1))
      (appP (takeP (natProgram 4) (rtreeCodeP t)) (dropEqCP k (dropP (natProgram 4) (rtreeCodeP t))))
      (dropEqCP k (rtreeCodeP t)))
    (fun j => (t.run j).dropAt (root.run j) (k.run j)) fun j => by
      rw [dropAt_code, dropAtCode]
      simp only [ifProgram_run, mtAndP_run, isNatProgram_run, mtTokP_run, rtreeCodeP_run, appP_run, takeP_run, natProgram_run,
        dropEqCP_run, dropP_run]
      by_cases h : (root.run j && decide (((t.run j).code).getD 0 9 = 1)) = true
      · rw [if_pos h, if_pos (by simpa using h)]
      · rw [if_neg h, if_neg (by simpa using h)]

@[simp] theorem dropAtP_run (root : Program J Bool eJ BB) (k : Program J ℕ eJ NB) (t : Program J RTree eJ rtreeBits)
    (j : J) : (dropAtP root k t).run j = (t.run j).dropAt (root.run j) (k.run j) := rfl

/-- **The key of the crossing of the chain on `k`**, on the tokens (`chainKeyCode`). -/
def chainKeyCP (k : Program J ℕ eJ NB) (c : Program J (List ℕ) eJ LNB) : Program J (Option ℕ) eJ (optionBitEncoding NB) :=
  ifProgram (mtAndP (mtAndP (isNatProgram (mtTokP c 0 9) 1) (isNatProgram (mtTokP c 4 9) 3))
      (SymPlGH.Record.Direct.CoreProg.eqP (mtTokP c 5 0) k))
    ((optionSome NB).comp (mtTokP c 1 0)) (constant _ (optionBitEncoding NB) none)

theorem chainKeyCP_run (k : Program J ℕ eJ NB) (c : Program J (List ℕ) eJ LNB) (j : J) :
    (chainKeyCP k c).run j = chainKeyCode (k.run j) (c.run j) := by
  unfold chainKeyCode
  simp only [chainKeyCP, ifProgram_run, mtAndP_run, isNatProgram_run, mtTokP_run, SymPlGH.Record.Direct.CoreProg.eqP_run,
    Program.comp_run, Function.comp_apply, optionSome_run, constant_run]
  by_cases h : (c.run j).getD 0 9 = 1 ∧ (c.run j).getD 4 9 = 3 ∧ (c.run j).getD 5 0 = k.run j
  · rw [if_pos h]
    simp only [List.getD_eq_getElem?_getD] at h ⊢
    simp [h]
  · rw [if_neg h]
    have : ¬ ((decide ((c.run j).getD 0 9 = 1) && decide ((c.run j).getD 4 9 = 3)) &&
        decide ((c.run j).getD 5 0 = k.run j)) = true := by simpa [and_assoc] using h
    rw [if_neg this]

/-- The key of the chain on `k` at the first child or as the whole tree (`bodyKeyCode`). -/
def bodyKeyCP (k : Program J ℕ eJ NB) (c : Program J (List ℕ) eJ LNB) : Program J (Option ℕ) eJ (optionBitEncoding NB) :=
  ifProgram (mtAndP (isNatProgram (mtTokP c 0 9) 0) (notP (isNatProgram (mtTokP c 1 0) 0))) (chainKeyCP k (dropP (natProgram 2) c))
    (chainKeyCP k c)

theorem bodyKeyCP_run (k : Program J ℕ eJ NB) (c : Program J (List ℕ) eJ LNB) (j : J) :
    (bodyKeyCP k c).run j = bodyKeyCode (k.run j) (c.run j) := by
  unfold bodyKeyCode
  simp only [bodyKeyCP, ifProgram_run, mtAndP_run, isNatProgram_run, mtTokP_run, notP_run, chainKeyCP_run, dropP_run, natProgram_run]
  by_cases h0 : (c.run j).getD 0 9 = 0 <;> by_cases h1 : (c.run j).getD 1 0 = 0 <;> simp [h0, h1]

/-- **The key of the crossing of the deleted `P`** (`RTree.pKey`). -/
def pKeyP (root : Program J Bool eJ BB) (k : Program J ℕ eJ NB) (t : Program J RTree eJ rtreeBits) :
    Program J (Option ℕ) eJ (optionBitEncoding NB) :=
  ifProgram (mtAndP root (isNatProgram (mtTokP (rtreeCodeP t) 0 9) 1)) (bodyKeyCP k (dropP (natProgram 4) (rtreeCodeP t)))
    (bodyKeyCP k (rtreeCodeP t))

theorem pKeyP_run (root : Program J Bool eJ BB) (k : Program J ℕ eJ NB) (t : Program J RTree eJ rtreeBits) (j : J) :
    (pKeyP root k t).run j = (t.run j).pKey (root.run j) (k.run j) := by
  rw [pKey_code, pKeyCode]
  simp only [pKeyP, ifProgram_run, mtAndP_run, isNatProgram_run, mtTokP_run, rtreeCodeP_run, bodyKeyCP_run, dropP_run, natProgram_run]
  by_cases h : (root.run j && decide (((t.run j).code).getD 0 9 = 1)) = true
  · rw [if_pos h, if_pos (by simpa using h)]
  · rw [if_neg h, if_neg (by simpa using h)]

/-- **The root crossing of a tree** (`RTree.rootCross?`). -/
def rootCrossP (t : Program J RTree eJ rtreeBits) : Program J (Option (ℕ × ℕ × Bool)) eJ (optionBitEncoding chainEntryBits) :=
  ifProgram (isNatProgram (mtTokP (rtreeCodeP t) 0 9) 1)
    ((optionSome chainEntryBits).comp ((mtTokP (rtreeCodeP t) 1 0).fanout ((mtTokP (rtreeCodeP t) 2 0).fanout
      (isNatProgram (mtTokP (rtreeCodeP t) 3 0) 1))))
    (constant _ _ none)

theorem rootCrossP_run (t : Program J RTree eJ rtreeBits) (j : J) : (rootCrossP t).run j = (t.run j).rootCross? := by
  rw [rootCross_code, rootCrossCode]
  simp only [rootCrossP, ifProgram_run, isNatProgram_run, mtTokP_run, rtreeCodeP_run, Program.comp_run, Function.comp_apply,
    optionSome_run, Program.fanout_run, constant_run]
  by_cases h : ((t.run j).code).getD 0 9 = 1 <;> simp [h]

end Machines

end SymPlGH.Paper.Section14Record
