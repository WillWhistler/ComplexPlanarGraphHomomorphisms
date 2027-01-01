module

public import SymPlGH.Paper.Section14RecordProgramOpsFoldSize

/-!
# The machine of a fold of the trees (proof of Lemma 14.23)

`FoldAlg.treeP` reads a tree on its tokens and a threaded state, makes `3 |code|` steps of the machine of the fold,
and returns the value and the state at the end. It computes the fold (`treeP_run`) when the rules keep bounds
(`FoldGood`) whose bits, with the tokens, fit the budget `a (bits + 1)^b` of the machine.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

namespace FoldAlg

variable {V S : Type} {eV : BitEncoding V} {eS : BitEncoding S} (A : FoldAlg V S eV eS)

/-- The encoding of a tree with a threaded state. -/
abbrev foldTreeInBits (eS : BitEncoding S) : BitEncoding (RTree × S) := prodBitEncoding rtreeBits eS

/-- The first state: the tokens of the tree, nothing open, the threaded state. -/
def initP : Program (RTree × S) (FSt V S) (foldTreeInBits eS) (fstBits eV eS) :=
  mkX (rtreeCodeP (projectFirst rtreeBits eS)) (constant _ (listBitEncoding (foldFrameBits eV)) [])
    (constant _ (optionBitEncoding eV) none) (projectSecond rtreeBits eS)

/-- The list that counts the steps: the tokens three times. -/
def ticksP : Program (RTree × S) (List ℕ) (foldTreeInBits eS) LNB :=
  appP (rtreeCodeP (projectFirst rtreeBits eS)) (appP (rtreeCodeP (projectFirst rtreeBits eS))
    (rtreeCodeP (projectFirst rtreeBits eS)))

/-- The steps of the machine, within the budget. -/
def runP (s₀ : S) (a b : ℕ) : Program (RTree × S) (FSt V S) (foldTreeInBits eS) (fstBits eV eS) :=
  repeatP (tokStepP A) ([], [], none, s₀) a b initP ticksP

/-- **The machine of the fold**, within the budget `a (bits + 1)^b` (`s₀` is the state written on overflow). -/
def treeP (s₀ : S) (a b : ℕ) : Program (RTree × S) (V × S) (foldTreeInBits eS) (prodBitEncoding eV eS) :=
  ((optionGetD eV A.v₀).comp ((projectFirst (optionBitEncoding eV) eS).comp ((projectSecond _ _).comp
      ((projectSecond LNB _).comp (A.runP s₀ a b))))).fanout
    ((projectSecond (optionBitEncoding eV) eS).comp ((projectSecond _ _).comp ((projectSecond LNB _).comp
      (A.runP s₀ a b))))

theorem stateAfter_stepP : ∀ (l : List ℕ) (x : FSt V S), stateAfter (tokStepP A).run x l = A.tokStep^[l.length] x
  | [], _ => rfl
  | e :: l, x => by
      rw [stateAfter, List.foldl_cons, ← stateAfter, stepP_run, stateAfter_stepP l, List.length_cons,
        Function.iterate_succ_apply]

/-- **The machine computes the fold**, when the rules keep bounds `QV`, `QS` with values and states of at most `B`
bits over the `3 |code|` steps, and the states of the machine (`foldStateBound`, with `M` above every token and `1`)
fit the budget. -/
theorem treeP_run (s₀ : S) (a b : ℕ) (t : RTree) (s : S) {QV : ℕ → V → Prop} {QS : ℕ → S → Prop} {μ : V → ℕ} {c : ℕ}
    (M B : ℕ) (G : A.FoldGood M QV QS μ c) (hs : QS 0 s) (hM : 1 ≤ M) (htok : ∀ y ∈ t.code, y ≤ M)
    (hV : ∀ n ≤ 3 * t.code.length, ∀ v, QV n v → μ v ≤ 2 * c * n → eV.size v ≤ B)
    (hS : ∀ n ≤ 3 * t.code.length, ∀ s', QS n s' → eS.size s' ≤ B)
    (hbud : foldStateBound M t.code.length B ≤ a * ((foldTreeInBits eS).size (t, s) + 1) ^ b) :
    (A.treeP s₀ a b).run (t, s) = A.tree t s := by
  have hinit : (initP (eV := eV) (eS := eS)).run (t, s) = (t.code, [], none, s) := rfl
  have hticks : (ticksP (eS := eS)).run (t, s) = t.code ++ (t.code ++ t.code) := by simp [ticksP]
  have hinv0 : Inv QV QS μ c M t.code.length 0 ((t.code, [], none, s) : FSt V S) :=
    ⟨htok, by simp, by simp, hs, by simp [foldWeight], by simp [totalμ]⟩
  have hrun : (A.runP s₀ a b).run (t, s) = A.tokStep^[3 * t.code.length] (t.code, [], none, s) := by
    unfold runP
    rw [repeatP_run, hinit, hticks, stateAfter_stepP]
    · congr 1; simp; omega
    · intro consumed remaining he
      rw [hinit, stateAfter_stepP]
      have hl : consumed.length ≤ 3 * t.code.length := by
        have := congrArg List.length he; rw [hticks] at this; simp at this; omega
      refine le_trans (size_le (inv_iterate G hM hinv0 _) (hV _ hl) (hS _ hl)) hbud
  have hfin := A.foldStep_iterate t s (3 * t.code.length) (by have := RTree.nodes_le_code t; omega)
  have e : (A.treeP s₀ a b).run (t, s) = (((A.runP s₀ a b).run (t, s)).2.2.1.getD A.v₀,
      ((A.runP s₀ a b).run (t, s)).2.2.2) := by simp [treeP]
  rw [e, hrun, hfin]
  rfl

end FoldAlg

end SymPlGH.Paper.Section14Record
