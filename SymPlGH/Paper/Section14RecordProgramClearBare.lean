module

public import SymPlGH.Paper.Section14RecordProgramTreeDown
public import SymPlGH.Paper.Section14RecordProgramPieces
public import SymPlGH.Paper.Section14RecordProgramOpsNormP
public import SymPlGH.Paper.Section14RecordProgramFormsMachines
public import SymPlGH.Paper.Section14RecordMoveClearVertex
public import SymPlGH.Paper.Section14RecordProgramOpsRerootP

/-!
# The clearing of a tree as a fold with a rule on the way down (proof of Theorem 14.10, `Clearing`)

The clearing of a tree below a stack (`RTree.bare`, `RTree.bareGaps`) passes the node of the string of the stack
down to the leaves. As a fold with a rule on the way down (`bareAlg`) the threaded state is the list of the nodes of
the stacks of the open crossings (innermost first), the program and the next fresh key: a crossing pushes the node of
its stack joined with its own string (`pushNode`) on the way down and pops it at its end; a leaf gives its chain from
the innermost stack; an equality tensor joins the chains of its further legs, with the node of its stack as the gap
between two consecutive legs (`joinGaps`). The fold is the clearing with its gaps (`bareAlg_tree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run)

/-- A program of a list with one more entry in front. -/
def bConsP {J A : Type} {eJ : BitEncoding J} {eA : BitEncoding A} (x : Program J A eJ eA)
    (l : Program J (List A) eJ (listBitEncoding eA)) : Program J (List A) eJ (listBitEncoding eA) :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP x l

@[simp] theorem bConsP_run {J A : Type} {eJ : BitEncoding J} {eA : BitEncoding A} (x : Program J A eJ eA)
    (l : Program J (List A) eJ (listBitEncoding eA)) (j : J) : (bConsP x l).run j = x.run j :: l.run j := by
  simp [bConsP]

/-! ## Values and states -/

/-- A value of the clearing: the chains and the gaps between them. -/
abbrev BareV := List RTree × List (Option ℕ)

/-- A state of the clearing: the nodes of the stacks of the open crossings, the program and the next fresh key. -/
abbrev BareS := List (Option ℕ) × WordProgram × ℕ

abbrev bareVBits : BitEncoding BareV := prodBitEncoding (listBitEncoding rtreeBits) (listBitEncoding optNB)
abbrev bareSBits : BitEncoding BareS := prodBitEncoding (listBitEncoding optNB) (prodBitEncoding programBits NB)

/-- The node of the innermost stack. -/
def bareAcc (s : BareS) : Option ℕ := s.1.headD none

/-- The gaps of the legs of an equality tensor joined by the node of its stack. -/
def joinGaps (a : Option ℕ) : List BareV → List (Option ℕ)
  | [] => []
  | [v] => v.2
  | v :: w :: rest => v.2 ++ a :: joinGaps a (w :: rest)

theorem joinGaps_cons (a : Option ℕ) (v : BareV) : ∀ rest : List BareV,
    joinGaps a (v :: rest) = v.2 ++ rest.flatMap fun w => a :: w.2
  | [] => by simp [joinGaps]
  | w :: rest => by
    rw [joinGaps, joinGaps_cons a w rest]
    simp

theorem joinGaps_eq (a : Option ℕ) (vs : List BareV) :
    joinGaps a vs = (vs.mapIdx fun i v => (i, v)).flatMap fun p => (if p.1 = 0 then [] else [a]) ++ p.2.2 := by
  rcases vs with _ | ⟨v, rest⟩
  · rfl
  rw [joinGaps_cons, List.mapIdx_cons]
  simp only [List.flatMap_cons, if_true, List.nil_append]
  congr 1
  have : ∀ (l : List BareV) (k : ℕ), (l.mapIdx fun i v => (i + k + 1, v)).flatMap
      (fun p => (if p.1 = 0 then [] else [a]) ++ p.2.2) = l.flatMap fun w => a :: w.2 := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons w l ih =>
      intro k
      rw [List.mapIdx_cons, List.flatMap_cons, List.flatMap_cons]
      simp only [show 0 + k + 1 ≠ 0 by omega, if_false, List.singleton_append]
      congr 1
      rw [← ih (k + 1)]
      congr 1
      apply List.ext_getElem (by simp); intro n h₁ h₂; simp; omega
  have h := this rest 0
  simp only [Nat.add_zero] at h
  rw [← h]

/-- The chain of a leaf from the innermost stack, with the state after it. -/
def bareLeafOut (t : RTree) (s : BareS) : BareV × BareS :=
  (((t.bare (bareAcc s) s.2).1, []), (s.1, (t.bare (bareAcc s) s.2).2))

/-- The values of the further legs of an equality tensor below the stack `a`. -/
def bareVals (a : Option ℕ) : RForest → BState → List BareV
  | .nil, _ => []
  | .cons t rest, s => ((t.bare a s).1, t.bareGaps a s) :: bareVals a rest (t.bare a s).2

theorem bareVals_chains (a : Option ℕ) : ∀ (cs : RForest) (s : BState),
    (bareVals a cs s).flatMap Prod.fst = (RForest.bare a cs s).1
  | .nil, _ => rfl
  | .cons t rest, s => by simp [bareVals, RForest.bare, bareVals_chains a rest]

theorem bareVals_gaps (a : Option ℕ) (t : RTree) : ∀ (rest : RForest) (s : BState),
    joinGaps a (bareVals a (.cons t rest) s) = RForest.bareGaps a (.cons t rest) s
  | .nil, s => by simp [bareVals, joinGaps, RForest.bareGaps]
  | .cons t' rest, s => by
    have h := bareVals_gaps a t' rest (t.bare a s).2
    simp only [bareVals] at h ⊢
    rw [joinGaps, h, RForest.bareGaps]

/-! ## The rules as machines -/

section Parts

variable {J : Type} {eJ : BitEncoding J} (s : Program J BareS eJ bareSBits)

def bsStk : Program J (List (Option ℕ)) eJ (listBitEncoding optNB) := (projectFirst _ _).comp s
def bsWs : Program J WordProgram eJ programBits := (projectFirst programBits NB).comp ((projectSecond _ _).comp s)
def bsKey : Program J ℕ eJ NB := (projectSecond programBits NB).comp ((projectSecond _ _).comp s)
def bsAcc : Program J (Option ℕ) eJ optNB := getDP (natProgram 0) (bsStk s) none
def bsSome : Program J Bool eJ BB := (optionIsSome NB).comp (bsAcc s)
def bsP : Program J ℕ eJ NB := (optionGetD NB 0).comp (bsAcc s)

@[simp] theorem bsStk_run (j : J) : (bsStk s).run j = (s.run j).1 := rfl
@[simp] theorem bsWs_run (j : J) : (bsWs s).run j = (s.run j).2.1 := rfl
@[simp] theorem bsKey_run (j : J) : (bsKey s).run j = (s.run j).2.2 := rfl
@[simp] theorem bsAcc_run (j : J) : (bsAcc s).run j = bareAcc (s.run j) := by
  simp only [bsAcc, getDP_run, natProgram_run, bsStk_run, bareAcc]
  cases (s.run j).1 <;> rfl
@[simp] theorem bsSome_run (j : J) : (bsSome s).run j = (bareAcc (s.run j)).isSome := by simp [bsSome]
@[simp] theorem bsP_run (j : J) : (bsP s).run j = (bareAcc (s.run j)).getD 0 := by simp [bsP, optionGetD_run]

/-- A state from its parts. -/
def bsMk (stk : Program J (List (Option ℕ)) eJ (listBitEncoding optNB)) (ws : Program J WordProgram eJ programBits)
    (k : Program J ℕ eJ NB) : Program J BareS eJ bareSBits := stk.fanout (ws.fanout k)

@[simp] theorem bsMk_run (stk : Program J (List (Option ℕ)) eJ (listBitEncoding optNB))
    (ws : Program J WordProgram eJ programBits) (k : Program J ℕ eJ NB) (j : J) :
    (bsMk stk ws k).run j = (stk.run j, ws.run j, k.run j) := rfl

/-- **A leaf given by its tokens, as the chain of the clearing**: the leaf alone without a stack; below a stack `P`,
the crossing `κ P` over it, under the fresh key `κ`. -/
def chainOverP (code : Program J (List ℕ) eJ LNB) (t : J → RTree) (h : ∀ j, code.run j = (t j).code) :
    Program J RTree eJ rtreeBits :=
  ifProgram (bsSome s)
    (rtreeP (appP (numsP [natProgram 1, bsKey s, bsP s, natProgram 0]) code)
      (fun j => .crossing (s.run j).2.2 ((bareAcc (s.run j)).getD 0) false (t j)) fun j => by
        simp [RTree.code, h j])
    (rtreeP code t h)

theorem chainOverP_run (code : Program J (List ℕ) eJ LNB) (t : J → RTree) (h : ∀ j, code.run j = (t j).code)
    (j : J) : (chainOverP s code t h).run j = match bareAcc (s.run j) with
      | some P => .crossing (s.run j).2.2 P false (t j)
      | none => t j := by
  simp only [chainOverP, ifProgram_run, bsSome_run]
  rcases h : bareAcc (s.run j) with _ | P
  · simp [h]
  · show RTree.crossing _ ((bareAcc (s.run j)).getD 0) false (t j) = _
    rw [h]; rfl

/-- The state after a chain over a corner leaf or an empty equality tensor: one fresh key below a stack. -/
def keyStepP : Program J BareS eJ bareSBits :=
  ifProgram (bsSome s) (bsMk (bsStk s) (bsWs s) (addP (bsKey s) (natProgram 1))) s

theorem keyStepP_run (j : J) : (keyStepP s).run j = match bareAcc (s.run j) with
    | some _ => ((s.run j).1, (s.run j).2.1, (s.run j).2.2 + 1)
    | none => s.run j := by
  simp only [keyStepP, ifProgram_run, bsSome_run]
  rcases bareAcc (s.run j) with _ | P <;> rfl

end Parts

/-- The leaf output of an empty equality tensor. -/
def bareEmptyP {J : Type} {eJ : BitEncoding J} (s : Program J BareS eJ bareSBits) :
    Program J (BareV × BareS) eJ (prodBitEncoding bareVBits bareSBits) :=
  ((singleProgram (chainOverP s (numsP [natProgram 0, natProgram 0]) (fun _ => .equality .nil) fun _ => by
    simp [RTree.code, RForest.code, RForest.length])).fanout
    (constant _ (listBitEncoding optNB) [])).fanout (keyStepP s)

theorem bareEmptyP_run {J : Type} {eJ : BitEncoding J} (s : Program J BareS eJ bareSBits) (j : J) :
    (bareEmptyP s).run j = bareLeafOut (.equality .nil) (s.run j) := by
  simp only [bareEmptyP, Program.fanout_run, singleProgram_run, constant_run, keyStepP_run, bareLeafOut, chainOverP,
    ifProgram_run, bsSome_run, rtreeP_run]
  rcases h : bareAcc (s.run j) with _ | P
  · simp [RTree.bare, h]
  · simp [RTree.bare, h]

/-- The input of the rule of an equality tensor. -/
abbrev BEqIn := List BareV × BareS
abbrev bEqInBits : BitEncoding BEqIn := prodBitEncoding (listBitEncoding bareVBits) bareSBits

/-- **The rule of an equality tensor**: an empty one is a chain of its own; otherwise the chains of the legs, with
the gaps joined by the node of the stack. -/
def bareEqP : Program BEqIn (BareV × BareS) bEqInBits (prodBitEncoding bareVBits bareSBits) :=
  let vs : Program BEqIn (List BareV) bEqInBits (listBitEncoding bareVBits) := projectFirst _ _
  let s : Program BEqIn BareS bEqInBits bareSBits := projectSecond _ _
  let e : Program ((ℕ × BareV) × BEqIn) (ℕ × BareV) (prodBitEncoding (prodBitEncoding NB bareVBits) bEqInBits)
    (prodBitEncoding NB bareVBits) := entProgram _
  ifProgram (isNatProgram (lengthProgram vs) 0) (bareEmptyP s)
    (((flatMapWithProgram vs ((projectFirst (listBitEncoding rtreeBits) _).comp (entProgram _))).fanout
      (flatMapWithProgram (enumProgram vs) (appP
        (ifProgram (isNatProgram ((projectFirst NB _).comp e) 0) (constant _ (listBitEncoding optNB) []) (singleProgram (inProgram (bsAcc s))))
        ((projectSecond (listBitEncoding rtreeBits) (listBitEncoding optNB)).comp
          ((projectSecond NB _).comp e))))).fanout s)

theorem bareEqP_run (vs : List BareV) (s : BareS) : bareEqP.run (vs, s) =
    if vs = [] then bareLeafOut (.equality .nil) s else ((vs.flatMap Prod.fst, joinGaps (bareAcc s) vs), s) := by
  by_cases h : vs = []
  · subst h
    simp only [bareEqP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run,
      List.length_nil, decide_true, if_true]
    exact bareEmptyP_run _ _
  · have hl : vs.length ≠ 0 := by simpa using h
    simp only [bareEqP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run,
      hl, decide_false, Bool.false_eq_true, if_false, h]
    rw [joinGaps_eq]
    simp only [Program.fanout_run, flatMapWithProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run,
      entProgram_run, enumProgram_run, appP_run, ifProgram_run, isNatProgram_run, constant_run, singleProgram_run, inProgram_run, bsAcc_run,
      projectSecond_run]
    refine congrArg (fun x => ((List.flatMap Prod.fst vs, x), s)) ?_
    congr 1; funext p; by_cases hp : p.1 = 0 <;> simp [hp]

/-- The input of the rule on the way down. -/
abbrev BEnterIn := (ℕ × ℕ × Bool) × BareS
abbrev bEnterInBits : BitEncoding BEnterIn := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) bareSBits

/-- **The rule on the way down at a crossing**: the node of the stack joined with the string of the crossing is
pushed, with the nodes it writes into the program. -/
def bareEnterP : Program BEnterIn BareS bEnterInBits bareSBits :=
  let s : Program BEnterIn BareS bEnterInBits bareSBits := projectSecond _ _
  let p : Program BEnterIn ℕ bEnterInBits NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let inv : Program BEnterIn Bool bEnterInBits BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let some' (x : Program BEnterIn ℕ bEnterInBits NB) : Program BEnterIn (Option ℕ) bEnterInBits optNB :=
    (optionSome NB).comp x
  ifProgram (bsSome s)
    (ifProgram inv
      (bsMk (bConsP (some' (addP (lengthProgram (bsWs s)) (natProgram 1))) (bsStk s))
        (appP (bsWs s) (bConsP (dualNodeP p) (singleProgram (catNodeQ (lengthProgram (bsWs s)) (bsP s))))) (bsKey s))
      (bsMk (bConsP (some' (lengthProgram (bsWs s))) (bsStk s)) (appP (bsWs s) (singleProgram (catNodeQ p (bsP s)))) (bsKey s)))
    (ifProgram inv
      (bsMk (bConsP (some' (lengthProgram (bsWs s))) (bsStk s)) (appP (bsWs s) (singleProgram (dualNodeP p))) (bsKey s))
      (bsMk (bConsP (some' p) (bsStk s)) (bsWs s) (bsKey s)))

theorem bareEnterP_run (f : ℕ × ℕ × Bool) (s : BareS) : bareEnterP.run (f, s) =
    (some (pushNode s.2.1 (bareAcc s) f.2.1 f.2.2).1 :: s.1, (pushNode s.2.1 (bareAcc s) f.2.1 f.2.2).2, s.2.2) := by
  obtain ⟨k, p, inv⟩ := f
  simp only [bareEnterP, ifProgram_run, bsSome_run, projectSecond_run]
  rcases h : bareAcc s with _ | P <;> cases inv <;>
    simp [pushNode, bsMk_run, bConsP_run, appP_run, singleProgram_run, optionSome_run, h]

/-- **The rule at the end of a crossing**: the value of its child; the stack is popped. -/
def bareCrossP : Program ((ℕ × ℕ × Bool) × BareV × BareS) (BareV × BareS)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding bareVBits bareSBits))
    (prodBitEncoding bareVBits bareSBits) :=
  let s : Program ((ℕ × ℕ × Bool) × BareV × BareS) BareS _ bareSBits :=
    (projectSecond bareVBits bareSBits).comp (projectSecond _ _)
  ((projectFirst bareVBits bareSBits).comp (projectSecond _ _)).fanout
    (bsMk (SymPlGH.Record.Direct.CoreProg.dropP (natProgram 1) (bsStk s)) (bsWs s) (bsKey s))

theorem bareCrossP_run (f : ℕ × ℕ × Bool) (v : BareV) (s : BareS) :
    bareCrossP.run (f, v, s) = (v, (s.1.tail, s.2)) := by
  simp [bareCrossP, SymPlGH.Record.Direct.CoreProg.dropP_run]

/-- The input of the rule of a readout leaf. -/
abbrev BReadIn := (ℕ × ℕ × ℕ × ℕ) × BareS
abbrev bReadInBits : BitEncoding BReadIn :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) bareSBits

/-- **The rule of a readout leaf**: the leaf alone without a stack; below a stack `P`, the leaf absorbs it under a fresh
key, with a dual and two concatenations written into the program. -/
def bareReadoutP : Program BReadIn (BareV × BareS) bReadInBits (prodBitEncoding bareVBits bareSBits) :=
  let s : Program BReadIn BareS bReadInBits bareSBits := projectSecond _ _
  let f : Program BReadIn (ℕ × ℕ × ℕ × ℕ) bReadInBits _ := projectFirst _ _
  let key := (projectFirst NB _).comp f
  let k := (projectFirst NB _).comp ((projectSecond NB _).comp f)
  let z := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
  let d := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp f))
  ifProgram (bsSome s)
    (((singleProgram (rtreeP (numsP [natProgram 2, bsKey s, k, addP (lengthProgram (bsWs s)) (natProgram 2), addP d (natProgram 1)])
        (fun j => .readout (s.run j).2.2 (k.run j) ((s.run j).2.1.length + 2) (d.run j + 1)) fun j => by
          simp [RTree.code])).fanout (constant _ (listBitEncoding optNB) [])).fanout
      (bsMk (bsStk s) (appP (bsWs s) (bConsP (dualNodeP (bsP s)) (bConsP (catNodeQ (lengthProgram (bsWs s)) z)
        (singleProgram (catNodeQ (addP (lengthProgram (bsWs s)) (natProgram 1)) (bsP s)))))) (addP (bsKey s) (natProgram 1))))
    (((singleProgram (rtreeP (numsP [natProgram 2, key, k, z, d]) (fun j => .readout (key.run j) (k.run j) (z.run j) (d.run j))
        fun j => by simp [RTree.code])).fanout (constant _ (listBitEncoding optNB) [])).fanout s)

theorem bareReadoutP_run (f : ℕ × ℕ × ℕ × ℕ) (s : BareS) :
    bareReadoutP.run (f, s) = bareLeafOut (.readout f.1 f.2.1 f.2.2.1 f.2.2.2) s := by
  obtain ⟨key, k, z, d⟩ := f
  simp only [bareReadoutP, ifProgram_run, bsSome_run, projectSecond_run, bareLeafOut]
  rcases h : bareAcc s with _ | P
  · simp [RTree.bare, h]
  · simp [RTree.bare, h, absorbNodes, bsMk_run, bConsP_run, appP_run]

/-- **The rule of a corner leaf**: the leaf alone, or the crossing of the stack over it under a fresh key. -/
def bareCornerP : Program (ℕ × BareS) (BareV × BareS) (prodBitEncoding NB bareSBits)
    (prodBitEncoding bareVBits bareSBits) :=
  let s : Program (ℕ × BareS) BareS (prodBitEncoding NB bareSBits) bareSBits := projectSecond _ _
  let c : Program (ℕ × BareS) ℕ (prodBitEncoding NB bareSBits) NB := projectFirst _ _
  ((singleProgram (chainOverP s (numsP [natProgram 3, c]) (fun j => .corner (c.run j)) fun _ => rfl)).fanout
    (constant _ (listBitEncoding optNB) [])).fanout (keyStepP s)

theorem bareCornerP_run (c : ℕ) (s : BareS) : bareCornerP.run (c, s) = bareLeafOut (.corner c) s := by
  simp only [bareCornerP, Program.fanout_run, singleProgram_run, constant_run, keyStepP_run, bareLeafOut,
    projectSecond_run, chainOverP, ifProgram_run, bsSome_run, rtreeP_run]
  rcases h : bareAcc s with _ | P <;> simp [RTree.bare, h]

/-- **The clearing of a tree as a fold with a rule on the way down.** -/
def bareAlg : DownAlg BareV BareS bareVBits bareSBits where
  v₀ := ([], [])
  eqP := bareEqP
  enterP := bareEnterP
  crossProgram := bareCrossP
  readoutP := bareReadoutP
  cornerP := bareCornerP

mutual
/-- **The fold is the clearing with its gaps**, below the innermost stack of the state. -/
theorem bareAlg_tree : ∀ (t : RTree) (s : BareS), bareAlg.downTree t s =
    (((t.bare (bareAcc s) s.2).1, t.bareGaps (bareAcc s) s.2), (s.1, (t.bare (bareAcc s) s.2).2))
  | .equality .nil, s => by
    rw [DownAlg.downTree, DownAlg.downForest]
    show bareEqP.run ([], s) = _
    rw [bareEqP_run, if_pos rfl]
    simp [bareLeafOut, RTree.bareGaps]
  | .equality (.cons t rest), s => by
    rw [DownAlg.downTree, bareAlg_forest]
    show bareEqP.run _ = _
    rw [bareEqP_run, if_neg (by simp [bareVals]), bareVals_chains]
    simp only [show ∀ x, bareAcc (s.1, x) = bareAcc s from fun _ => rfl]
    rw [bareVals_gaps]
    generalize bareAcc s = a
    rcases a with _ | P <;> rfl
  | .crossing key p inv c, s => by
    rw [DownAlg.downTree]
    show bareCrossP.run ((key, p, inv), bareAlg.downTree c (bareEnterP.run ((key, p, inv), s))) = _
    rw [bareEnterP_run, bareAlg_tree c, bareCrossP_run]
    simp [RTree.bare, RTree.bareGaps, bareAcc]
  | .readout key k p d, s => by
    rw [DownAlg.downTree]
    show bareReadoutP.run _ = _
    rw [bareReadoutP_run]
    rcases h : bareAcc s with _ | P <;> simp [bareLeafOut, RTree.bareGaps, h]
  | .corner c, s => by
    rw [DownAlg.downTree]
    show bareCornerP.run _ = _
    rw [bareCornerP_run]
    rcases h : bareAcc s with _ | P <;> simp [bareLeafOut, RTree.bareGaps, h]

theorem bareAlg_forest : ∀ (cs : RForest) (s : BareS), bareAlg.downForest cs s =
    (bareVals (bareAcc s) cs s.2, (s.1, (RForest.bare (bareAcc s) cs s.2).2))
  | .nil, s => rfl
  | .cons t rest, s => by
    rw [DownAlg.downForest, bareAlg_tree t s]
    have h := bareAlg_forest rest (s.1, (t.bare (bareAcc s) s.2).2)
    simp only [bareAcc] at h ⊢
    rw [h]
    simp [bareVals, RForest.bare, bareAcc]
end

end SymPlGH.Paper.Section14Record
