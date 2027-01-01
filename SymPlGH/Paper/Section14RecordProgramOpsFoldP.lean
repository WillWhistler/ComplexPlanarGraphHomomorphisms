module

public import SymPlGH.Paper.Section14RecordProgramOpsFold
public import SymPlGH.Even.Direct.Core.CoreReadProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics

/-!
# The machine of a fold of the trees (proof of Lemma 14.23)

`FoldAlg.tokStepP` is one step of the machine that reads a tree on its tokens (`FoldAlg.tokStep`), built from the
machines of the four rules of the fold (`stepP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run bandProgram bandProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run notP notP_run subP subP_run)

namespace FoldAlg

variable {V S : Type} {eV : BitEncoding V} {eS : BitEncoding S} (A : FoldAlg V S eV eS)

/-- The encoding of an open node. -/
abbrev foldFrameBits (eV : BitEncoding V) : BitEncoding (FoldFrame V) :=
  prodBitEncoding NB (prodBitEncoding LNB (prodBitEncoding NB (listBitEncoding eV)))

/-- The encoding of a state of the machine. -/
abbrev fstBits (eV : BitEncoding V) (eS : BitEncoding S) : BitEncoding (FSt V S) :=
  prodBitEncoding LNB (prodBitEncoding (listBitEncoding (foldFrameBits eV)) (prodBitEncoding (optionBitEncoding eV) eS))

/-- The input of a step: a state and an entry of the list that counts the steps. -/
abbrev stepInBits (eV : BitEncoding V) (eS : BitEncoding S) : BitEncoding (FSt V S × ℕ) :=
  prodBitEncoding (fstBits eV eS) NB

section Parts

variable {I : Type} {eI : BitEncoding I}

/-- The parts of an open node. -/
def fTag (f : Program I (FoldFrame V) eI (foldFrameBits eV)) : Program I ℕ eI NB := (projectFirst NB _).comp f
def fFl (f : Program I (FoldFrame V) eI (foldFrameBits eV)) : Program I (List ℕ) eI LNB :=
  (projectFirst LNB _).comp ((projectSecond NB _).comp f)
def fRem (f : Program I (FoldFrame V) eI (foldFrameBits eV)) : Program I ℕ eI NB :=
  (projectFirst NB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp f))
def fDone (f : Program I (FoldFrame V) eI (foldFrameBits eV)) : Program I (List V) eI (listBitEncoding eV) :=
  (projectSecond NB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp f))

@[simp] theorem fTag_run (f : Program I (FoldFrame V) eI (foldFrameBits eV)) (i : I) : (fTag f).run i = (f.run i).1 := rfl
@[simp] theorem fFl_run (f : Program I (FoldFrame V) eI (foldFrameBits eV)) (i : I) : (fFl f).run i = (f.run i).2.1 := rfl
@[simp] theorem fRem_run (f : Program I (FoldFrame V) eI (foldFrameBits eV)) (i : I) :
    (fRem f).run i = (f.run i).2.2.1 := rfl
@[simp] theorem fDone_run (f : Program I (FoldFrame V) eI (foldFrameBits eV)) (i : I) :
    (fDone f).run i = (f.run i).2.2.2 := rfl

/-- An open node from its parts. -/
def mkFrame (t : Program I ℕ eI NB) (fl : Program I (List ℕ) eI LNB) (rem : Program I ℕ eI NB)
    (done : Program I (List V) eI (listBitEncoding eV)) : Program I (FoldFrame V) eI (foldFrameBits eV) :=
  t.fanout (fl.fanout (rem.fanout done))

@[simp] theorem mkFrame_run (t : Program I ℕ eI NB) (fl : Program I (List ℕ) eI LNB) (rem : Program I ℕ eI NB)
    (done : Program I (List V) eI (listBitEncoding eV)) (i : I) :
    (mkFrame t fl rem done).run i = (t.run i, fl.run i, rem.run i, done.run i) := rfl

/-- A state from its parts. -/
def mkX (r : Program I (List ℕ) eI LNB) (stk : Program I (List (FoldFrame V)) eI (listBitEncoding (foldFrameBits eV)))
    (p : Program I (Option V) eI (optionBitEncoding eV)) (st : Program I S eI eS) :
    Program I (FSt V S) eI (fstBits eV eS) :=
  r.fanout (stk.fanout (p.fanout st))

@[simp] theorem mkX_run (r : Program I (List ℕ) eI LNB)
    (stk : Program I (List (FoldFrame V)) eI (listBitEncoding (foldFrameBits eV)))
    (p : Program I (Option V) eI (optionBitEncoding eV)) (st : Program I S eI eS) (i : I) :
    (mkX r stk p st).run i = (r.run i, stk.run i, p.run i, st.run i) := rfl

end Parts

/-! ## The parts of a state -/

/-- The state. -/
abbrev stateXP : Program (FSt V S × ℕ) (FSt V S) (stepInBits eV eS) (fstBits eV eS) := projectFirst _ NB
/-- The tokens left. -/
def restP : Program (FSt V S × ℕ) (List ℕ) (stepInBits eV eS) LNB := (projectFirst LNB _).comp stateXP
/-- The open nodes. -/
def stkP : Program (FSt V S × ℕ) (List (FoldFrame V)) (stepInBits eV eS) (listBitEncoding (foldFrameBits eV)) :=
  (projectFirst _ _).comp ((projectSecond LNB _).comp stateXP)
/-- The value just finished. -/
def pendP : Program (FSt V S × ℕ) (Option V) (stepInBits eV eS) (optionBitEncoding eV) :=
  (projectFirst (optionBitEncoding eV) eS).comp ((projectSecond _ _).comp ((projectSecond LNB _).comp stateXP))
/-- The threaded state. -/
def stP : Program (FSt V S × ℕ) S (stepInBits eV eS) eS :=
  (projectSecond (optionBitEncoding eV) eS).comp ((projectSecond _ _).comp ((projectSecond LNB _).comp stateXP))

@[simp] theorem restP_run (x : FSt V S) (e : ℕ) : (restP (eV := eV) (eS := eS)).run (x, e) = x.1 := rfl
@[simp] theorem stkP_run (x : FSt V S) (e : ℕ) : (stkP (eV := eV) (eS := eS)).run (x, e) = x.2.1 := rfl
@[simp] theorem pendP_run (x : FSt V S) (e : ℕ) : (pendP (eV := eV) (eS := eS)).run (x, e) = x.2.2.1 := rfl
@[simp] theorem stP_run (x : FSt V S) (e : ℕ) : (stP (eV := eV) (eS := eS)).run (x, e) = x.2.2.2 := rfl

/-- The last open node. -/
def topP : Program (FSt V S × ℕ) (FoldFrame V) (stepInBits eV eS) (foldFrameBits eV) := getDP (natProgram 0) stkP frame₀
/-- The open nodes below the last. -/
def tailP : Program (FSt V S × ℕ) (List (FoldFrame V)) (stepInBits eV eS) (listBitEncoding (foldFrameBits eV)) :=
  dropP (natProgram 1) stkP
/-- No node is open. -/
def emptyP : Program (FSt V S × ℕ) Bool (stepInBits eV eS) BB := isNatProgram (lengthProgram stkP) 0
/-- A token of the tokens left. -/
def fTokP (j : ℕ) : Program (FSt V S × ℕ) ℕ (stepInBits eV eS) NB := getDP (natProgram j) restP 0
/-- A value as a present value. -/
def someV {I : Type} {eI : BitEncoding I} (v : Program I V eI eV) : Program I (Option V) eI (optionBitEncoding eV) :=
  (optionSome eV).comp v

theorem getD_zero_eq_headD {α : Type} (l : List α) (d : α) : l.getD 0 d = l.headD d := by cases l <;> rfl

@[simp] theorem topP_run (x : FSt V S) (e : ℕ) : (topP (eV := eV) (eS := eS)).run (x, e) = x.2.1.headD frame₀ := by
  simp only [topP, getDP_run, natProgram_run, stkP_run]; exact getD_zero_eq_headD _ _
@[simp] theorem tailP_run (x : FSt V S) (e : ℕ) : (tailP (eV := eV) (eS := eS)).run (x, e) = x.2.1.tail := by
  simp [tailP]
@[simp] theorem emptyP_run (x : FSt V S) (e : ℕ) : (emptyP (eV := eV) (eS := eS)).run (x, e) = x.2.1.isEmpty := by
  simp [emptyP]; cases x.2.1 <;> simp
@[simp] theorem fTokP_run (j : ℕ) (x : FSt V S) (e : ℕ) : (fTokP (eV := eV) (eS := eS) j).run (x, e) = x.1.getD j 0 := by
  simp [fTokP]
@[simp] theorem someV_run {I : Type} {eI : BitEncoding I} (v : Program I V eI eV) (i : I) :
    (someV v).run i = some (v.run i) := rfl

/-! ## The three moves of a step -/

/-- Deliver the value just finished to the last open node. -/
def deliverP : Program (FSt V S × ℕ) (FSt V S) (stepInBits eV eS) (fstBits eV eS) :=
  mkX restP (consP (mkFrame (fTag topP) (fFl topP) (subP (fRem topP) (natProgram 1))
      (appP (fDone topP) (singleProgram ((optionGetD eV A.v₀).comp pendP)))) tailP)
    (constant _ (optionBitEncoding eV) none) stP

/-- The end of the last open node. -/
def finishP : Program (FSt V S × ℕ) (V × S) (stepInBits eV eS) (prodBitEncoding eV eS) :=
  ifProgram (isNatProgram (fTag topP) 0) (A.eqP.comp ((fDone topP).fanout stP))
    (A.crossProgram.comp (((getDP (natProgram 0) (fFl topP) 0).fanout ((getDP (natProgram 1) (fFl topP) 0).fanout
      (isNatProgram (getDP (natProgram 2) (fFl topP) 0) 1))).fanout ((getDP (natProgram 0) (fDone topP) A.v₀).fanout stP)))

/-- Close the last open node. -/
def foldCloseP : Program (FSt V S × ℕ) (FSt V S) (stepInBits eV eS) (fstBits eV eS) :=
  mkX restP tailP (someV ((projectFirst eV eS).comp (finishP A))) ((projectSecond eV eS).comp (finishP A))

/-- The readout leaf at the tokens left. -/
def readoutQ : Program (FSt V S × ℕ) (V × S) (stepInBits eV eS) (prodBitEncoding eV eS) :=
  A.readoutP.comp (((fTokP 1).fanout ((fTokP 2).fanout ((fTokP 3).fanout (fTokP 4)))).fanout stP)

/-- The corner leaf at the tokens left. -/
def foldCornerQ : Program (FSt V S × ℕ) (V × S) (stepInBits eV eS) (prodBitEncoding eV eS) :=
  A.cornerP.comp ((fTokP 1).fanout stP)

/-- Read the first token of the next node. -/
def headerP : Program (FSt V S × ℕ) (FSt V S) (stepInBits eV eS) (fstBits eV eS) :=
  let tag : Program (FSt V S × ℕ) ℕ (stepInBits eV eS) NB := getDP (natProgram 0) restP 4
  ifProgram (isNatProgram tag 0)
    (mkX (dropP (natProgram 2) restP) (consP (mkFrame (natProgram 0) (constant _ LNB []) (fTokP 1)
      (constant _ (listBitEncoding eV) [])) stkP) pendP stP)
  (ifProgram (isNatProgram tag 1)
    (mkX (dropP (natProgram 4) restP) (consP (mkFrame (natProgram 1) (consP (fTokP 1) (consP (fTokP 2) (singleProgram (fTokP 3))))
      (natProgram 1) (constant _ (listBitEncoding eV) [])) stkP) pendP stP)
  (ifProgram (isNatProgram tag 2)
    (mkX (dropP (natProgram 5) restP) stkP (someV ((projectFirst eV eS).comp (readoutQ A)))
      ((projectSecond eV eS).comp (readoutQ A)))
  (ifProgram (isNatProgram tag 3)
    (mkX (dropP (natProgram 2) restP) stkP (someV ((projectFirst eV eS).comp (foldCornerQ A)))
      ((projectSecond eV eS).comp (foldCornerQ A)))
    stateXP)))

/-- **One step of the machine of the fold.** -/
def tokStepP : Program (FSt V S × ℕ) (FSt V S) (stepInBits eV eS) (fstBits eV eS) :=
  ifProgram ((optionIsSome eV).comp pendP) (ifProgram emptyP stateXP (deliverP A))
    (ifProgram (bandProgram (notP emptyP) (isNatProgram (fRem topP) 0)) (foldCloseP A) (headerP A))

theorem stepP_run (x : FSt V S) (e : ℕ) : (tokStepP A).run (x, e) = A.tokStep x := by
  obtain ⟨r, stk, p, st⟩ := x
  have hhd : r.getD 0 4 = r.headD 4 := getD_zero_eq_headD r 4
  simp only [tokStepP, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, pendP_run, emptyP_run,
    bandProgram_run, notP_run, isNatProgram_run, fRem_run, topP_run]
  unfold tokStep
  by_cases hp : p.isSome
  · simp only [hp, if_true]
    by_cases he : stk.isEmpty
    · simp [he]
    · simp only [he, if_false, Bool.false_eq_true]
      simp [deliverP]
  · simp only [hp, Bool.false_eq_true, if_false]
    split_ifs with h
    · simp [foldCloseP, finishP, finish, List.head?_eq_getElem?]
    · simp only [headerP, header, ifProgram_run, isNatProgram_run, getDP_run, natProgram_run, restP_run, hhd, decide_eq_true_eq]
      split_ifs <;> simp [readoutQ, foldCornerQ]

end FoldAlg

end SymPlGH.Paper.Section14Record
