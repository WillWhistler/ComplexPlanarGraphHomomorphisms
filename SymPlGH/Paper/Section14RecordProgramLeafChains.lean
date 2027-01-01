module

public import SymPlGH.Paper.Section14RecordLeafChains
public import SymPlGH.Paper.Section14RecordProgramOpsM2Close
public import SymPlGH.Paper.Section14RecordProgramEntrance

/-!
# The machines of the chains of closings and cups of the shaded doubled leaf (proof of Lemma 14.23)

The closings of the removed crossings and the cups placed on a box are maps over their entries
(`slStubCloses_eq`, `slCupChain_eq`): the state before the entry `j` is read off the first `j` entries. So each
loop is computed by a machine making one map over the enumerated entries (`stubClosesP_run`, `cupChainP_run`), for
every input. The letters of a closing are read by the lengths of the words of the current program (`wordLensProgram`),
never by the words themselves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run takeP takeP_run mapWithProgram mapWithProgram_run entProgram
  entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run enumProgram enumProgram_run idxOfProgram idxOfProgram_run
  wordLensProgram wordLensProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run)
open M2Close (clMkFormP clMkFormP_run clFNodeP clFNodeP_run clFRightP clFRightP_run clFLeftP clFLeftP_run clFMapP
  clFMapP_run)

/-- The encoding of an entry of a chain: a number, a node of the program and a passage. -/
abbrev chainEntryBits : BitEncoding (ℕ × ℕ × Bool) := prodBitEncoding NB (prodBitEncoding NB BB)

/-- The encoding of the entries of a chain. -/
abbrev chainBits : BitEncoding (List (ℕ × ℕ × Bool)) := listBitEncoding chainEntryBits

section Parts

variable {J : Type} {eJ : BitEncoding J}

/-- The number of an entry. -/
def chFstP (z : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) : Program J ℕ eJ NB := (projectFirst NB _).comp z
/-- The node of an entry. -/
def chNodeP (z : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) : Program J ℕ eJ NB :=
  (projectFirst NB BB).comp ((projectSecond NB _).comp z)
/-- The passage of an entry. -/
def chInvP (z : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) : Program J Bool eJ BB :=
  (projectSecond NB BB).comp ((projectSecond NB _).comp z)

@[simp] theorem chFstP_run (z : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) (i : J) :
    (chFstP z).run i = (z.run i).1 := rfl
@[simp] theorem chNodeP_run (z : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) (i : J) :
    (chNodeP z).run i = (z.run i).2.1 := rfl
@[simp] theorem chInvP_run (z : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) (i : J) :
    (chInvP z).run i = (z.run i).2.2 := rfl

/-- The key of an item. -/
def itKeyP (it : Program J RItem eJ ritemBits) : Program J ℕ eJ NB :=
  (projectFirst NB _).comp ((injOutP _ RItem.toFields RItem.toFields_injective).comp it)
/-- The node of an item. -/
def itNodeP (it : Program J RItem eJ ritemBits) : Program J ℕ eJ NB :=
  (projectSecond _ NB).comp ((projectSecond NB _).comp ((injOutP _ RItem.toFields RItem.toFields_injective).comp it))

@[simp] theorem itKeyP_run (it : Program J RItem eJ ritemBits) (i : J) : (itKeyP it).run i = (it.run i).key := rfl
@[simp] theorem itNodeP_run (it : Program J RItem eJ ritemBits) (i : J) : (itNodeP it).run i = (it.run i).node := rfl

variable (Z : Program J (List (ℕ × ℕ × Bool)) eJ chainBits) (j : Program J ℕ eJ NB)

/-- The duals written by the first `j` entries. -/
def chainDualsP : Program J WordProgram eJ programBits :=
  flatMapWithProgram (takeP j Z) (ifProgram (chInvP (entProgram chainEntryBits)) (constant _ programBits [])
    (singleProgram (dualNodeP (chNodeP (entProgram chainEntryBits)))))

theorem filterMap_dual_eq_flatMap (l : List (ℕ × ℕ × Bool)) :
    (l.filterMap fun z => if z.2.2 then none else some (NativeOwner.WordNode.dual z.2.1 : NativeOwner.WordNode ℕ ℕ)) =
      l.flatMap fun z => if z.2.2 then [] else [.dual z.2.1] := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [List.filterMap_cons, List.flatMap_cons, ih]
    cases z.2.2 <;> rfl

@[simp] theorem chainDualsP_run (i : J) : (chainDualsP Z j).run i = chainDuals (Z.run i) (j.run i) := by
  simp only [chainDualsP, flatMapWithProgram_run, takeP_run, ifProgram_run, chInvP_run, entProgram_run, constant_run, singleProgram_run,
    dualNodeP_run, chNodeP_run, chainDuals, filterMap_dual_eq_flatMap]

variable (w : Program J WordProgram eJ programBits)

/-- The program before the entry `j`. -/
def chainProgP : Program J WordProgram eJ programBits := appP w (chainDualsP Z j)

@[simp] theorem chainProgP_run (i : J) : (chainProgP Z j w).run i = chainProg (w.run i) (Z.run i) (j.run i) := by
  simp [chainProgP, chainProg]

/-- The near node of an entry `z` at `j`. -/
def chainNearP (z : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) : Program J ℕ eJ NB :=
  ifProgram (chInvP z) (chNodeP z) (lengthProgram (chainProgP Z j w))

@[simp] theorem chainNearP_run (z : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) (i : J) :
    (chainNearP Z j w z).run i = chainNear (w.run i) (Z.run i) (j.run i) (z.run i) := by
  simp [chainNearP, chainNear]

/-- The form before the entry `j`, on `n` old nodes. -/
def chainFormP (n : Program J ℕ eJ NB) (f : Program J BVForm eJ bvformBits) : Program J BVForm eJ bvformBits :=
  let t : Program J ℕ eJ NB := addP n (addP j j)
  ifProgram (eqP j (natProgram 0)) f (clMkFormP (subP t (natProgram 1)) (clFRightP f) (clFLeftP f) (subP t (natProgram 2)))

@[simp] theorem chainFormP_run (n : Program J ℕ eJ NB) (f : Program J BVForm eJ bvformBits) (i : J) :
    (chainFormP j n f).run i = chainForm (n.run i) (f.run i) (j.run i) := by
  simp only [chainFormP, ifProgram_run, eqP_run, natProgram_run, clMkFormP_run, subP_run, addP_run, clFRightP_run,
    clFLeftP_run, chainForm]
  by_cases h : j.run i = 0
  · simp [h]
  · simp only [h, decide_false, if_false, Bool.false_eq_true]
    congr 2 <;> omega

variable (I : Program J (List RItem) eJ (listBitEncoding ritemBits))

/-- The reading before the closing `j`. -/
def closeItemsP : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  filterWithProgram I (notP (memP (itKeyP (entProgram ritemBits)) (inProgram (mapWithProgram (takeP j Z) (chFstP (entProgram chainEntryBits))))))

@[simp] theorem closeItemsP_run (i : J) : (closeItemsP Z j I).run i = closeItems (I.run i) (Z.run i) (j.run i) := by
  simp [closeItemsP, closeItems]

theorem takeWhile_key_ne (k : ℕ) : ∀ l : List RItem,
    l.takeWhile (fun it => decide (it.key ≠ k)) = l.take ((l.map RItem.key).idxOf k)
  | [] => rfl
  | it :: l => by
    by_cases h : it.key = k
    · simp [h, List.takeWhile_cons, List.idxOf_cons_self]
    · have e : (it.key :: l.map RItem.key).idxOf k = (l.map RItem.key).idxOf k + 1 := by
        simp [List.idxOf_cons, h]
      rw [List.takeWhile_cons, List.map_cons, e, List.take_succ_cons, ← takeWhile_key_ne k l]
      simp [h]

/-- The letter of the closing of an entry `z` at `j`. -/
def chainCloseAtP (z : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) : Program J ℕ eJ NB :=
  let its := closeItemsP Z j I
  let tw := takeP (idxOfProgram (chFstP z) (mapWithProgram its (itKeyP (entProgram ritemBits)))) its
  sumP (mapWithProgram tw (getDP (itNodeP (entProgram ritemBits)) (inProgram (wordLensProgram.comp (chainProgP Z j w))) 0))

@[simp] theorem chainCloseAtP_run (z : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) (i : J) :
    (chainCloseAtP Z j w I z).run i = closeAt (w.run i) (I.run i) (Z.run i) (j.run i) (z.run i) := by
  simp only [chainCloseAtP, sumP_run, mapWithProgram_run, takeP_run, idxOfProgram_run, chFstP_run, closeItemsP_run, itKeyP_run,
    entProgram_run, getDP_run, itNodeP_run, inProgram_run, Program.comp_run, wordLensProgram_run, chainProgP_run, closeAt,
    takeWhile_key_ne]

/-- A closing node. -/
def closeNodeP (a k p : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  enodeP ((natProgram 5).fanout ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP a (SymPlGH.Evaluation.Odd.Record.EvenProg.consP k (singleProgram p))).fanout ((constant _ LNB []).fanout
    ((constant _ LNB []).fanout (constant _ (optionBitEncoding rtreeBits) none)))))
    (fun i => .close (a.run i) (k.run i) (p.run i)) fun i => by simp [ENode.fields]

/-- A node placing a cup. -/
def cupNodeP (p a k : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  enodeP ((natProgram 3).fanout ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP p (SymPlGH.Evaluation.Odd.Record.EvenProg.consP a (singleProgram k))).fanout ((constant _ LNB []).fanout
    ((constant _ LNB []).fanout (constant _ (optionBitEncoding rtreeBits) none)))))
    (fun i => .placeCup (p.run i) (a.run i) (k.run i)) fun i => by simp [ENode.fields]

@[simp] theorem closeNodeP_run (a k p : Program J ℕ eJ NB) (i : J) :
    (closeNodeP a k p).run i = .close (a.run i) (k.run i) (p.run i) := rfl
@[simp] theorem cupNodeP_run (p a k : Program J ℕ eJ NB) (i : J) :
    (cupNodeP p a k).run i = .placeCup (p.run i) (a.run i) (k.run i) := rfl

/-- The two closing nodes of a form. -/
def closeNodesP (f : Program J BVForm eJ bvformBits) (k p : Program J ℕ eJ NB) :
    Program J (List ENode) eJ (listBitEncoding enodeBits) :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP (closeNodeP (clFMapP f) k p) (singleProgram (closeNodeP (clFNodeP f) k p))

/-- The two cup nodes of a form. -/
def cupNodesP (f : Program J BVForm eJ bvformBits) (k p : Program J ℕ eJ NB) :
    Program J (List ENode) eJ (listBitEncoding enodeBits) :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP (cupNodeP p (clFMapP f) k) (singleProgram (cupNodeP p (clFNodeP f) k))

@[simp] theorem closeNodesP_run (f : Program J BVForm eJ bvformBits) (k p : Program J ℕ eJ NB) (i : J) :
    (closeNodesP f k p).run i = closeNodes (f.run i) (k.run i) (p.run i) := by
  simp [closeNodesP, closeNodes]
@[simp] theorem cupNodesP_run (f : Program J BVForm eJ bvformBits) (k p : Program J ℕ eJ NB) (i : J) :
    (cupNodesP f k p).run i = cupNodes (f.run i) (k.run i) (p.run i) := by
  simp [cupNodesP, cupNodes]

end Parts

/-! ## The two machines -/

section Chains

variable {I : Type} {eI : BitEncoding I}

/-- The input of the body of a chain: the position and the entry, with the input. -/
abbrev ChainAt (I : Type) := (ℕ × (ℕ × ℕ × Bool)) × I

/-- The position of the entry. -/
def chPosP : Program (ChainAt I) ℕ (prodBitEncoding (prodBitEncoding NB chainEntryBits) eI) NB :=
  (projectFirst NB _).comp (entProgram _)
/-- The entry. -/
def chEntP : Program (ChainAt I) (ℕ × ℕ × Bool) (prodBitEncoding (prodBitEncoding NB chainEntryBits) eI)
    chainEntryBits :=
  (projectSecond NB _).comp (entProgram _)

@[simp] theorem chPosP_run (a : ℕ × (ℕ × ℕ × Bool)) (i : I) : (chPosP (eI := eI)).run (a, i) = a.1 := rfl
@[simp] theorem chEntP_run (a : ℕ × (ℕ × ℕ × Bool)) (i : I) : (chEntP (eI := eI)).run (a, i) = a.2 := rfl

theorem mapIdx_eq_map_enum {α β : Type} (f : ℕ → α → β) (l : List α) :
    l.mapIdx f = (l.mapIdx fun k a => (k, a)).map fun x => f x.1 x.2 := by
  apply List.ext_getElem <;> simp

variable (Z : Program I (List (ℕ × ℕ × Bool)) eI chainBits) (Is : Program I (List RItem) eI (listBitEncoding ritemBits))
  (r : Program I Record eI recordData) (f : Program I BVForm eI bvformBits)

/-- **The machine of the closings of the removed crossings.** -/
def stubClosesP : Program I (Record × BVForm × List RItem) eI
    (prodBitEncoding recordData (prodBitEncoding bvformBits (listBitEncoding ritemBits))) :=
  let n : Program I ℕ eI NB := lengthProgram (exprsP r)
  let body : Program (ChainAt I) (List ENode) (prodBitEncoding (prodBitEncoding NB chainEntryBits) eI)
      (listBitEncoding enodeBits) :=
    closeNodesP (chainFormP chPosP (inProgram n) (inProgram f))
      (chainCloseAtP (inProgram Z) chPosP (inProgram (programP r)) (inProgram Is) chEntP)
      (chainNearP (inProgram Z) chPosP (inProgram (programP r)) chEntP)
  (recordP (graphP r) (vertexTreesP r) (stretchesP r) (facesP r) (chainProgP Z (lengthProgram Z) (programP r))
    (appP (exprsP r) (flatMapWithProgram (enumProgram Z) body)) (formsP r) (qP r)).fanout
    ((chainFormP (lengthProgram Z) n f).fanout (closeItemsP Z (lengthProgram Z) Is))

theorem stubClosesP_run (i : I) :
    (stubClosesP Z Is r f).run i = slStubCloses (Z.run i) (Is.run i) (r.run i, f.run i) := by
  rw [slStubCloses_eq]
  simp only [stubClosesP, Program.fanout_run, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run,
    facesP_run, chainProgP_run, lengthProgram_run, appP_run, exprsP_run, flatMapWithProgram_run, enumProgram_run, closeNodesP_run,
    chainFormP_run, chPosP_run, inProgram_run, chainCloseAtP_run, chEntP_run, chainNearP_run, programP_run, formsP_run, qProgram_run,
    closeItemsP_run]
  rw [List.flatMap_def, mapIdx_eq_map_enum (l := Z.run i) (f := fun j z => closeNodes
    (chainForm (r.run i).exprs.length (f.run i) j) (closeAt (r.run i).program (Is.run i) (Z.run i) j z)
    (chainNear (r.run i).program (Z.run i) j z))]

variable (C : Program I (List (ℕ × ℕ × ℕ × Bool)) eI (listBitEncoding (prodBitEncoding NB chainEntryBits)))

/-- **The machine of the cups of the removed crossings.** -/
def cupChainP : Program I (Record × BVForm) eI (prodBitEncoding recordData bvformBits) :=
  let Z : Program I (List (ℕ × ℕ × Bool)) eI chainBits := mapWithProgram C ((projectSecond NB _).comp (entProgram _))
  let n : Program I ℕ eI NB := lengthProgram (exprsP r)
  let body : Program (ChainAt I) (List ENode) (prodBitEncoding (prodBitEncoding NB chainEntryBits) eI)
      (listBitEncoding enodeBits) :=
    cupNodesP (chainFormP chPosP (inProgram n) (inProgram f)) (chFstP chEntP)
      (chainNearP (inProgram Z) chPosP (inProgram (programP r)) chEntP)
  (recordP (graphP r) (vertexTreesP r) (stretchesP r) (facesP r) (chainProgP Z (lengthProgram C) (programP r))
    (appP (exprsP r) (flatMapWithProgram (enumProgram Z) body)) (formsP r) (qP r)).fanout (chainFormP (lengthProgram C) n f)

theorem cupChainP_run (ws : WordProgram) (i : I) :
    (cupChainP r f C).run i = slCupChain ws (C.run i) (r.run i, f.run i) := by
  rw [slCupChain_eq]
  simp only [cupChainP, Program.fanout_run, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run,
    facesP_run, chainProgP_run, lengthProgram_run, appP_run, exprsP_run, flatMapWithProgram_run, enumProgram_run, cupNodesP_run,
    chainFormP_run, chPosP_run, inProgram_run, chFstP_run, chEntP_run, chainNearP_run, programP_run, formsP_run, qProgram_run,
    mapWithProgram_run, Program.comp_run, entProgram_run]
  have hm : (C.run i).map (fun a => (projectSecond NB chainEntryBits).run a) = (C.run i).map Prod.snd := rfl
  rw [hm, List.flatMap_def, mapIdx_eq_map_enum (l := (C.run i).map Prod.snd) (f := fun j z => cupNodes
    (chainForm (r.run i).exprs.length (f.run i) j) z.1 (chainNear (r.run i).program ((C.run i).map Prod.snd) j z))]

end Chains

end SymPlGH.Paper.Section14Record
