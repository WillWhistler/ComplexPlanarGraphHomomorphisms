module

public import SymPlGH.Paper.Section14RecordProgramLeafOpParts
public import SymPlGH.Paper.Section14RecordShadedCloses
public import SymPlGH.Paper.Section14RecordMoveShadedCounts

/-!
# The record after the shaded bigon by a machine (Lemma 14.9(a), proof of Lemma 14.23)

The record after the shaded bigon (`Record.shadedBigon`, `Record.sb`) is computed by a machine (`sbRecordP`) on every
record of the shape of the run (`sbRecordP_run`): the two faces across the bigon listed to end at their corners, the
merged face with its entries after the re-rooting and the steps, the nodes of its content (`mergedNodes`), the
closings of the removed crossings (`stubCloses_eq`), the other faces renumbered, and the vertex trees, stretches and
program after the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run takeP takeP_run dropP dropP_run enumProgram enumProgram_run
  revProgram revProgram_run flattenProgram flattenProgram_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run)

section Lists

variable {J : Type} {eJ : BitEncoding J}

/-- The first entry of a list of lists. -/
def headLP {A : Type} {eA : BitEncoding A} (l : Program J (List (List A)) eJ (listBitEncoding (listBitEncoding eA))) :
    Program J (List A) eJ (listBitEncoding eA) := getDP (natProgram 0) l []
/-- The last entry of a list of lists. -/
def lastLP {A : Type} {eA : BitEncoding A} (l : Program J (List (List A)) eJ (listBitEncoding (listBitEncoding eA))) :
    Program J (List A) eJ (listBitEncoding eA) := getDP (subP (lengthProgram l) (natProgram 1)) l []
/-- A list without its last entry. -/
def dropLastProgram {A : Type} {eA : BitEncoding A} (l : Program J (List A) eJ (listBitEncoding eA)) :
    Program J (List A) eJ (listBitEncoding eA) := takeP (subP (lengthProgram l) (natProgram 1)) l

@[simp] theorem headLP_run {A : Type} {eA : BitEncoding A}
    (l : Program J (List (List A)) eJ (listBitEncoding (listBitEncoding eA))) (j : J) :
    (headLP l).run j = (l.run j).headD [] := by
  simp only [headLP, getDP_run, natProgram_run]; cases l.run j <;> rfl
@[simp] theorem lastLP_run {A : Type} {eA : BitEncoding A}
    (l : Program J (List (List A)) eJ (listBitEncoding (listBitEncoding eA))) (j : J) :
    (lastLP l).run j = (l.run j).getLastD [] := by
  simp only [lastLP, getDP_run, subP_run, lengthProgram_run, natProgram_run]
  rcases (l.run j).eq_nil_or_concat with h | ⟨l', x, h⟩ <;> rw [h]
  · rfl
  · simp
@[simp] theorem dropLastProgram_run {A : Type} {eA : BitEncoding A} (l : Program J (List A) eJ (listBitEncoding eA)) (j : J) :
    (dropLastProgram l).run j = (l.run j).dropLast := by simp [dropLastProgram, List.dropLast_eq_take]

/-- **The items of the stretch of a list of hanging trees** (`stretchItemsOf`). -/
def stretchItemsOfP (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) :
    Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  flatMapWithProgram fs (ritemsP.comp (hgTreeP (entProgram hangBits)))

@[simp] theorem stretchItemsOfP_run (fs : Program J (List (Bool × RTree)) eJ (listBitEncoding hangBits)) (j : J) :
    (stretchItemsOfP fs).run j = stretchItemsOf (fs.run j) := by
  simp [stretchItemsOfP, stretchItemsOf, ritemsP_run]

/-- **The nodes of the content of the merged face** (`mergedNodes`). -/
def mergedNodesP (n c₁ k₁ c₂ k₂ : Program J ℕ eJ NB) (pL pI : Program J (Option ℕ) eJ optNB)
    (lL lI m : Program J ℕ eJ NB) : Program J (List ENode) eJ (listBitEncoding enodeBits) :=
  let cons := SymPlGH.Evaluation.Odd.Record.EvenProg.consP (I := J) (eI := eJ) (eA := enodeBits)
  let wrap (p : Program J (Option ℕ) eJ optNB) (a : Program J ℕ eJ NB) (l : Program J ℕ eJ NB) :=
    ifProgram ((optionIsSome NB).comp p)
      (cons (cupNodeP ((optionGetD NB 0).comp p) a (natProgram 0)) (singleProgram (rotateP (addP a (natProgram 1)) l)))
      (cons (rotateP a (natProgram 0)) (singleProgram (rotateP (addP a (natProgram 1)) (natProgram 0))))
  appP (singleProgram (rotateP c₁ k₁)) (appP (wrap pL n lL) (appP (singleProgram (rotateP c₂ k₂))
    (appP (wrap pI (addP n (natProgram 3)) lI)
      (cons (juxtP (addP n (natProgram 5)) (addP n (natProgram 2))) (singleProgram (rotateP (addP n (natProgram 6)) m))))))

@[simp] theorem mergedNodesP_run (n c₁ k₁ c₂ k₂ : Program J ℕ eJ NB) (pL pI : Program J (Option ℕ) eJ optNB)
    (lL lI m : Program J ℕ eJ NB) (j : J) :
    (mergedNodesP n c₁ k₁ c₂ k₂ pL pI lL lI m).run j = mergedNodes (n.run j) (c₁.run j) (k₁.run j) (c₂.run j)
      (k₂.run j) (pL.run j) (pI.run j) (lL.run j) (lI.run j) (m.run j) := by
  simp only [mergedNodesP, appP_run, singleProgram_run, rotateP_run, ifProgram_run, Program.comp_run, Function.comp_apply,
    optionIsSome_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, cupNodeP_run, optionGetD_run, natProgram_run,
    addP_run, juxtP_run, mergedNodes]
  rcases pL.run j with _ | p <;> rcases pI.run j with _ | q <;> rfl

/-- **The closings of the removed crossings of the shaded bigon** (`stubCloses`), entry by entry. -/
def sbStubClosesP (ws : Program J WordProgram eJ programBits) (Z : Program J (List (ℕ × ℕ × Bool)) eJ chainBits)
    (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) (a n : Program J ℕ eJ NB) :
    Program J (List ENode) eJ (listBitEncoding enodeBits) :=
  let jProgram : Program (ChainAt J) ℕ (prodBitEncoding (prodBitEncoding NB chainEntryBits) eJ) NB := chPosP
  let node : Program (ChainAt J) ℕ _ NB := ifProgram (eqP jProgram (natProgram 0)) (inProgram a) (subP (addP (inProgram n) jProgram) (natProgram 1))
  let ci := closeItemsP (inProgram Z) jProgram (inProgram its)
  let tw := takeP (idxOfProgram (chFstP chEntP) (mapWithProgram ci (itKeyP (entProgram ritemBits)))) ci
  mapWithProgram (enumProgram Z) (closeNodeP node (itemsLenP (inProgram ws) tw) (chNodeP chEntP))

theorem sbStubClosesP_run (ws : Program J WordProgram eJ programBits) (Z : Program J (List (ℕ × ℕ × Bool)) eJ chainBits)
    (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) (a n : Program J ℕ eJ NB) (j : J) :
    (sbStubClosesP ws Z its a n).run j = (stubCloses (ws.run j) (Z.run j) (its.run j) (a.run j) (n.run j)).1 := by
  rw [stubCloses_eq, mapIdx_eq_map_enum']
  simp only [sbStubClosesP, mapWithProgram_run, enumProgram_run]
  apply List.map_congr_left
  rintro ⟨k, z⟩ _
  simp only [closeNodeP_run, ifProgram_run, eqP_run, chPosP_run, natProgram_run, inProgram_run, subP_run, addP_run, itemsLenP_run,
    takeP_run, idxOfProgram_run, chFstP_run, chEntP_run, mapWithProgram_run, closeItemsP_run, itKeyP_run, entProgram_run, chNodeP_run,
    sbCloseAt, sbCloseNode, takeWhile_key_ne, decide_eq_true_eq]

end Lists

end SymPlGH.Paper.Section14Record
