module

public import SymPlGH.Paper.Section14RecordShadedStrings
public import SymPlGH.Paper.Section14RecordProgramLeafChains

/-!
# The machines of the strings written by the shaded bigon (proof of Lemma 14.23)

The string of a list of items written at a length (`strRes`) is a map over the reversed items, each reading the first
items before it (`strResP_run`); the strings of the trees of the left side are a map over these trees
(`leftNodesP_run`). Both machines compute the operations on every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run takeP takeP_run mapWithProgram mapWithProgram_run entProgram
  entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run enumProgram enumProgram_run revProgram revProgram_run flattenProgram flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run)

/-- The encoding of an item with its passage. -/
abbrev strItemBits : BitEncoding (ℕ × Bool) := prodBitEncoding NB BB

/-- The encoding of a list of items with their passages. -/
abbrev itemsBits : BitEncoding (List (ℕ × Bool)) := listBitEncoding strItemBits

section Parts

variable {J : Type} {eJ : BitEncoding J}

/-- A concatenation node of the program. -/
def catNodeP (a b : Program J ℕ eJ NB) : Program J (WordNode ℕ ℕ) eJ wordNodeBits :=
  castP wordNodeBits ((natProgram 3).fanout (a.fanout b)) (fun j => .cat (a.run j) (b.run j)) fun _ => rfl

@[simp] theorem catNodeP_run (a b : Program J ℕ eJ NB) (j : J) : (catNodeP a b).run j = .cat (a.run j) (b.run j) :=
  rfl

/-- The node of an item. -/
def itFstP (x : Program J (ℕ × Bool) eJ strItemBits) : Program J ℕ eJ NB := (projectFirst NB BB).comp x
/-- The passage of an item. -/
def itSndP (x : Program J (ℕ × Bool) eJ strItemBits) : Program J Bool eJ BB := (projectSecond NB BB).comp x

@[simp] theorem itFstP_run (x : Program J (ℕ × Bool) eJ strItemBits) (j : J) : (itFstP x).run j = (x.run j).1 := rfl
@[simp] theorem itSndP_run (x : Program J (ℕ × Bool) eJ strItemBits) (j : J) : (itSndP x).run j = (x.run j).2 := rfl

/-- The number of nodes written by the item `k`. -/
def strCntP (k : Program J ℕ eJ NB) (y : Program J (ℕ × Bool) eJ strItemBits) : Program J ℕ eJ NB :=
  addP (ifProgram (itSndP y) (natProgram 1) (natProgram 0)) (ifProgram (eqP k (natProgram 0)) (natProgram 0) (natProgram 1))

@[simp] theorem strCntP_run (k : Program J ℕ eJ NB) (y : Program J (ℕ × Bool) eJ strItemBits) (j : J) :
    (strCntP k y).run j = strCnt (k.run j) (y.run j) := by
  simp only [strCntP, addP_run, ifProgram_run, itSndP_run, natProgram_run, eqP_run, strCnt]
  by_cases h : k.run j = 0 <;> simp [h]

theorem mapIdx_eq_map_enum' {α β : Type} (f : ℕ → α → β) (l : List α) :
    l.mapIdx f = (l.mapIdx fun k a => (k, a)).map fun x => f x.1 x.2 := by
  apply List.ext_getElem <;> simp

variable (L : Program J ℕ eJ NB) (ys : Program J (List (ℕ × Bool)) eJ itemsBits)

/-- The length before the item `k`. -/
def strLenP (k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  addP L (sumP (mapWithProgram (enumProgram (takeP k ys)) (strCntP ((projectFirst NB strItemBits).comp (entProgram _))
    ((projectSecond NB strItemBits).comp (entProgram _)))))

@[simp] theorem strLenP_run (k : Program J ℕ eJ NB) (j : J) :
    (strLenP L ys k).run j = strLen (L.run j) (ys.run j) (k.run j) := by
  simp only [strLenP, addP_run, sumP_run, mapWithProgram_run, enumProgram_run, takeP_run, strCntP_run, Program.comp_run,
    entProgram_run, strLen]
  rw [mapIdx_eq_map_enum' strCnt]
  rfl

/-- The node of the string of the items up to `k`. -/
def strOutP (k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  let h : Program J (ℕ × Bool) eJ strItemBits := getDP (natProgram 0) ys (0, false)
  ifProgram (eqP k (natProgram 0)) (ifProgram (itSndP h) (subP (strLenP L ys (addP k (natProgram 1))) (natProgram 1)) (itFstP h))
    (subP (strLenP L ys (addP k (natProgram 1))) (natProgram 1))

theorem strHeadD_eq_getD {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

@[simp] theorem strOutP_run (k : Program J ℕ eJ NB) (j : J) :
    (strOutP L ys k).run j = strOut (L.run j) (ys.run j) (k.run j) := by
  simp only [strOutP, ifProgram_run, eqP_run, natProgram_run, itSndP_run, getDP_run, subP_run, strLenP_run, addP_run,
    itFstP_run, strOut, strHeadD_eq_getD]
  by_cases h : k.run j = 0
  · cases hb : ((ys.run j).getD 0 (0, false)).2 <;> simp [h, hb]
  · simp [h]

/-- The nodes written by the item `k`. -/
def strNodesP (k : Program J ℕ eJ NB) (y : Program J (ℕ × Bool) eJ strItemBits) :
    Program J WordProgram eJ programBits :=
  ifProgram (eqP k (natProgram 0)) (ifProgram (itSndP y) (singleProgram (dualNodeP (itFstP y))) (constant _ programBits []))
    (ifProgram (itSndP y) (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (dualNodeP (itFstP y))
        (singleProgram (catNodeP (strLenP L ys k) (strOutP L ys (subP k (natProgram 1))))))
      (singleProgram (catNodeP (itFstP y) (strOutP L ys (subP k (natProgram 1))))))

@[simp] theorem strNodesP_run (k : Program J ℕ eJ NB) (y : Program J (ℕ × Bool) eJ strItemBits) (j : J) :
    (strNodesP L ys k y).run j = strNodes (L.run j) (ys.run j) (k.run j) (y.run j) := by
  simp only [strNodesP, ifProgram_run, eqP_run, natProgram_run, itSndP_run, singleProgram_run, dualNodeP_run, itFstP_run,
    constant_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, catNodeP_run, strLenP_run, strOutP_run,
    subP_run, strNodes]
  by_cases h : k.run j = 0 <;> cases (y.run j).2 <;> simp [h]

variable (l : Program J (List (ℕ × Bool)) eJ itemsBits)

/-- **The nodes of the string of a list of items written at the length `L`.** -/
def strNodesAllP : Program J WordProgram eJ programBits :=
  flatMapWithProgram (enumProgram (revProgram l)) (strNodesP (inProgram L) (inProgram (revProgram l)) ((projectFirst NB strItemBits).comp (entProgram _))
    ((projectSecond NB strItemBits).comp (entProgram _)))

/-- **The node of the string of a list of items written at the length `L`.** -/
def strNodeP : Program J (Option ℕ) eJ (optionBitEncoding NB) :=
  ifProgram (eqP (lengthProgram l) (natProgram 0)) (constant _ _ none)
    ((optionSome NB).comp (strOutP L (revProgram l) (subP (lengthProgram l) (natProgram 1))))

theorem strNodesAllP_run (j : J) : (strNodesAllP L l).run j = (strRes (L.run j) (l.run j)).2 := by
  simp only [strNodesAllP, flatMapWithProgram_run, enumProgram_run, revProgram_run, strNodesP_run, inProgram_run, Program.comp_run,
    entProgram_run, strRes]
  rw [mapIdx_eq_map_enum' (strNodes (L.run j) (l.run j).reverse), List.flatMap_def]
  rfl

theorem strNodeP_run (j : J) : (strNodeP L l).run j = (strRes (L.run j) (l.run j)).1 := by
  simp only [strNodeP, ifProgram_run, eqP_run, lengthProgram_run, natProgram_run, constant_run, Program.comp_run, optionSome_run,
    strOutP_run, revProgram_run, subP_run, strRes, List.length_eq_zero_iff, decide_eq_true_eq]

/-! ## The trees of the left side -/

/-- The number of nodes written for a list of items. -/
def strTotalP : Program J ℕ eJ NB :=
  sumP (mapWithProgram (enumProgram (revProgram l)) (strCntP ((projectFirst NB strItemBits).comp (entProgram _))
    ((projectSecond NB strItemBits).comp (entProgram _))))

@[simp] theorem strTotalP_run (j : J) : (strTotalP l).run j = strTotal (l.run j) := by
  simp only [strTotalP, sumP_run, mapWithProgram_run, enumProgram_run, revProgram_run, strCntP_run, Program.comp_run, entProgram_run,
    strTotal]
  rw [mapIdx_eq_map_enum' strCnt]
  rfl

variable (cs : Program J (List (List (ℕ × Bool))) eJ (listBitEncoding itemsBits))

/-- The length before the string of the list `k`. -/
def leftLenP (k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  addP L (sumP (mapWithProgram (takeP k cs) (strTotalP (entProgram itemsBits))))

@[simp] theorem leftLenP_run (k : Program J ℕ eJ NB) (j : J) :
    (leftLenP L cs k).run j = leftLen (L.run j) (cs.run j) (k.run j) := by
  simp only [leftLenP, addP_run, sumP_run, mapWithProgram_run, takeP_run, strTotalP_run, entProgram_run, leftLen]

/-- The input of the body over the lists: the position and the list, with the input. -/
abbrev LeftAt (J : Type) := (ℕ × List (ℕ × Bool)) × J

/-- The position of a list. -/
def lfPosP : Program (LeftAt J) ℕ (prodBitEncoding (prodBitEncoding NB itemsBits) eJ) NB :=
  (projectFirst NB itemsBits).comp (entProgram _)
/-- The list. -/
def lfListP : Program (LeftAt J) (List (ℕ × Bool)) (prodBitEncoding (prodBitEncoding NB itemsBits) eJ) itemsBits :=
  (projectSecond NB itemsBits).comp (entProgram _)

/-- **The nodes of the strings of the lists, one after the other.** -/
def leftOutP : Program J (List (Option ℕ)) eJ (listBitEncoding (optionBitEncoding NB)) :=
  mapWithProgram (enumProgram cs) (strNodeP (leftLenP (inProgram L) (inProgram cs) lfPosP) lfListP)

/-- **The program after the strings of the lists.** -/
def leftProgP (w : Program J WordProgram eJ programBits) : Program J WordProgram eJ programBits :=
  appP w (flatMapWithProgram (enumProgram cs) (strNodesAllP (leftLenP (inProgram L) (inProgram cs) lfPosP) lfListP))

theorem leftOutP_run (j : J) :
    (leftOutP L cs).run j = (cs.run j).mapIdx fun k l => (strRes (leftLen (L.run j) (cs.run j) k) l).1 := by
  simp only [leftOutP, mapWithProgram_run, enumProgram_run, strNodeP_run, leftLenP_run, inProgram_run]
  rw [mapIdx_eq_map_enum' (fun k l => (strRes (leftLen (L.run j) (cs.run j) k) l).1)]
  rfl

theorem leftProgP_run (w : Program J WordProgram eJ programBits) (j : J) :
    (leftProgP L cs w).run j =
      w.run j ++ ((cs.run j).mapIdx fun k l => (strRes (leftLen (L.run j) (cs.run j) k) l).2).flatten := by
  simp only [leftProgP, appP_run, flatMapWithProgram_run, enumProgram_run, strNodesAllP_run, leftLenP_run, inProgram_run]
  rw [mapIdx_eq_map_enum' (fun k l => (strRes (leftLen (L.run j) (cs.run j) k) l).2), List.flatMap_def]
  rfl

end Parts

end SymPlGH.Paper.Section14Record
