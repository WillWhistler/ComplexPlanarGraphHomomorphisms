module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramFold
public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# The items of the nodes of the expressions, as a program (Section 14.10)

The items of the source and the target of the nodes of a record (`legsFrom`) are written one node after the other.
The cut of a list of items after `n` letters is read off the partial sums of the lengths of the items
(`splitItems_eq`), the lengths of the words of the program by one pass over it (`wordLens`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run wordLens word_length)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run takeP takeP_run dropP dropP_run lengthProgram lengthProgram_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run boundedFold
  boundedFold_run ltP ltP_run isNatProgram isNatProgram_run notP notP_run consP consP_run addP addP_run subP subP_run)

/-! ## The cut of a list of items -/

/-- The length of the word of an item, from the lengths of the words of the program. -/
def itemLen (lens : List ℕ) : Item → ℕ
  | .node i _ => lens.getD i 0
  | .wire _ => 1

theorem length_item_word (ws : WordProgram) (it : Item) : (it.word ws).length = itemLen (wordLens ws) it := by
  cases it with
  | node i b => cases b <;> simp [Item.word, itemLen, word_length, WordNode.dualWord]
  | wire a => rfl

/-- The partial sums of the lengths of a list of items. -/
def cutSums (lens : List ℕ) (l : List Item) : List ℕ :=
  (List.range (l.length + 1)).map fun k => ((l.take k).map (itemLen lens)).sum

/-- **The cut of a list of items after `n` letters** from the partial sums. -/
def splitItemsC (lens : List ℕ) (n : ℕ) (l : List Item) : Option (List Item × List Item) :=
  if (cutSums lens l).idxOf n < (cutSums lens l).length then
    some (l.take ((cutSums lens l).idxOf n), l.drop ((cutSums lens l).idxOf n))
  else none

theorem cutSums_cons (lens : List ℕ) (it : Item) (l : List Item) :
    cutSums lens (it :: l) = 0 :: (cutSums lens l).map (itemLen lens it + ·) := by
  unfold cutSums
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [Function.comp_def]

theorem length_cutSums (lens : List ℕ) (l : List Item) : (cutSums lens l).length = l.length + 1 := by
  simp [cutSums]

theorem idxOf_map_add (c : ℕ) : ∀ (l : List ℕ) (x : ℕ), (l.map (c + ·)).idxOf (c + x) = l.idxOf x
  | [], _ => rfl
  | y :: l, x => by
      rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_map_add c l x]
      simp

theorem idxOf_map_add_lt (c n : ℕ) (h : n < c) : ∀ l : List ℕ, (l.map (c + ·)).idxOf n = l.length
  | [] => rfl
  | y :: l => by
      rw [List.map_cons, List.idxOf_cons, idxOf_map_add_lt c n h l]
      have : (c + y == n) = false := by simp; omega
      simp [this]

/-- **The cut of a list of items is read off the partial sums of their lengths.** -/
theorem splitItems_eq (ws : WordProgram) : ∀ (n : ℕ) (l : List Item),
    splitItems ws n l = splitItemsC (wordLens ws) n l
  | n, [] => by
      by_cases hn : n = 0
      · subst hn; simp [splitItems, splitItemsC, cutSums]
      · simp [splitItems, splitItemsC, cutSums, hn]
  | n, it :: l => by
      rw [splitItems]
      unfold splitItemsC
      rw [cutSums_cons, List.idxOf_cons, List.length_cons, List.length_map]
      by_cases hn : n = 0
      · subst hn; simp
      · have h0 : (0 == n) = false := by simp; omega
        simp only [hn, ↓reduceIte, h0, Bool.false_eq_true, length_item_word]
        by_cases hle : itemLen (wordLens ws) it ≤ n
        · rw [if_pos hle]
          obtain ⟨m, rfl⟩ : ∃ m, n = itemLen (wordLens ws) it + m := ⟨n - itemLen (wordLens ws) it, by omega⟩
          rw [idxOf_map_add, splitItems_eq ws (itemLen (wordLens ws) it + m - itemLen (wordLens ws) it) l]
          simp only [Nat.add_sub_cancel_left]
          unfold splitItemsC
          by_cases hk : (cutSums (wordLens ws) l).idxOf m < (cutSums (wordLens ws) l).length
          · rw [if_pos hk, if_pos (by omega)]
            simp
          · rw [if_neg hk, if_neg (by omega)]
            rfl
        · rw [if_neg hle, idxOf_map_add_lt _ _ (by omega), if_neg (by omega)]

/-! ## Programs on items -/

/-- The fields of an item. -/
def Item.toFields : Item → Bool × ℕ × Bool
  | .node i b => (false, i, b)
  | .wire a => (true, a.1, a.2)

theorem Item.toFields_injective : Function.Injective Item.toFields := by
  rintro (⟨i, b⟩ | ⟨a, c⟩) (⟨i', b'⟩ | ⟨a', c'⟩) h <;> simp_all [Item.toFields]

/-- The encoding of the fields of an item. -/
abbrev itemFieldsBits : BitEncoding (Bool × ℕ × Bool) := prodBitEncoding BB (prodBitEncoding NB BB)

/-- **An item**: its fields. -/
def itemBits : BitEncoding Item := injBits itemFieldsBits Item.toFields Item.toFields_injective

/-- Lists of items. -/
abbrev ItemsB : BitEncoding (List Item) := listBitEncoding itemBits

/-- The items of a source and a target. -/
abbrev LegsB : BitEncoding (List Item × List Item) := prodBitEncoding ItemsB ItemsB

/-- Optional items of a source and a target. -/
abbrev OLegsB : BitEncoding (Option (List Item × List Item)) := optionBitEncoding LegsB

/-- A cut of a list of items. -/
abbrev OCutB : BitEncoding (Option (List Item × List Item)) := optionBitEncoding LegsB

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- **A bind of an optional value** computed from the input. -/
def obindProgram {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B} (o : Program I (Option A) eI (optionBitEncoding eA))
    (d : A) (s : Program (A × I) (Option B) (prodBitEncoding eA eI) (optionBitEncoding eB)) :
    Program I (Option B) eI (optionBitEncoding eB) :=
  optCase o d s (constant eI _ none)

@[simp] theorem obindProgram_run {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B}
    (o : Program I (Option A) eI (optionBitEncoding eA)) (d : A)
    (s : Program (A × I) (Option B) (prodBitEncoding eA eI) (optionBitEncoding eB)) (i : I) :
    (obindProgram o d s).run i = (o.run i).bind fun a => s.run (a, i) := by
  unfold obindProgram
  rw [optCase_run]
  cases o.run i <;> simp [constant_run]

/-- The fields of an item read from a program of the item. -/
def itemFieldsP (it : Program I Item eI itemBits) : Program I (Bool × ℕ × Bool) eI itemFieldsBits :=
  (injOutP itemFieldsBits Item.toFields Item.toFields_injective).comp it

@[simp] theorem itemFieldsP_run (it : Program I Item eI itemBits) (i : I) :
    (itemFieldsP it).run i = (it.run i).toFields := rfl

/-- **The length of the word of an item.** -/
def itemLenP (lens : Program I (List ℕ) eI LNB) : Program (Item × I) ℕ (prodBitEncoding itemBits eI) NB :=
  ifProgram ((projectFirst BB _).comp (itemFieldsP (entProgram itemBits)))
    (natProgram 1) (getDP ((projectFirst NB BB).comp ((projectSecond BB _).comp (itemFieldsP (entProgram itemBits)))) (inProgram lens) 0)

@[simp] theorem itemLenP_run (lens : Program I (List ℕ) eI LNB) (it : Item) (i : I) :
    (itemLenP lens).run (it, i) = itemLen (lens.run i) it := by
  cases it <;> simp [itemLenP, ifProgram_run, getDP_run, Item.toFields, itemLen, natProgram_run]

/-- **The partial sums of the lengths of a list of items.** -/
def cutSumsP (lens : Program I (List ℕ) eI LNB) (l : Program I (List Item) eI ItemsB) : Program I (List ℕ) eI LNB :=
  mapWithProgram ((framedRangeSucc itemBits).comp l)
    (naturalListSum.comp (mapWithProgram (takeP (entProgram NB) (inProgram l)) (itemLenP (inProgram lens))))

@[simp] theorem cutSumsP_run (lens : Program I (List ℕ) eI LNB) (l : Program I (List Item) eI ItemsB) (i : I) :
    (cutSumsP lens l).run i = cutSums (lens.run i) (l.run i) := by
  simp [cutSumsP, cutSums, Function.comp_def]

/-- **The cut of a list of items after `n` letters.** -/
def splitP (lens : Program I (List ℕ) eI LNB) (n : Program I ℕ eI NB) (l : Program I (List Item) eI ItemsB) :
    Program I (Option (List Item × List Item)) eI OCutB :=
  ifProgram (ltP (idxOfProgram n (cutSumsP lens l)) (lengthProgram (cutSumsP lens l)))
    ((optionSome LegsB).comp ((takeP (idxOfProgram n (cutSumsP lens l)) l).fanout (dropP (idxOfProgram n (cutSumsP lens l)) l)))
    (constant eI OCutB none)

@[simp] theorem splitP_run (lens : Program I (List ℕ) eI LNB) (n : Program I ℕ eI NB)
    (l : Program I (List Item) eI ItemsB) (i : I) :
    (splitP lens n l).run i = splitItemsC (lens.run i) (n.run i) (l.run i) := by
  unfold splitP splitItemsC
  rw [ifProgram_run]
  simp only [ltP_run, idxOfProgram_run, cutSumsP_run, lengthProgram_run, decide_eq_true_eq]
  split_ifs <;> simp [constant_run]

end Generic

/-! ## The items of one node -/

/-- **The items of one node from those of the earlier nodes**, the nodes that read no earlier node by their items
`loc`; the cuts by the partial sums of the lengths `lens`. -/
def legsDyn (lens : List ℕ) (acc : List (Option (List Item × List Item))) (e : ENode)
    (loc : Option (List Item × List Item)) : Option (List Item × List Item) :=
  match e with
  | .juxt a b => (acc.getD a none).bind fun x => (acc.getD b none).map fun y => (x.1 ++ y.1, x.2 ++ y.2)
  | .mtensor a b => (acc.getD a none).bind fun x => (acc.getD b none).map fun y => (x.1 ++ y.1, x.2 ++ y.2)
  | .placeCup p a i => (acc.getD a none).bind fun x =>
      (splitItemsC lens i x.2).map fun c => (x.1, c.1 ++ [Item.node p false, Item.node p true] ++ c.2)
  | .rotate a k => (acc.getD a none).bind fun x => (splitItemsC lens k x.2).map fun c => (x.1, c.2 ++ c.1)
  | .close a i p => (acc.getD a none).bind fun x => (splitItemsC lens i x.2).bind fun c =>
      (splitItemsC lens (2 * lens.getD p 0) c.2).map fun d => (x.1, c.1 ++ d.2)
  | .apply m a => (acc.getD a none).bind fun x => (acc.getD m none).map fun y => (x.1, y.2)
  | .scalar _ a => acc.getD a none
  | .mcomp a b => (acc.getD a none).bind fun x => (acc.getD b none).map fun y => (x.1, y.2)
  | .bend a k => (acc.getD a none).bind fun x => (splitItemsC lens k x.1).map fun c => (c.2, dualItems c.1 ++ x.2)
  | .rotMap tR tL j k => (acc.getD tR none).bind fun xR => (acc.getD tL none).bind fun xL =>
      (acc.getD j none).bind fun xJ =>
        (splitItemsC lens k xJ.2).bind fun cJ =>
          (splitItemsC lens ((xR.1.map (itemLen lens)).sum - k) xR.1).bind fun cR =>
            (splitItemsC lens ((xL.1.map (itemLen lens)).sum - k) xL.1).bind fun cL =>
              (splitItemsC lens k xL.2).bind fun _ => (splitItemsC lens k xR.2).map fun _ => (cR.1 ++ cL.1, cJ.2 ++ cJ.1)
  | _ => loc

/-- The length of the word of a list of items. -/
theorem itemsWord_length (ws : WordProgram) (l : List Item) :
    (itemsWord ws l).length = (l.map (itemLen (wordLens ws))).sum := by
  induction l with
  | nil => rfl
  | cons it l ih => simp [itemsWord, List.flatMap_cons, length_item_word] at ih ⊢

/-- **Where a node has its items, the items read without the tests of the composites are the same.** -/
theorem legsDyn_of_some (K : RecordKit) (ws : WordProgram) (acc : List (Option (List Item × List Item))) (e : ENode)
    {v : List Item × List Item} (h : e.legs K ws (fun j => acc.getD j none) = some v) :
    legsDyn (wordLens ws) acc e (e.legs K ws fun _ => none) = some v := by
  cases e
  case rotMap tR tL j k =>
    simp only [ENode.legs, legsDyn, splitItems_eq, itemsWord_length] at h ⊢
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨xR, h1, xL, h2, xJ, h3, cJ, h4, cR, h5, cL, h6, cLt, h7, cRt, h7', h8⟩ := h
    split_ifs at h8
    exact ⟨xR, h1, xL, h2, xJ, h3, cJ, h4, cR, h5, cL, h6, cLt, h7, cRt, h7', Option.some.inj h8⟩
  case rotate a k =>
    simp only [ENode.legs, legsDyn, splitItems_eq] at h ⊢
    cases hx : acc.getD a none with
    | none => simp [List.getD_eq_getElem?_getD] at hx; simp [hx] at h
    | some x =>
        simp only [hx, Option.bind_some] at h ⊢
        split_ifs at h
        exact h
  all_goals simp_all [legsDyn, ENode.legs, splitItems_eq, word_length]
  all_goals
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨x, hx, h⟩ := h
    refine ⟨x, hx, ?_⟩
    first
    | (split at h
       · exact Option.map_eq_some_iff.mp h
       · simp at h)
    | (obtain ⟨y, hy, h⟩ := h
       refine ⟨y, hy, ?_⟩
       first
       | (split_ifs at h with hc; exact Option.some.inj h)
       | (obtain ⟨z, hz, h⟩ := h
          split_ifs at h with hc
          exact ⟨z, hz, Option.some.inj h⟩))

/-! ## The program of the items of one node -/

/-- The items of the nodes so far. -/
abbrev LAccB : BitEncoding (List (Option (List Item × List Item))) := listBitEncoding OLegsB

/-- The dual of an item, on its fields. -/
def itemDualP : Program Item Item itemBits itemBits :=
  castP itemBits
    ((projectFirst BB _).comp (itemFieldsP (Program.identity itemBits)) |>.fanout
      (((projectFirst NB BB).comp ((projectSecond BB _).comp (itemFieldsP (Program.identity itemBits)))).fanout
        (notP ((projectSecond NB BB).comp ((projectSecond BB _).comp (itemFieldsP (Program.identity itemBits)))))))
    Item.dual (fun it => by cases it <;> rfl)

@[simp] theorem itemDualP_run (it : Item) : itemDualP.run it = it.dual := rfl

section Node

variable {I : Type} {eI : BitEncoding I} (lens : Program I (List ℕ) eI LNB)
  (acc : Program I (List (Option (List Item × List Item))) eI LAccB) (e : Program I ENode eI enodeBits)
  (loc : Program I (Option (List Item × List Item)) eI OLegsB)

/-- The number `k` of the fields of the node. -/
def numP (k : ℕ) : Program I ℕ eI NB :=
  getDP (natProgram k) ((projectFirst LNB _).comp ((projectSecond NB _).comp (enodeFieldsP e))) 0

@[simp] theorem numP_run (k : ℕ) (i : I) : (numP e k).run i = ((e.run i).fields.2.1).getD k 0 := by
  simp [numP, natProgram_run]

/-- The items of the node named by the number `k` of the fields. -/
def envLP (k : ℕ) : Program I (Option (List Item × List Item)) eI OLegsB := getDP (numP e k) acc none

@[simp] theorem envLP_run (k : ℕ) (i : I) :
    (envLP acc e k).run i = (acc.run i).getD (((e.run i).fields.2.1).getD k 0) none := by
  simp [envLP]

variable {X : Type} {eX : BitEncoding X}

/-- The pair of two lists of items. -/
def legsPairP (a b : Program X (List Item) eX ItemsB) : Program X (Option (List Item × List Item)) eX OLegsB :=
  (optionSome LegsB).comp (a.fanout b)

@[simp] theorem legsPairP_run (a b : Program X (List Item) eX ItemsB) (x : X) :
    (legsPairP a b).run x = some (a.run x, b.run x) := by
  simp [legsPairP]

/-- The source and the target of an entry. -/
abbrev srcE : Program ((List Item × List Item) × X) (List Item) (prodBitEncoding LegsB eX) ItemsB :=
  (projectFirst ItemsB ItemsB).comp (entProgram LegsB)

abbrev tgtE : Program ((List Item × List Item) × X) (List Item) (prodBitEncoding LegsB eX) ItemsB :=
  (projectSecond ItemsB ItemsB).comp (entProgram LegsB)

/-- Juxtapositions: the sources and the targets of the two nodes side by side. -/
def juxtLP : Program I (Option (List Item × List Item)) eI OLegsB :=
  obindProgram (envLP acc e 0) ([], []) (obindProgram (inProgram (envLP acc e 1)) ([], [])
    (legsPairP (appP (inProgram srcE) srcE) (appP (inProgram tgtE) tgtE)))

/-- Applications and compositions: the source of the first, the target of the second. -/
def compLP (f s : ℕ) : Program I (Option (List Item × List Item)) eI OLegsB :=
  obindProgram (envLP acc e f) ([], []) (obindProgram (inProgram (envLP acc e s)) ([], []) (legsPairP (inProgram srcE) tgtE))

/-- The item of a node of the program, read forwards or as its dual. -/
def nodeItemP (p : Program X ℕ eX NB) (b : Bool) : Program X Item eX itemBits :=
  castP itemBits ((constant eX BB false).fanout (p.fanout (constant eX BB b))) (fun x => Item.node (p.run x) b)
    (fun _ => rfl)

@[simp] theorem nodeItemP_run (p : Program X ℕ eX NB) (b : Bool) (x : X) :
    (nodeItemP p b).run x = Item.node (p.run x) b := rfl

/-- The placing of a cup. -/
def placeLP : Program I (Option (List Item × List Item)) eI OLegsB :=
  obindProgram (envLP acc e 1) ([], [])
    (obindProgram (splitP (inProgram lens) (inProgram (numP e 2)) tgtE) ([], [])
      (legsPairP (inProgram srcE) (appP (appP srcE (consP (nodeItemP (inProgram (inProgram (numP e 0))) false)
        (singleProgram (nodeItemP (inProgram (inProgram (numP e 0))) true)))) tgtE)))

/-- A rotation. -/
def rotateLP : Program I (Option (List Item × List Item)) eI OLegsB :=
  obindProgram (envLP acc e 0) ([], [])
    (obindProgram (splitP (inProgram lens) (inProgram (numP e 1)) tgtE) ([], []) (legsPairP (inProgram srcE) (appP tgtE srcE)))

/-- A closing. -/
def closeLP : Program I (Option (List Item × List Item)) eI OLegsB :=
  obindProgram (envLP acc e 0) ([], [])
    (obindProgram (splitP (inProgram lens) (inProgram (numP e 1)) tgtE) ([], [])
      (obindProgram (splitP (inProgram (inProgram lens))
          (inProgram (inProgram (addP (getDP (numP e 2) lens 0) (getDP (numP e 2) lens 0)))) tgtE) ([], [])
        (legsPairP (inProgram (inProgram srcE)) (appP (inProgram srcE) tgtE))))

/-- A bending. -/
def bendLP : Program I (Option (List Item × List Item)) eI OLegsB :=
  obindProgram (envLP acc e 0) ([], [])
    (obindProgram (splitP (inProgram lens) (inProgram (numP e 1)) srcE) ([], [])
      (legsPairP tgtE (appP ((mapFramedList itemDualP).comp ((reverseFramedList itemBits).comp srcE)) (inProgram tgtE))))

/-- The sum of the lengths of a list of items. -/
def sumLenP {W : Type} {eW : BitEncoding W} (lensW : Program W (List ℕ) eW LNB) (l : Program W (List Item) eW ItemsB) :
    Program W ℕ eW NB :=
  naturalListSum.comp (mapWithProgram l (itemLenP lensW))

@[simp] theorem sumLenP_run {W : Type} {eW : BitEncoding W} (lensW : Program W (List ℕ) eW LNB)
    (l : Program W (List Item) eW ItemsB) (w : W) :
    (sumLenP lensW l).run w = ((l.run w).map (itemLen (lensW.run w))).sum := by
  simp [sumLenP]

/-- A rotation of a map. -/
def rotMapLP : Program I (Option (List Item × List Item)) eI OLegsB :=
  obindProgram (envLP acc e 0) ([], []) <|
  obindProgram (inProgram (envLP acc e 1)) ([], []) <|
  obindProgram (inProgram (inProgram (envLP acc e 2))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram lens))) (inProgram (inProgram (inProgram (numP e 3)))) tgtE) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram lens))))
    (subP (sumLenP (inProgram (inProgram (inProgram (inProgram lens)))) (inProgram (inProgram (inProgram srcE)))) (inProgram (inProgram (inProgram (inProgram (numP e 3))))))
    (inProgram (inProgram (inProgram srcE)))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram (inProgram lens)))))
    (subP (sumLenP (inProgram (inProgram (inProgram (inProgram (inProgram lens))))) (inProgram (inProgram (inProgram srcE))))
      (inProgram (inProgram (inProgram (inProgram (inProgram (numP e 3)))))))
    (inProgram (inProgram (inProgram srcE)))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram lens)))))) (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (numP e 3)))))))
    (inProgram (inProgram (inProgram (inProgram tgtE))))) ([], []) <|
  obindProgram (splitP (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram lens)))))))
    (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram (numP e 3))))))))
    (inProgram (inProgram (inProgram (inProgram (inProgram (inProgram tgtE))))))) ([], []) <|
  legsPairP (appP (inProgram (inProgram (inProgram srcE))) (inProgram (inProgram srcE))) (appP (inProgram (inProgram (inProgram (inProgram tgtE)))) (inProgram (inProgram (inProgram (inProgram srcE)))))

/-- The tag of the node. -/
def enodeTagP : Program I ℕ eI NB := (projectFirst NB _).comp (enodeFieldsP e)

/-- **The items of one node** (`legsDyn`). -/
def legsNodeP : Program I (Option (List Item × List Item)) eI OLegsB :=
  ifProgram (isNatProgram (enodeTagP e) 2) (juxtLP acc e) <| ifProgram (isNatProgram (enodeTagP e) 11) (juxtLP acc e) <|
  ifProgram (isNatProgram (enodeTagP e) 3) (placeLP lens acc e) <| ifProgram (isNatProgram (enodeTagP e) 4) (rotateLP lens acc e) <|
  ifProgram (isNatProgram (enodeTagP e) 5) (closeLP lens acc e) <| ifProgram (isNatProgram (enodeTagP e) 6) (compLP acc e 1 0) <|
  ifProgram (isNatProgram (enodeTagP e) 7) (envLP acc e 1) <| ifProgram (isNatProgram (enodeTagP e) 12) (compLP acc e 0 1) <|
  ifProgram (isNatProgram (enodeTagP e) 13) (bendLP lens acc e) <| ifProgram (isNatProgram (enodeTagP e) 15) (rotMapLP lens acc e) loc

theorem legsNodeP_run (i : I) :
    (legsNodeP lens acc e loc).run i = legsDyn (lens.run i) (acc.run i) (e.run i) (loc.run i) := by
  have key : ∀ en, e.run i = en →
      (legsNodeP lens acc e loc).run i = legsDyn (lens.run i) (acc.run i) en (loc.run i) := by
    intro en h
    have hd : itemDualP.run = Item.dual := funext itemDualP_run
    cases en <;>
      simp [hd, legsNodeP, enodeTagP, ifProgram_run, h, ENode.fields, legsDyn, juxtLP, compLP, placeLP, rotateLP, closeLP,
        bendLP, rotMapLP, dualItems, Option.map_eq_bind, two_mul]
  exact key _ rfl

end Node

/-! ## The fold over the nodes -/

/-- A node with its items where it reads no earlier node. -/
abbrev LEntB : BitEncoding (ENode × Option (List Item × List Item)) := prodBitEncoding enodeBits OLegsB

/-- The state of the fold: the lengths of the words and the items so far. -/
abbrev LStB : BitEncoding (List ℕ × List (Option (List Item × List Item))) := prodBitEncoding LNB LAccB

/-- One step of the fold of the items. -/
def legsStep (st : List ℕ × List (Option (List Item × List Item))) (en : ENode × Option (List Item × List Item)) :
    List ℕ × List (Option (List Item × List Item)) :=
  (st.1, st.2 ++ [legsDyn st.1 st.2 en.1 en.2])

/-- **One step of the fold of the items**, as a program. -/
def legsStepP : Program ((List ℕ × List (Option (List Item × List Item))) × (ENode × Option (List Item × List Item)))
    (List ℕ × List (Option (List Item × List Item))) (prodBitEncoding LStB LEntB) LStB :=
  let lens := (projectFirst LNB LAccB).comp (projectFirst LStB LEntB)
  let acc := (projectSecond LNB LAccB).comp (projectFirst LStB LEntB)
  let e := (projectFirst enodeBits OLegsB).comp (projectSecond LStB LEntB)
  let loc := (projectSecond enodeBits OLegsB).comp (projectSecond LStB LEntB)
  lens.fanout (appP acc (singleProgram (legsNodeP lens acc e loc)))

@[simp] theorem legsStepP_run (st : List ℕ × List (Option (List Item × List Item)))
    (en : ENode × Option (List Item × List Item)) : legsStepP.run (st, en) = legsStep st en := by
  simp [legsStepP, legsStep, legsNodeP_run]

/-- **The fold of the items**, capped by `C · (s + 1) ^ e`, from the lengths of the words and the nodes. -/
def legsFoldP (C e : ℕ) : Program (List ℕ × List (ENode × Option (List Item × List Item)))
    (List (Option (List Item × List Item))) (prodBitEncoding LNB (listBitEncoding LEntB)) LAccB :=
  (projectSecond LNB LAccB).comp ((boundedFold LStB LEntB legsStepP ([], []) C e).comp
    (((projectFirst LNB _).fanout (constant _ LAccB [])).fanout (projectSecond LNB _)))

/-- **Where every state fits the cap, the capped fold is the fold of the items.** -/
theorem legsFoldP_run (C e : ℕ) (lens : List ℕ) (ens : List (ENode × Option (List Item × List Item)))
    (hbound : ∀ consumed remaining, ens = consumed ++ remaining →
      LStB.size (consumed.foldl legsStep (lens, [])) ≤
        C * ((prodBitEncoding LStB (listBitEncoding LEntB)).size ((lens, []), ens) + 1) ^ e) :
    (legsFoldP C e).run (lens, ens) = (ens.foldl legsStep (lens, [])).2 := by
  have hrun : legsStepP.run = fun x => legsStep x.1 x.2 := by
    funext x
    obtain ⟨a, t⟩ := x
    simp
  simp only [legsFoldP, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run, projectSecond_run]
  rw [boundedFold_run]
  · simp only [hrun]
  · intro consumed remaining h
    rw [hrun]
    simpa [SymPlGH.Complexity.TM2ThreadedListFold.stateAfter] using hbound consumed remaining h

/-- The entries of the fold of the items: every node with its items where it reads no earlier node. -/
def legsEntries (K : RecordKit) (ws : WordProgram) (es : List ENode) : List (ENode × Option (List Item × List Item)) :=
  es.map fun e => (e, e.legs K ws fun _ => none)

theorem legsFrom_append_more (K : RecordKit) (ws : WordProgram) : ∀ (acc : List (Option (List Item × List Item)))
    (es : List ENode), ∃ more, legsFrom K ws acc es = acc ++ more ∧ more.length = es.length
  | acc, [] => ⟨[], by simp [legsFrom]⟩
  | acc, e :: es => by
      obtain ⟨more, h, hl⟩ := legsFrom_append_more K ws (acc ++ [e.legs K ws fun j => acc.getD j none]) es
      refine ⟨(e.legs K ws fun j => acc.getD j none) :: more, ?_, by simp [hl]⟩
      rw [legsFrom, h]
      simp

/-- **The items of all nodes are the fold of the items** where every node has its items. -/
theorem legsFrom_eq_foldl (K : RecordKit) (ws : WordProgram) : ∀ (acc : List (Option (List Item × List Item)))
    (es : List ENode), (∀ j, acc.length ≤ j → j < acc.length + es.length →
      ((legsFrom K ws acc es).getD j none).isSome) →
    legsFrom K ws acc es = ((legsEntries K ws es).foldl legsStep (wordLens ws, acc)).2
  | _, [], _ => rfl
  | acc, e :: es, h => by
      have hv : ((e.legs K ws fun j => acc.getD j none)).isSome := by
        have := h acc.length le_rfl (by simp)
        rw [legsFrom] at this
        obtain ⟨more, hm, -⟩ := legsFrom_append_more K ws (acc ++ [e.legs K ws fun j => acc.getD j none]) es
        rw [hm] at this
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left] using this
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
      rw [legsFrom, legsEntries, List.map_cons, List.foldl_cons, ← legsEntries]
      have hstep : legsStep (wordLens ws, acc) (e, e.legs K ws fun _ => none) =
          (wordLens ws, acc ++ [e.legs K ws fun j => acc.getD j none]) := by
        simp only [legsStep, legsDyn_of_some K ws acc e hv, hv]
      rw [hstep]
      apply legsFrom_eq_foldl K ws _ es
      intro j hj1 hj2
      rw [legsFrom] at h
      exact h j (by simp at hj1; omega) (by simp at hj2 ⊢; omega)

end SymPlGH.Paper.Section14Record
