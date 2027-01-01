module

public import SymPlGH.Paper.Section14RecordProgramLeafRetire
public import SymPlGH.Paper.Section14RecordProgramOpsTreeLists

/-!
# The passages of the items of a record by a machine (proof of Lemma 14.23)

The passage of the crossing of a key in a tree (`RTree.invOf`) is the passage of the first crossing of that key in
the list of the crossings of the tree in contour order (`invOf_eq_find`), a list read off the tree (`crossRules`).
So the passage read for an item of a record, and the node with passage of an item (`Record.slItemFlag`), are read off
the crossings of all trees of the record by machines (`itemFlagP_run`), on every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run flattenProgram flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run notP notP_run)

/-- The rules of the crossings of a tree, with their passages, in contour order. -/
def crossRules : ListRules (ℕ × Bool) (prodBitEncoding NB BB) where
  pre := singleProgram (cKey.fanout cInv)
  suf := constant _ _ []
  readout := constant _ _ []
  corner := constant _ _ []
  cX := 3
  pre_len := fun _ => by simp
  suf_len := fun _ => by simp
  readout_len := fun _ => by simp
  corner_len := fun _ => by simp
  pre_size := fun M f h1 _ x hx => by
    simp at hx; subst hx
    rw [prodBitEncoding_size, boolBitEncoding_size]; have := nb_le_size h1; simp only at this ⊢; omega
  suf_size := fun M f _ _ x hx => by simp at hx
  readout_size := fun M f _ _ _ _ x hx => by simp at hx
  corner_size := fun M c _ x hx => by simp at hx

/-- The first passage of a key in a list of crossings. -/
def firstPass (k : ℕ) (l : List (ℕ × Bool)) : Option Bool := (l.find? fun x => decide (x.1 = k)).map Prod.snd

theorem firstPass_append (k : ℕ) (a b : List (ℕ × Bool)) :
    firstPass k (a ++ b) = (firstPass k a).orElse fun _ => firstPass k b := by
  unfold firstPass
  rw [List.find?_append]
  cases a.find? (fun x => decide (x.1 = k)) <;> rfl

mutual
/-- **The passage of the crossing of a key is the first passage of the key among the crossings.** -/
theorem invOf_eq_find (k : ℕ) : ∀ t : RTree, t.invOf k = firstPass k (crossRules.ltree t)
  | .equality cs => by rw [RTree.invOf, ListRules.ltree, forest_invOf_eq_find k cs]
  | .crossing key p inv c => by
      rw [RTree.invOf, ListRules.ltree, invOf_eq_find k c]
      simp only [crossRules, singleProgram_run, Program.fanout_run, cKey, cInv, Program.comp_run, Function.comp_apply,
        projectFirst_run, projectSecond_run, constant_run, List.append_nil, List.singleton_append]
      by_cases h : key = k <;> simp [firstPass, h]
  | .readout _ _ _ _ => by simp [RTree.invOf, ListRules.ltree, crossRules, firstPass]
  | .corner _ => by simp [RTree.invOf, ListRules.ltree, crossRules, firstPass]

theorem forest_invOf_eq_find (k : ℕ) : ∀ cs : RForest, RForest.invOf k cs = firstPass k (crossRules.lforest cs)
  | .nil => rfl
  | .cons t rest => by
      rw [RForest.invOf, ListRules.lforest, firstPass_append, invOf_eq_find k t, forest_invOf_eq_find k rest]
end

theorem reduceOption_headD_eq (k : ℕ) : ∀ ts : List RTree,
    (ts.map (RTree.invOf k)).reduceOption.headD false =
      (firstPass k (ts.map crossRules.ltree).flatten).getD false
  | [] => rfl
  | t :: ts => by
    rw [List.map_cons, List.map_cons, List.flatten_cons, firstPass_append, invOf_eq_find k t]
    rcases firstPass k (crossRules.ltree t) with _ | b
    · simp only [List.reduceOption_cons_of_none, Option.orElse_none]
      exact reduceOption_headD_eq k ts
    · simp [List.reduceOption_cons_of_some]

section Flags

variable {J : Type} {eJ : BitEncoding J}

/-- **The crossings of all trees of a record**, with their passages. -/
def crossAllP (r : Program J Record eJ recordData) : Program J (List (ℕ × Bool)) eJ itemsBits :=
  flattenProgram ((mapFramedList crossRules.ltreeP).comp (rtreesP r))

theorem crossAllP_run (r : Program J Record eJ recordData) (j : J) :
    (crossAllP r).run j = ((r.run j).rtrees.map crossRules.ltree).flatten := by
  simp only [crossAllP, flattenProgram_run, Program.comp_run, Function.comp_apply, mapFramedList_run, rtreesP_run]
  congr 1
  apply List.map_congr_left
  intro t _
  exact ListRules.ltreeP_run _ t

/-- **The passage read for an item of key `k`.** -/
def passOfP (cross : Program J (List (ℕ × Bool)) eJ itemsBits) (k : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  let hits := flatMapWithProgram cross (ifProgram (eqP (itFstP (entProgram strItemBits)) (inProgram k)) (singleProgram (entProgram strItemBits))
    (constant _ itemsBits []))
  ifProgram (eqP (lengthProgram hits) (natProgram 0)) (constant _ BB false) (itSndP (getDP (natProgram 0) hits (0, false)))

theorem passOfP_run (cross : Program J (List (ℕ × Bool)) eJ itemsBits) (k : Program J ℕ eJ NB) (j : J) :
    (passOfP cross k).run j = (firstPass (k.run j) (cross.run j)).getD false := by
  have hf : (flatMapWithProgram cross (ifProgram (eqP (itFstP (entProgram strItemBits)) (inProgram k)) (singleProgram (entProgram strItemBits))
      (constant _ itemsBits []))).run j = (cross.run j).filter fun x => decide (x.1 = k.run j) := by
    simp only [flatMapWithProgram_run, ifProgram_run, eqP_run, itFstP_run, entProgram_run, inProgram_run, singleProgram_run, constant_run]
    exact M2Close.flatMap_ite_eq_filter_gen _ _
  simp only [passOfP, ifProgram_run, eqP_run, lengthProgram_run, natProgram_run, constant_run, itSndP_run, getDP_run, hf, firstPass]
  rw [← List.head?_filter]
  generalize (cross.run j).filter (fun x => decide (x.1 = k.run j)) = L
  rcases L with _ | ⟨a, l⟩ <;> simp

/-- **The node with passage of an item** (`Record.slItemFlag`). -/
def itemFlagP (cross : Program J (List (ℕ × Bool)) eJ itemsBits) (it : Program J RItem eJ ritemBits) :
    Program J (ℕ × Bool) eJ strItemBits :=
  let inv := passOfP cross (itKeyP it)
  let side := itSideP it
  (itNodeP it).fanout (ifProgram ((optionIsSome BB).comp side)
    (ifProgram ((optionGetD BB false).comp side) inv (notP inv)) (constant _ BB false))

theorem itemFlagP_run (r : Program J Record eJ recordData) (it : Program J RItem eJ ritemBits) (j : J) :
    (itemFlagP (crossAllP r) it).run j = (r.run j).slItemFlag (it.run j) := by
  simp only [itemFlagP, Program.fanout_run, itNodeP_run, ifProgram_run, Program.comp_run, Function.comp_apply,
    optionIsSome_run, itSideP_run, optionGetD_run, passOfP_run, crossAllP_run, itKeyP_run, notP_run, constant_run,
    Record.slItemFlag, reduceOption_headD_eq]
  rcases (it.run j).side with _ | _ | _ <;> rfl

end Flags

end SymPlGH.Paper.Section14Record
