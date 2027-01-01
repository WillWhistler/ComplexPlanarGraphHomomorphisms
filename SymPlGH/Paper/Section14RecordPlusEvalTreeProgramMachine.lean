module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeSpec
public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeProg

/-!
# The items of a tree read from its records by a stack of frames (Section 14.10)

A tree of a record is read from its records in preorder (`treeRecs`) together with the items each record prints
(`ItemEnt`). The items of the tree in reversed preorder (`revItemsT`) are printed by one step per record
(`itemStep`): an equality tensor prints its empty product and opens a frame of its further legs, a crossing opens a
frame with the items printed at its end, and a readout leaf and a corner leaf end a subtree; at the end of a subtree
the frames whose legs are all read are closed, and the next frame prints a product (`itemCascade`). The reading of the
records gives the items (`itemFold_treeRecs`). Each step grows its state by at most the size of its entry, so the
reading is a program (`itemFoldP`).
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
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  subP subP_run leP leP_run isNatProgram isNatProgram_run)

section Spec

variable {α : Type} (U Pr : α) (cr : ℕ → Bool → List α) (rd : ℕ → ℕ → ℕ → List α)

mutual
/-- **The items of a tree in reversed preorder**: an equality tensor prints its empty product first and a product
after each further leg, a crossing prints its items after its child, a readout leaf its items, a corner leaf the
empty product. -/
def revItemsT : RTree → List α
  | .equality cs => U :: revItemsF cs
  | .crossing _ p inv c => revItemsT c ++ cr p inv
  | .readout _ k p d => rd k p d
  | .corner _ => [U]

/-- The items of the further legs of an equality tensor in reversed preorder. -/
def revItemsF : RForest → List α
  | .nil => []
  | .cons t rest => revItemsT t ++ Pr :: revItemsF rest
end

/-- The items a record prints itself: the items at the end of a crossing, and the items of a readout leaf. -/
def recItems (r : List ℕ) : List α :=
  if r.getD 0 0 = 1 then cr (r.getD 2 0) (r.getD 3 0 == 1)
  else if r.getD 0 0 = 2 then rd (r.getD 2 0) (r.getD 3 0) (r.getD 4 0)
  else []

/-- An entry of the reading: a record and the items it prints. -/
abbrev ItemEnt (α : Type) := List ℕ × List α

/-- A frame: the further legs still to be read and the items at its end. -/
abbrev ItemFrame (α : Type) := ℕ × List α

/-- The entry of a record. -/
def itemEnt (r : List ℕ) : ItemEnt α := (r, recItems cr rd r)

/-- **The end of a subtree**: the frames whose legs are all read are closed with their items; the next frame prints a
product. -/
def itemCascade : List (ItemFrame α) → List α → List (ItemFrame α) × List α
  | [], out => ([], out)
  | (rem, post) :: st, out =>
      if rem ≤ 1 then itemCascade st (out ++ post) else ((rem - 1, post) :: st, out ++ [Pr])

/-- **One step of the reading of the records**: an equality tensor prints its empty product and opens a frame of its
further legs (none: the end of a subtree), a crossing opens a frame of one leg with its items, a readout leaf and a
corner leaf print their items and end a subtree. -/
def itemStep (st : List (ItemFrame α) × List α) (e : ItemEnt α) : List (ItemFrame α) × List α :=
  if e.1.getD 0 0 = 0 then
    if e.1.getD 1 0 = 0 then itemCascade Pr st.1 (st.2 ++ [U])
    else ((e.1.getD 1 0, [Pr]) :: st.1, st.2 ++ [U])
  else if e.1.getD 0 0 = 1 then ((1, e.2) :: st.1, st.2)
  else if e.1.getD 0 0 = 2 then itemCascade Pr st.1 (st.2 ++ e.2)
  else itemCascade Pr st.1 (st.2 ++ [U])

theorem RForest.length_eq_zero : ∀ cs : RForest, cs.length = 0 → cs = .nil
  | .nil, _ => rfl
  | .cons t rest, h => by simp [RForest.length] at h

mutual
/-- **The reading of the records of a tree** closes the frames below it after its items. -/
theorem itemFold_tree : ∀ (t : RTree) (st : List (ItemFrame α)) (out : List α) (rest : List (ItemEnt α)),
    ((treeRecs t).map (itemEnt cr rd) ++ rest).foldl (itemStep U Pr) (st, out) =
      rest.foldl (itemStep U Pr) (itemCascade Pr st (out ++ revItemsT U Pr cr rd t))
  | .equality .nil, st, out, rest => by
      simp [treeRecs, forestRecs, itemStep, itemEnt, RForest.length, revItemsT, revItemsF]
  | .equality (.cons t more), st, out, rest => by
      rw [treeRecs, List.map_cons, List.cons_append, List.foldl_cons]
      have hl : (RForest.cons t more).length ≠ 0 := by simp [RForest.length]
      have hs : itemStep U Pr (st, out) (itemEnt cr rd [0, (RForest.cons t more).length]) =
          (((RForest.cons t more).length, [Pr]) :: st, out ++ [U]) := by
        simp [itemStep, itemEnt, hl]
      rw [hs, itemFold_forest (.cons t more) st (out ++ [U]) rest (by simp [RForest.length])]
      simp [revItemsT]
  | .crossing key p inv c, st, out, rest => by
      rw [treeRecs, List.map_cons, List.cons_append, List.foldl_cons]
      have hs : itemStep U Pr (st, out) (itemEnt cr rd [1, key, p, inv.toNat]) = ((1, cr p inv) :: st, out) := by
        cases inv <;> simp [itemStep, itemEnt, recItems]
      rw [hs, itemFold_tree c]
      simp [itemCascade, revItemsT]
  | .readout key k p d, st, out, rest => by
      simp [treeRecs, itemStep, itemEnt, recItems, revItemsT]
  | .corner c, st, out, rest => by
      simp [treeRecs, itemStep, itemEnt, recItems, revItemsT]

/-- The reading of the records of the further legs of an equality tensor, in its frame. -/
theorem itemFold_forest : ∀ (cs : RForest) (st : List (ItemFrame α)) (out : List α) (rest : List (ItemEnt α)),
    0 < cs.length →
    ((forestRecs cs).map (itemEnt cr rd) ++ rest).foldl (itemStep U Pr) ((cs.length, [Pr]) :: st, out) =
      rest.foldl (itemStep U Pr) (itemCascade Pr st (out ++ revItemsF U Pr cr rd cs))
  | .nil, _, _, _, h => by simp [RForest.length] at h
  | .cons t more, st, out, rest, _ => by
      rw [forestRecs, List.map_append, List.append_assoc, itemFold_tree t]
      by_cases hm : more.length = 0
      · have h0 := RForest.length_eq_zero more hm
        subst h0
        simp [itemCascade, RForest.length, forestRecs, revItemsF]
      · have hc : itemCascade Pr (((RForest.cons t more).length, [Pr]) :: st) (out ++ revItemsT U Pr cr rd t) =
            ((more.length, [Pr]) :: st, out ++ revItemsT U Pr cr rd t ++ [Pr]) := by
          have h1 : ¬ ((RForest.cons t more).length ≤ 1) := by simp [RForest.length]; omega
          rw [itemCascade, if_neg h1]
          simp [RForest.length]
        rw [hc, itemFold_forest more st _ rest (by omega)]
        simp [revItemsF]
end

/-- **The items of a tree from its records**, in reversed preorder. -/
theorem itemFold_treeRecs (t : RTree) :
    (((treeRecs t).map (itemEnt cr rd)).foldl (itemStep U Pr) ([], [])).2 = revItemsT U Pr cr rd t := by
  have h := itemFold_tree U Pr cr rd t [] [] []
  simp only [List.append_nil, List.foldl_nil, List.nil_append] at h
  rw [h]
  rfl

end Spec

/-! ## The reading as a program -/

section Prog

variable {α : Type} (eα : BitEncoding α) (U Pr : α)

/-- The items. -/
abbrev ItB : BitEncoding (List α) := listBitEncoding eα
/-- A frame. -/
abbrev IFrB : BitEncoding (ItemFrame α) := prodBitEncoding NB (ItB eα)
/-- The stack of frames. -/
abbrev IStkB : BitEncoding (List (ItemFrame α)) := listBitEncoding (IFrB eα)
/-- The state of the reading. -/
abbrev IStateB : BitEncoding (List (ItemFrame α) × List α) := prodBitEncoding (IStkB eα) (ItB eα)
/-- An entry. -/
abbrev IEntB : BitEncoding (ItemEnt α) := prodBitEncoding LNB (ItB eα)

/-- The state of the pass over the frames: whether it has stopped, the frames kept, and the items. -/
abbrev ICSt (α : Type) := Bool × List (ItemFrame α) × List α

/-- The encoding of the state of the pass over the frames. -/
abbrev ICStB : BitEncoding (ICSt α) := prodBitEncoding BB (prodBitEncoding (IStkB eα) (ItB eα))

/-- **One step of the end of a subtree**: a frame whose legs are all read is closed with its items; at the first
other frame the pass stops, with a product printed. -/
def itemCascadeStep (c : ICSt α) (f : ItemFrame α) : ICSt α :=
  if c.1 then (true, c.2.1 ++ [f], c.2.2)
  else if f.1 ≤ 1 then (false, c.2.1, c.2.2 ++ f.2)
  else (true, c.2.1 ++ [(f.1 - 1, f.2)], c.2.2 ++ [Pr])

theorem foldl_itemCascadeStep_stopped : ∀ (st kept : List (ItemFrame α)) (out : List α),
    st.foldl (itemCascadeStep Pr) (true, kept, out) = (true, kept ++ st, out)
  | [], kept, out => by simp
  | f :: st, kept, out => by
      rw [List.foldl_cons, itemCascadeStep, if_pos rfl, foldl_itemCascadeStep_stopped st]
      simp

/-- **The pass over the frames is the end of a subtree.** -/
theorem foldl_itemCascadeStep : ∀ (st kept : List (ItemFrame α)) (out : List α),
    (st.foldl (itemCascadeStep Pr) (false, kept, out)).2 =
      (kept ++ (itemCascade Pr st out).1, (itemCascade Pr st out).2)
  | [], kept, out => by simp [itemCascade]
  | (rem, post) :: st, kept, out => by
      rw [List.foldl_cons, itemCascadeStep]
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold itemCascade
      by_cases h1 : rem ≤ 1
      · simp only [h1, ↓reduceIte]
        exact foldl_itemCascadeStep st kept (out ++ post)
      · simp only [h1, ↓reduceIte, foldl_itemCascadeStep_stopped]
        simp

theorem bool_size' (b : Bool) : BB.size b = 1 := by cases b <;> rfl

theorem itemCascadeStep_size (c : ICSt α) (f : ItemFrame α) :
    (ICStB eα).size (itemCascadeStep Pr c f) ≤ (ICStB eα).size c + 4 * (IFrB eα).size f + (2 * eα.size Pr + 8) := by
  obtain ⟨b, kept, out⟩ := c
  obtain ⟨rem, post⟩ := f
  have hm : natBitEncoding.size (rem - 1) ≤ natBitEncoding.size rem := natBitEncoding_size_mono (by omega)
  have hp := lsize_append_le eα out post
  unfold itemCascadeStep
  dsimp only
  split_ifs <;> simp only [prodBitEncoding_size, bool_size', lsize_snoc, ItB, IFrB, IStkB, IStateB, ICStB, IEntB, NB,
    LNB] at * <;> omega

/-- **One step of the end of a subtree**, as a program. -/
def itemCascadeStepP : Program (ICSt α × ItemFrame α) (ICSt α) (prodBitEncoding (ICStB eα) (IFrB eα)) (ICStB eα) :=
  let I := prodBitEncoding (ICStB eα) (IFrB eα)
  let stopped : Program (ICSt α × ItemFrame α) Bool I BB := (projectFirst BB _).comp (projectFirst (ICStB eα) (IFrB eα))
  let kept : Program (ICSt α × ItemFrame α) (List (ItemFrame α)) I (IStkB eα) :=
    (projectFirst (IStkB eα) (ItB eα)).comp ((projectSecond BB _).comp (projectFirst (ICStB eα) (IFrB eα)))
  let out : Program (ICSt α × ItemFrame α) (List α) I (ItB eα) :=
    (projectSecond (IStkB eα) (ItB eα)).comp ((projectSecond BB _).comp (projectFirst (ICStB eα) (IFrB eα)))
  let fr : Program (ICSt α × ItemFrame α) (ItemFrame α) I (IFrB eα) := projectSecond (ICStB eα) (IFrB eα)
  let rem : Program (ICSt α × ItemFrame α) ℕ I NB := (projectFirst NB (ItB eα)).comp fr
  let post : Program (ICSt α × ItemFrame α) (List α) I (ItB eα) := (projectSecond NB (ItB eα)).comp fr
  ifProgram stopped ((constant I BB true).fanout ((appP kept (singleProgram fr)).fanout out))
    (ifProgram (leP rem (natProgram 1)) ((constant I BB false).fanout (kept.fanout (appP out post)))
      ((constant I BB true).fanout ((appP kept (singleProgram ((subP rem (natProgram 1)).fanout post))).fanout
        (appP out (constant I (ItB eα) [Pr])))))

@[simp] theorem itemCascadeStepP_run (c : ICSt α) (f : ItemFrame α) :
    (itemCascadeStepP eα Pr).run (c, f) = itemCascadeStep Pr c f := by
  obtain ⟨b, kept, out⟩ := c
  obtain ⟨rem, post⟩ := f
  unfold itemCascadeStep
  by_cases hb : b = true
  · subst hb; simp [itemCascadeStepP, ifProgram_run, constant_run]
  · have hb' : b = false := by simpa using hb
    subst hb'
    by_cases h1 : rem ≤ 1
    · simp [itemCascadeStepP, ifProgram_run, constant_run, natProgram_run, h1]
    · simp [itemCascadeStepP, ifProgram_run, constant_run, natProgram_run, h1]

/-- **The end of a subtree**, as a program. -/
def itemCascadeP : Program (List (ItemFrame α) × List α) (List (ItemFrame α) × List α) (IStateB eα) (IStateB eα) :=
  let fold := linFold (ICStB eα) (IFrB eα) (itemCascadeStepP eα Pr) 4 (2 * eα.size Pr + 8)
    (fun c f => by rw [itemCascadeStepP_run]; exact itemCascadeStep_size eα Pr c f)
  ((projectFirst (IStkB eα) (ItB eα)).comp ((projectSecond BB _).comp fold) |>.fanout
    ((projectSecond (IStkB eα) (ItB eα)).comp ((projectSecond BB _).comp fold))).comp
    (((constant (IStateB eα) BB false).fanout ((constant (IStateB eα) (IStkB eα) []).fanout
      (projectSecond (IStkB eα) (ItB eα)))).fanout (projectFirst (IStkB eα) (ItB eα)))

@[simp] theorem itemCascadeP_run (st : List (ItemFrame α)) (out : List α) :
    (itemCascadeP eα Pr).run (st, out) = itemCascade Pr st out := by
  have h := foldl_itemCascadeStep Pr st [] out
  simp only [List.nil_append] at h
  have hrun : (fun s x => (itemCascadeStepP eα Pr).run (s, x)) = itemCascadeStep Pr := by funext s x; simp
  simp only [itemCascadeP, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run, projectSecond_run,
    linFold_run, hrun]
  try rw [h]

theorem itemCascade_size : ∀ (st : List (ItemFrame α)) (out : List α),
    (IStateB eα).size (itemCascade Pr st out) ≤ (IStateB eα).size (st, out) + (2 * eα.size Pr + 2)
  | [], out => by simp [itemCascade]
  | (rem, post) :: st, out => by
      have hm : natBitEncoding.size (rem - 1) ≤ natBitEncoding.size rem := natBitEncoding_size_mono (by omega)
      have hp := lsize_append_le eα out post
      unfold itemCascade
      by_cases h1 : rem ≤ 1
      · simp only [h1, ↓reduceIte]
        have ih := itemCascade_size st (out ++ post)
        simp only [prodBitEncoding_size, listBitEncoding_size_cons', ItB, IFrB, IStkB, IStateB, NB] at ih hm hp ⊢
        omega
      · simp only [h1, ↓reduceIte, prodBitEncoding_size, listBitEncoding_size_cons', lsize_snoc, ItB, IFrB, IStkB,
          IStateB, NB] at hm hp ⊢
        omega

/-- The constant part of the growth of a step of the reading. -/
abbrev itemC : ℕ := 8 * eα.size Pr + 4 * eα.size U + 40

theorem itemStep_size (st : List (ItemFrame α) × List α) (e : ItemEnt α) :
    (IStateB eα).size (itemStep U Pr st e) ≤ (IStateB eα).size st + 8 * (IEntB eα).size e + itemC eα U Pr := by
  obtain ⟨stk, out⟩ := st
  obtain ⟨r, x⟩ := e
  simp only [itemC]
  have g1 := lsize_getD_le r 1
  have hx := lsize_append_le eα out x
  have h1 : natBitEncoding.size 1 ≤ 2 := by decide
  have c1 := itemCascade_size eα Pr stk (out ++ [U])
  have c2 := itemCascade_size eα Pr stk (out ++ x)
  unfold itemStep
  dsimp only
  split_ifs <;> simp only [prodBitEncoding_size, listBitEncoding_size_cons', lsize_snoc, lsize_singleton, lsize_nil, ItB, IFrB,
    IStkB, IStateB, IEntB, NB, LNB] at c1 c2 g1 hx h1 ⊢ <;> omega

/-- The input of a step of the reading. -/
abbrev IInB : BitEncoding ((List (ItemFrame α) × List α) × ItemEnt α) := prodBitEncoding (IStateB eα) (IEntB eα)

/-- **One step of the reading of the records**, as a program. -/
def itemStepP : Program ((List (ItemFrame α) × List α) × ItemEnt α) (List (ItemFrame α) × List α) (IInB eα)
    (IStateB eα) :=
  let I := IInB eα
  let stk : Program _ (List (ItemFrame α)) I (IStkB eα) := (projectFirst (IStkB eα) (ItB eα)).comp
    (projectFirst (IStateB eα) (IEntB eα))
  let out : Program _ (List α) I (ItB eα) := (projectSecond (IStkB eα) (ItB eα)).comp
    (projectFirst (IStateB eα) (IEntB eα))
  let r : Program _ (List ℕ) I LNB := (projectFirst LNB (ItB eα)).comp (projectSecond (IStateB eα) (IEntB eα))
  let x : Program _ (List α) I (ItB eα) := (projectSecond LNB (ItB eα)).comp (projectSecond (IStateB eα) (IEntB eα))
  let f0 : Program _ ℕ I NB := getDP (natProgram 0) r 0
  let f1 : Program _ ℕ I NB := getDP (natProgram 1) r 0
  let close (more : Program _ (List α) I (ItB eα)) : Program _ (List (ItemFrame α) × List α) I (IStateB eα) :=
    (itemCascadeP eα Pr).comp (stk.fanout (appP out more))
  ifProgram (isNatProgram f0 0)
    (ifProgram (isNatProgram f1 0) (close (constant I (ItB eα) [U]))
      ((consP (f1.fanout (constant I (ItB eα) [Pr])) stk).fanout (appP out (constant I (ItB eα) [U]))))
    (ifProgram (isNatProgram f0 1) ((consP ((natProgram 1).fanout x) stk).fanout out)
      (ifProgram (isNatProgram f0 2) (close x) (close (constant I (ItB eα) [U]))))

@[simp] theorem itemStepP_run (st : List (ItemFrame α) × List α) (e : ItemEnt α) :
    (itemStepP eα U Pr).run (st, e) = itemStep U Pr st e := by
  obtain ⟨stk, out⟩ := st
  obtain ⟨r, x⟩ := e
  simp only [itemStepP, ifProgram_run, isNatProgram_run, getDP_run, natProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, Program.fanout_run, consP_run, appP_run, singleProgram_run, constant_run, itemCascadeP_run,
    decide_eq_true_eq]
  unfold itemStep
  rfl

/-- **The reading of the records**, as a program. -/
def itemFoldP : Program ((List (ItemFrame α) × List α) × List (ItemEnt α)) (List (ItemFrame α) × List α)
    (prodBitEncoding (IStateB eα) (listBitEncoding (IEntB eα))) (IStateB eα) :=
  linFold (IStateB eα) (IEntB eα) (itemStepP eα U Pr) 8 (itemC eα U Pr)
    (fun st e => by rw [itemStepP_run]; exact itemStep_size eα U Pr st e)

@[simp] theorem itemFoldP_run (st : List (ItemFrame α) × List α) (es : List (ItemEnt α)) :
    (itemFoldP eα U Pr).run (st, es) = es.foldl (itemStep U Pr) st := by
  have hrun : (fun s x => (itemStepP eα U Pr).run (s, x)) = itemStep U Pr := by funext s x; simp
  simp [itemFoldP, hrun]

end Prog

end SymPlGH.Paper.Section14Record
