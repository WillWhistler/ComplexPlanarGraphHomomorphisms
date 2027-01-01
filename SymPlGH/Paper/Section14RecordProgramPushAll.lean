module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Write
public import SymPlGH.Paper.Section14RecordProgramOpsNormP

/-!
# The string of a list of items by a machine (proof of Lemma 14.23)

The nodes of the string of a list of items (`pushAll`) are written from the last item: its node (or the dual of it),
then for each item before one concatenation of the node of the item (or of its dual) with the string so far. In
closed form (`pushAll_closed`) every item writes the nodes read off the items after it, as the pieces of an interval do
(`pieceCost`, `piecesBefore`, `stringBefore`); a machine computes it on every program and list (`pushAllP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The step of `pushAll` on one more item, read from the last. -/
def pushStep (st : Option ℕ × WordProgram) (x : ℕ × Bool) : Option ℕ × WordProgram :=
  (some (pushNodeS st.2 st.1 x.1 x.2).1, (pushNodeS st.2 st.1 x.1 x.2).2)

theorem pushAll_eq_pushSteps (ws : WordProgram) (l : List (ℕ × Bool)) : pushAll ws l = l.reverse.foldl pushStep (none, ws) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons, List.foldl_append, ← ih]; rfl

/-- The nodes an item writes at the program length `L`, the string so far at node `P`. -/
def pushNodesAt (L P : ℕ) (x : ℕ × Bool) : WordProgram := if x.2 then [.dual x.1, .cat L P] else [.cat x.1 P]

/-- **The nodes written by the items after the first**, each read off the items before it. -/
def pushNodes (n y : ℕ) (xs : List (ℕ × Bool)) : WordProgram :=
  ((List.range xs.length).zip xs).flatMap fun jx => pushNodesAt (n + piecesBefore xs jx.1) (stringBefore n y xs jx.1) jx.2

theorem pushStep_some (w : WordProgram) (y : ℕ) (x : ℕ × Bool) :
    pushStep (some y, w) x = (some (w.length + pieceCost x - 1), w ++ pushNodesAt w.length y x) := by
  unfold pushStep pushNodeS pushNodesAt pieceCost
  rcases x with ⟨p, _ | _⟩ <;> simp

theorem foldl_pushStep_eq : ∀ (xs : List (ℕ × Bool)) (w : WordProgram) (y : ℕ),
    xs.foldl pushStep (some y, w) =
      (some (if xs = [] then y else w.length + piecesBefore xs xs.length - 1), w ++ pushNodes w.length y xs)
  | [], w, y => by simp [pushNodes]
  | x :: xs, w, y => by
      rw [List.foldl_cons, pushStep_some, foldl_pushStep_eq xs]
      have hc := pieceCost_pos x
      simp only [List.length_append]
      have hlen : (pushNodesAt w.length y x).length = pieceCost x := by
        unfold pushNodesAt pieceCost; cases x.2 <;> rfl
      rw [hlen]
      refine Prod.ext ?_ ?_
      · simp only [List.cons_ne_nil, if_false, List.length_cons, piecesBefore_succ, Option.some.injEq]
        split_ifs with h
        · subst h; simp [piecesBefore]
        · omega
      · simp only [List.append_assoc]
        congr 1
        unfold pushNodes
        rw [List.length_cons, zip_range_succ, List.flatMap_cons, List.flatMap_map]
        congr 1
        apply List.flatMap_congr
        intro jx _
        simp only [stringBefore, piecesBefore_succ, Nat.add_one_ne_zero, if_false]
        congr 1
        · omega
        · by_cases h : jx.1 = 0
          · simp [h, piecesBefore]
          · rw [if_neg h]; omega

theorem pushStep_none (ws : WordProgram) (x : ℕ × Bool) :
    pushStep (none, ws) x = (some (firstPiece ws x).2, (firstPiece ws x).1) := by
  unfold pushStep pushNodeS firstPiece
  rcases x with ⟨p, _ | _⟩ <;> simp

/-- **The string of a list of items in closed form.** -/
theorem pushAll_closed (ws : WordProgram) (l : List (ℕ × Bool)) : pushAll ws l =
    match l.reverse with
    | [] => (none, ws)
    | x :: xs => (some (if xs = [] then (firstPiece ws x).2 else (firstPiece ws x).1.length + piecesBefore xs xs.length - 1),
        (firstPiece ws x).1 ++ pushNodes (firstPiece ws x).1.length (firstPiece ws x).2 xs) := by
  rw [pushAll_eq_pushSteps]
  rcases l.reverse with _ | ⟨x, xs⟩
  · rfl
  · rw [List.foldl_cons, pushStep_none, foldl_pushStep_eq]

/-! ## The machine -/

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run enumProgram enumProgram_run
  flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  subP subP_run isNatProgram isNatProgram_run)

section Machines

variable {I : Type} {eI : BitEncoding I}

/-- **The nodes written by the items after the first, by a machine.** -/
def pushNodesP (n y : Program I ℕ eI NB) (xs : Program I (List (ℕ × Bool)) eI piecesBits) :
    Program I WordProgram eI programBits :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) eI
  let j : Program _ ℕ e NB := (projectFirst NB _).comp (entProgram _)
  let p : Program _ ℕ e NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (entProgram _))
  let inv : Program _ Bool e BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (entProgram _))
  let L : Program _ ℕ e NB := addP (inProgram n) (piecesBeforeP (inProgram xs) j)
  let yp : Program _ ℕ e NB := ifProgram (isNatProgram j 0) (inProgram y) (subP L (natProgram 1))
  flatMapWithProgram (enumProgram xs) (ifProgram inv (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (dualNodeP p)
    (singleProgram (catNodeQ L yp))) (singleProgram (catNodeQ p yp)))

theorem pushNodesP_run (n y : Program I ℕ eI NB) (xs : Program I (List (ℕ × Bool)) eI piecesBits) (i : I) :
    (pushNodesP n y xs).run i = pushNodes (n.run i) (y.run i) (xs.run i) := by
  simp only [pushNodesP, flatMapWithProgram_run, enumProgram_run, mapIdx_pair_eq_zip, pushNodes]
  apply List.flatMap_congr
  intro jx _
  simp only [ifProgram_run, Program.comp_run, Function.comp_apply, projectSecond_run, projectFirst_run, entProgram_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, dualNodeP_run, singleProgram_run, catNodeQ_run, isNatProgram_run, inProgram_run,
    addP_run, piecesBeforeP_run, subP_run, natProgram_run, pushNodesAt, stringBefore]
  by_cases h : jx.1 = 0 <;> simp [h]

variable (ws : Program I WordProgram eI programBits) (l : Program I (List (ℕ × Bool)) eI piecesBits)

/-- **The string of a list of items** (`pushAll`), by a machine. -/
def pushAllP : Program I (Option ℕ × WordProgram) eI (prodBitEncoding (optionBitEncoding NB) programBits) :=
  let xs := revProgram l
  let rest := dropP (natProgram 1) xs
  ifProgram (isNatProgram (lengthProgram xs) 0) ((constant _ (optionBitEncoding NB) none).fanout ws)
    (((optionSome NB).comp (ifProgram (isNatProgram (lengthProgram rest) 0) (firstY ws xs)
        (subP (addP (lengthProgram (firstW ws xs)) (piecesBeforeP rest (lengthProgram rest))) (natProgram 1)))).fanout
      (appP (firstW ws xs) (pushNodesP (lengthProgram (firstW ws xs)) (firstY ws xs) rest)))

theorem pushAllP_run (i : I) : (pushAllP ws l).run i = pushAll (ws.run i) (l.run i) := by
  rw [pushAll_closed]
  rcases h : (l.run i).reverse with _ | ⟨x, xs⟩
  · simp [pushAllP, h]
  · have h' : (revProgram l).run i = x :: xs := by rw [revProgram_run, h]
    obtain ⟨hw, hy⟩ := firstWY_run ws (revProgram l) i x xs h'
    simp only [pushAllP, ifProgram_run, isNatProgram_run, lengthProgram_run, h', List.length_cons, Nat.add_one_ne_zero, decide_false,
      Bool.false_eq_true, if_false, Program.fanout_run, Program.comp_run, Function.comp_apply, optionSome_run,
      appP_run, pushNodesP_run, dropP_run, natProgram_run, List.drop_one, List.tail_cons, hw, hy, subP_run, addP_run,
      piecesBeforeP_run, List.length_eq_zero_iff, decide_eq_true_eq]

end Machines

end SymPlGH.Paper.Section14Record
