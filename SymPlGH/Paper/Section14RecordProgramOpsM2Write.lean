module

public import SymPlGH.Paper.Section14RecordProgramOpsM2Parts
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The string of the pieces by machines (Lemma 14.8 on records)

Writing the string of the pieces of the moved interval (`writePieces`) appends, for the piece at place `j`, one node
(a concatenation) or two (a dual and a concatenation), at the length of the program after the earlier pieces. So the
nodes of every piece are read off the pieces before it (`writeFrom_eq`), without a growing program: `writePiecesP`.
The nodes of the pieces (`pieceNodes`) are read the same way (`pieceNodesFrom_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The number of nodes a piece writes after the first: two for a dual, one otherwise. -/
def pieceCost (x : ℕ × Bool) : ℕ := if x.2 then 2 else 1

/-- The nodes written by the pieces before place `j`. -/
def piecesBefore (ps : List (ℕ × Bool)) (j : ℕ) : ℕ := ((ps.take j).map pieceCost).sum

/-- The nodes a piece writes at the program length `L`, the string so far at node `y`. -/
def pieceNodesAt (L y : ℕ) (x : ℕ × Bool) : WordProgram :=
  if x.2 then [.dual x.1, .cat y L] else [.cat y x.1]

/-- The node of the string so far before the piece at place `j`, from a program of length `n` with the string at
`y`. -/
def stringBefore (n y : ℕ) (ps : List (ℕ × Bool)) (j : ℕ) : ℕ :=
  if j = 0 then y else n + piecesBefore ps j - 1

/-- **The nodes written by the pieces**, each read off the pieces before it. -/
def writeNodes (n y : ℕ) (ps : List (ℕ × Bool)) : WordProgram :=
  ((List.range ps.length).zip ps).flatMap fun jx => pieceNodesAt (n + piecesBefore ps jx.1) (stringBefore n y ps jx.1) jx.2

theorem writePiece_eq (w : WordProgram) (y : ℕ) (x : ℕ × Bool) :
    writePiece (w, y) x = (w ++ pieceNodesAt w.length y x, w.length + pieceCost x - 1) := by
  unfold writePiece pieceNodesAt pieceCost
  cases x.2 <;> simp

theorem piecesBefore_succ (x : ℕ × Bool) (ps : List (ℕ × Bool)) (j : ℕ) :
    piecesBefore (x :: ps) (j + 1) = pieceCost x + piecesBefore ps j := by
  simp [piecesBefore]

theorem pieceCost_pos (x : ℕ × Bool) : 1 ≤ pieceCost x := by unfold pieceCost; split_ifs <;> omega

theorem zip_range_succ {α : Type} (x : α) (l : List α) :
    (List.range (l.length + 1)).zip (x :: l) = (0, x) :: ((List.range l.length).zip l).map fun p => (p.1 + 1, p.2) := by
  rw [List.range_succ_eq_map, List.zip_cons_cons, List.zip_map_left]
  rfl

/-- **The pieces written one after another are the nodes read off the pieces before them.** -/
theorem foldl_writePiece_eq : ∀ (ps : List (ℕ × Bool)) (w : WordProgram) (y : ℕ),
    ps.foldl writePiece (w, y) =
      (w ++ writeNodes w.length y ps, if ps = [] then y else w.length + piecesBefore ps ps.length - 1)
  | [], w, y => by simp [writeNodes]
  | x :: ps, w, y => by
      rw [List.foldl_cons, writePiece_eq, foldl_writePiece_eq ps]
      have hc := pieceCost_pos x
      simp only [List.length_append]
      have hlen : (pieceNodesAt w.length y x).length = pieceCost x := by
        unfold pieceNodesAt pieceCost; cases x.2 <;> rfl
      rw [hlen]
      refine Prod.ext ?_ ?_
      · simp only [List.append_assoc]
        congr 1
        unfold writeNodes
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
      · simp only [List.cons_ne_nil, if_false, List.length_cons, piecesBefore_succ]
        split_ifs with h
        · subst h; simp [piecesBefore]
        · omega

/-- **The string of the pieces in closed form.** -/
theorem writePieces_eq (ws : WordProgram) (x : ℕ × Bool) (ps : List (ℕ × Bool)) :
    writePieces ws (x :: ps) = ((firstPiece ws x).1 ++ writeNodes (firstPiece ws x).1.length (firstPiece ws x).2 ps,
      if ps = [] then (firstPiece ws x).2 else (firstPiece ws x).1.length + piecesBefore ps ps.length - 1) := by
  rw [writePieces, foldl_writePiece_eq]

/-- The node of the piece at place `j`, from a program of length `n`. -/
def pieceNodeAt (n : ℕ) (ps : List (ℕ × Bool)) (j : ℕ) (x : ℕ × Bool) : ℕ :=
  if x.2 then n + piecesBefore ps j else x.1

theorem pieceNodesFrom_eq : ∀ (n : ℕ) (ps : List (ℕ × Bool)),
    pieceNodesFrom n ps = ((List.range ps.length).zip ps).map fun jx => pieceNodeAt n ps jx.1 jx.2
  | _, [] => rfl
  | n, x :: ps => by
      rw [List.length_cons, zip_range_succ, List.map_cons, List.map_map]
      unfold pieceNodesFrom
      have hn : ∀ m, m = n + pieceCost x →
          pieceNodesFrom m ps = ((List.range ps.length).zip ps).map
            ((fun jx => pieceNodeAt n (x :: ps) jx.1 jx.2) ∘ fun p => (p.1 + 1, p.2)) := by
        intro m hm
        rw [pieceNodesFrom_eq m ps]
        apply List.map_congr_left
        intro jx _
        simp only [Function.comp_apply, pieceNodeAt, piecesBefore_succ, hm]
        split_ifs <;> omega
      split_ifs with h
      · rw [hn (n + 2) (by simp [pieceCost, h])]; simp [pieceNodeAt, h, piecesBefore]
      · rw [hn (n + 1) (by simp [pieceCost, h])]; simp [pieceNodeAt, h]

/-! ## The machines -/

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run takeP takeP_run enumProgram enumProgram_run
  flatMapWithProgram flatMapWithProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  subP subP_run isNatProgram isNatProgram_run)

theorem mapIdx_pair_eq_zip {α : Type} (l : List α) : l.mapIdx (fun k a => (k, a)) = (List.range l.length).zip l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

section Machines

variable {I : Type} {eI : BitEncoding I}

/-- The pieces as their encoding. -/
abbrev piecesBits : BitEncoding (List (ℕ × Bool)) := listBitEncoding (prodBitEncoding NB BB)

/-- The nodes written by the pieces before a place, by a machine. -/
def piecesBeforeP (ps : Program I (List (ℕ × Bool)) eI piecesBits) (j : Program I ℕ eI NB) : Program I ℕ eI NB :=
  naturalListSum.comp ((mapFramedList (ifProgram (projectSecond NB BB) (natProgram 2) (natProgram 1))).comp (takeP j ps))

@[simp] theorem piecesBeforeP_run (ps : Program I (List (ℕ × Bool)) eI piecesBits) (j : Program I ℕ eI NB) (i : I) :
    (piecesBeforeP ps j).run i = piecesBefore (ps.run i) (j.run i) := by
  simp only [piecesBeforeP, Program.comp_run, Function.comp_apply, naturalListSum_run, mapFramedList_run,
    takeP_run, piecesBefore]
  have hc : (ifProgram (projectSecond NB BB) (natProgram 2) (natProgram 1) : Program (ℕ × Bool) ℕ (prodBitEncoding NB BB) NB).run =
      pieceCost := funext fun x => by
    simp only [ifProgram_run, projectSecond_run, natProgram_run, pieceCost]
  rw [hc]

/-- **The nodes written by the pieces, by a machine.** -/
def writeNodesP (n y : Program I ℕ eI NB) (ps : Program I (List (ℕ × Bool)) eI piecesBits) :
    Program I WordProgram eI programBits :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) eI
  let j : Program _ ℕ e NB := (projectFirst NB _).comp (entProgram _)
  let p : Program _ ℕ e NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (entProgram _))
  let inv : Program _ Bool e BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (entProgram _))
  let L : Program _ ℕ e NB := addP (inProgram n) (piecesBeforeP (inProgram ps) j)
  let yp : Program _ ℕ e NB := ifProgram (isNatProgram j 0) (inProgram y) (subP L (natProgram 1))
  flatMapWithProgram (enumProgram ps) (ifProgram inv (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (dualNodeP p)
    (singleProgram (catNodeQ yp L))) (singleProgram (catNodeQ yp p)))

theorem writeNodesP_run (n y : Program I ℕ eI NB) (ps : Program I (List (ℕ × Bool)) eI piecesBits) (i : I) :
    (writeNodesP n y ps).run i = writeNodes (n.run i) (y.run i) (ps.run i) := by
  simp only [writeNodesP, flatMapWithProgram_run, enumProgram_run, mapIdx_pair_eq_zip, writeNodes]
  apply List.flatMap_congr
  intro jx _
  simp only [ifProgram_run, Program.comp_run, Function.comp_apply, projectSecond_run, projectFirst_run, entProgram_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, dualNodeP_run, singleProgram_run, catNodeQ_run, isNatProgram_run, inProgram_run,
    addP_run, piecesBeforeP_run, subP_run, natProgram_run, pieceNodesAt, stringBefore]
  by_cases h : jx.1 = 0 <;> simp [h]

/-- **The nodes of the pieces, by a machine.** -/
def pieceNodesFromP (n : Program I ℕ eI NB) (ps : Program I (List (ℕ × Bool)) eI piecesBits) :
    Program I (List ℕ) eI LNB :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) eI
  let j : Program _ ℕ e NB := (projectFirst NB _).comp (entProgram _)
  let p : Program _ ℕ e NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (entProgram _))
  let inv : Program _ Bool e BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (entProgram _))
  mapWithProgram (enumProgram ps) (ifProgram inv (addP (inProgram n) (piecesBeforeP (inProgram ps) j)) p)

theorem pieceNodesFromP_run (n : Program I ℕ eI NB) (ps : Program I (List (ℕ × Bool)) eI piecesBits) (i : I) :
    (pieceNodesFromP n ps).run i = pieceNodesFrom (n.run i) (ps.run i) := by
  rw [pieceNodesFrom_eq]
  simp only [pieceNodesFromP, mapWithProgram_run, enumProgram_run, mapIdx_pair_eq_zip]
  apply List.map_congr_left
  intro jx _
  simp [pieceNodeAt]

end Machines

section Write

open SymPlGH.Record.Direct.CoreProg (dropP dropP_run)

variable {I : Type} {eI : BitEncoding I} (ws : Program I WordProgram eI programBits)
  (ps : Program I (List (ℕ × Bool)) eI piecesBits)

/-- The first piece. -/
def firstX : Program I (ℕ × Bool) eI (prodBitEncoding NB BB) := getDP (natProgram 0) ps (0, false)
/-- The program after the first piece. -/
def firstW : Program I WordProgram eI programBits :=
  ifProgram ((projectSecond NB BB).comp (firstX ps)) (appP ws (singleProgram (dualNodeP ((projectFirst NB BB).comp (firstX ps)))))
    ws
/-- The node of the first piece. -/
def firstY : Program I ℕ eI NB :=
  ifProgram ((projectSecond NB BB).comp (firstX ps)) (lengthProgram ws) ((projectFirst NB BB).comp (firstX ps))

theorem firstWY_run (i : I) (x : ℕ × Bool) (l : List (ℕ × Bool)) (h : ps.run i = x :: l) :
    (firstW ws ps).run i = (firstPiece (ws.run i) x).1 ∧ (firstY ws ps).run i = (firstPiece (ws.run i) x).2 := by
  simp only [firstW, firstY, firstX, ifProgram_run, Program.comp_run, Function.comp_apply, getDP_run, natProgram_run, h,
    List.getD_cons_zero, projectSecond_run, projectFirst_run, appP_run, singleProgram_run, dualNodeP_run, lengthProgram_run,
    firstPiece]
  cases x.2 <;> simp

/-- **The program with the string of the pieces, and its node** (`m2Write`), by a machine. -/
def m2WriteP : Program I (WordProgram × ℕ) eI (prodBitEncoding programBits NB) :=
  let rest := dropP (natProgram 1) ps
  ifProgram (isNatProgram (lengthProgram ps) 0) (ws.fanout (natProgram 0))
    ((appP (firstW ws ps) (writeNodesP (lengthProgram (firstW ws ps)) (firstY ws ps) rest)).fanout
      (ifProgram (isNatProgram (lengthProgram rest) 0) (firstY ws ps)
        (subP (addP (lengthProgram (firstW ws ps)) (piecesBeforeP rest (lengthProgram rest))) (natProgram 1))))

theorem m2WriteP_run (i : I) : (m2WriteP ws ps).run i = m2Write (ws.run i) (ps.run i) := by
  unfold m2Write
  rcases h : ps.run i with _ | ⟨x, l⟩
  · simp [m2WriteP, h]
  · obtain ⟨hw, hy⟩ := firstWY_run ws ps i x l h
    rw [if_neg (List.cons_ne_nil _ _), writePieces_eq]
    simp only [m2WriteP, ifProgram_run, isNatProgram_run, lengthProgram_run, h, List.length_cons, Nat.add_one_ne_zero, decide_false,
      Bool.false_eq_true, if_false, Program.fanout_run, appP_run, writeNodesP_run, dropP_run, natProgram_run, List.drop_one,
      List.tail_cons, hw, hy, subP_run, addP_run, piecesBeforeP_run, List.length_eq_zero_iff, decide_eq_true_eq]

/-- **The nodes of the pieces** (`pieceNodes`), by a machine. -/
def pieceNodesP : Program I (List ℕ) eI LNB :=
  ifProgram (isNatProgram (lengthProgram ps) 0) (constant _ LNB [])
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (firstY ws ps)
      (pieceNodesFromP (lengthProgram (firstW ws ps)) (dropP (natProgram 1) ps)))

theorem pieceNodesP_run (i : I) : (pieceNodesP ws ps).run i = pieceNodes (ws.run i) (ps.run i) := by
  rcases h : ps.run i with _ | ⟨x, l⟩
  · simp [pieceNodesP, h, pieceNodes]
  · obtain ⟨hw, hy⟩ := firstWY_run ws ps i x l h
    simp only [pieceNodesP, ifProgram_run, isNatProgram_run, lengthProgram_run, h, List.length_cons, Nat.add_one_ne_zero,
      decide_false, Bool.false_eq_true, if_false, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, hy,
      pieceNodesFromP_run, hw, dropP_run, natProgram_run, List.drop_one, List.tail_cons, pieceNodes]

end Write

end SymPlGH.Paper.Section14Record
