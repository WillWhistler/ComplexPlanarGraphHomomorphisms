module

public import SymPlGH.Even.Direct.LabelStarts
public import SymPlGH.Even.Direct.Even.EvenRouteCompile
public import SymPlGH.Even.Direct.Compile.CompileProgramCutsIter
public import SymPlGH.Even.Direct.Compile.CompileProgramDrawing

/-!
# The representative starts by passes over the replay

See Section 33. The representative starts of a state
(`labelStarts`) are read without expanding a word. On the replayed table state of the state (`labelTable`), one pass
over the program gives, for a label, the length of the word of every node and the first index of the label in it and in
its reverse (`labsOf`, `labsOf_getD`); one pass over the drawing gives the lengths of its words (`lensOf`). The
representative start of a label lies on the first ribbon of the drawing whose replayed word carries the label inside
the drawing word, at the first index of the label (`labelStarts_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Record.Direct.CompileProg

/-! ## The pass of labels -/

/-- The length of a decorated word, the first index of a label in it and in its reverse (the length when absent). -/
def labSumm (l : StrandStart) (w : DecoWord) : ℕ × ℕ × ℕ :=
  (w.length,w.findIdx (fun t => t.2.1 == l),w.reverse.findIdx (fun t => t.2.1 == l))

/-- The label summary of the empty word is zero. -/
@[simp] theorem labSumm_nil (l : StrandStart) : labSumm l [] = (0,0,0) := rfl

/-- The summary of the expansion of a node from the summaries of its references. -/
def labRead (l : StrandStart) (g : ℕ → ℕ × ℕ × ℕ) : DecoNode → ℕ × ℕ × ℕ
  | .empty => (0,0,0)
  | .letter x => if x.2 = l then (1,0,0) else (1,1,1)
  | .cat a b => ((g a).1 + (g b).1,if (g a).2.1 < (g a).1 then (g a).2.1 else (g a).1 + (g b).2.1,
      if (g b).2.2 < (g b).1 then (g b).2.2 else (g b).1 + (g a).2.2)
  | .dual j => ((g j).1,(g j).2.2,(g j).2.1)
  | .deco _ j => g j

/-- Reading a node on label summaries gives the summary of the read word. -/
theorem labRead_read (l : StrandStart) (w : ℕ → DecoWord) (n : DecoNode) :
    labRead l (fun j => labSumm l (w j)) n = labSumm l (n.read w) := by
  cases n with
  | empty => rfl
  | letter x =>
      simp only [labRead, labSumm, DecoNode.read, List.length_singleton, List.reverse_singleton,
        List.findIdx_cons, List.findIdx_nil]
      by_cases h : x.2 = l <;> simp [h]
  | cat a b =>
      simp only [labRead, labSumm, DecoNode.read, List.length_append, List.reverse_append, List.findIdx_append,
        List.length_reverse]
      rw [Nat.add_comm (List.findIdx (fun t => t.2.1 == l) (w b)) (List.length (w a)),
        Nat.add_comm (List.findIdx (fun t => t.2.1 == l) (List.reverse (w a))) (List.length (w b))]
      rfl
  | dual j =>
      have hd : ((fun t : DecoLetter => t.2.1 == l) ∘ DecoLetter.dual) = fun t => t.2.1 == l := by
        funext t; rfl
      simp only [labRead, labSumm, DecoNode.read, List.length_map, List.length_reverse]
      rw [List.findIdx_map, hd, ← List.map_reverse, List.reverse_reverse, List.findIdx_map, hd]
  | deco h j =>
      have hd : ((fun t : DecoLetter => t.2.1 == l) ∘ DecoLetter.decorate h) = fun t => t.2.1 == l := by
        funext t; rfl
      simp only [labRead, labSumm, DecoNode.read, List.length_map]
      rw [List.findIdx_map, hd, ← List.map_reverse, List.findIdx_map, hd]

/-- One step of the pass of labels. -/
def labStep (l : StrandStart) (acc : List (ℕ × ℕ × ℕ)) (n : DecoNode) : List (ℕ × ℕ × ℕ) :=
  acc ++ [labRead l (fun j => acc.getD j (0,0,0)) n]

/-- **The pass of labels**: for every node, the length of its expansion and the first index of the label in it and in
its reverse. -/
def labsOf (l : StrandStart) (ps : DecoProgram) : List (ℕ × ℕ × ℕ) := ps.foldl (labStep l) []

/-- The summary at an index is the summary of the word there. -/
theorem getD_map_labSumm (l : StrandStart) (L : List DecoWord) (i : ℕ) :
    (L.map (labSumm l)).getD i (0,0,0) = labSumm l (L.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> rfl

/-- Folding the label step computes the summaries of the words of the program. -/
theorem labs_foldl (l : StrandStart) : ∀ (ps : DecoProgram) (acc : List DecoWord),
    ps.foldl (labStep l) (acc.map (labSumm l)) = (DecoProgram.wordsFrom acc ps).map (labSumm l)
  | [], _ => rfl
  | n :: ps, acc => by
    rw [List.foldl_cons, DecoProgram.wordsFrom, ← labs_foldl l ps]
    congr 1
    simp only [labStep, List.map_append, List.map_cons, List.map_nil]
    congr 2
    rw [← labRead_read]
    congr 1
    funext j
    exact getD_map_labSumm l acc j

/-- **The pass of labels reads the summary of every node.** -/
theorem labsOf_getD (l : StrandStart) (ps : DecoProgram) (i : ℕ) :
    (labsOf l ps).getD i (0,0,0) = labSumm l (ps.word i) := by
  have h := labs_foldl l ps []
  simp only [List.map_nil] at h
  unfold labsOf DecoProgram.word
  rw [h, getD_map_labSumm]

/-! ## The representative starts by the passes -/

/-- The test of a ribbon for a label: the first index of the label in its replayed word lies in that word and in the
drawing word (`labs` the pass of labels of the replayed program, `tbl` its address table, `dl` the lengths of the
drawing program, `dtab` its address table). -/
def ribbonHit (labs : List (ℕ × ℕ × ℕ)) (tbl : List (ℕ × ℕ)) (dl : List ℕ) (dtab : List (ℕ × ℕ)) (e : ℕ) : Bool :=
  decide ((labs.getD (tableAddr' tbl e) (0,0,0)).2.1 < (labs.getD (tableAddr' tbl e) (0,0,0)).1 ∧
    (labs.getD (tableAddr' tbl e) (0,0,0)).2.1 < dl.getD (tableAddr dtab e) 0)

/-- The start of a label on a ribbon: the first index of the label in the replayed word of the ribbon. -/
def ribbonStart (labs : List (ℕ × ℕ × ℕ)) (tbl : List (ℕ × ℕ)) (e : ℕ) : StrandStart :=
  (e,(labs.getD (tableAddr' tbl e) (0,0,0)).2.1)

/-- The first index in a range carrying a letter with a property is the first index of the property in the word, when
it lies in the word and in the range. -/
theorem find?_range_any {α : Type} (w : List α) (P : α → Bool) (N : ℕ) :
    (List.range N).find? (fun j => (w[j]?).any P) =
      if w.findIdx P < w.length ∧ w.findIdx P < N then some (w.findIdx P) else none := by
  split_ifs with h
  · rw [List.find?_range_eq_some]
    refine ⟨?_,List.mem_range.mpr h.2,fun j hj => ?_⟩
    · show (w[w.findIdx P]?).any P = true
      rw [List.getElem?_eq_getElem h.1]
      exact List.findIdx_getElem (w := h.1)
    · show (!(w[j]?).any P) = true
      rw [List.getElem?_eq_getElem (by omega)]
      simpa using List.not_of_lt_findIdx hj
  · rw [List.find?_range_eq_none]
    intro j hj
    show (!(w[j]?).any P) = true
    by_cases hjw : j < w.length
    · rw [List.getElem?_eq_getElem hjw]
      have hlt : j < w.findIdx P := by
        by_contra hc
        have := List.findIdx_le_length (p := P) (xs := w)
        omega
      simpa using List.not_of_lt_findIdx hlt
    · rw [List.getElem?_eq_none (by omega)]
      rfl

/-- Finding a conditional value is mapping the found entry. -/
theorem findSome?_ite {α β : Type} (P : α → Bool) (f : α → β) : ∀ l : List α,
    l.findSome? (fun a => if P a then some (f a) else none) = (l.find? P).map f
  | [] => rfl
  | a :: l => by
    by_cases h : P a
    · simp [h]
    · simp [h, findSome?_ite P f l]

/-- Deciding whether a mapped option is `some l` is testing its entry. -/
theorem decide_map_eq_some {α : Type} (o : Option α) (f : α → StrandStart) (l : StrandStart) :
    decide (o.map f = some l) = o.any fun t => f t == l := by
  rcases o with _ | t
  · rfl
  · show decide (some (f t) = some l) = (f t == l)
    by_cases h : f t = l
    · rw [h]; simp
    · have hb : (f t == l) = false := by
        cases hb : (f t == l)
        · rfl
        · exact absurd (beq_iff_eq.mp hb) h
      rw [hb]
      simp [h]

/-- **The representative starts by the passes** (Lemma 14.34): the representative start of a label is at the
first ribbon of the drawing whose replayed word carries the label inside the drawing word, at the first index of the
label. -/
theorem labelStarts_eq (p : MacroState) :
    labelStarts p = p.strands.filterMap fun l =>
      ((p.1.2.1.map Prod.fst).find? (ribbonHit (labsOf l (labelTable p).1) (labelTable p).2
        (lensOf (drawingProg p)) (drawingAddrTable p))).map (ribbonStart (labsOf l (labelTable p).1)
            (labelTable p).2) := by
  unfold labelStarts drawingStarts drawingPositions
  congr 1
  funext l
  rw [List.find?_flatMap, ← findSome?_ite]
  congr 1
  funext e
  rw [List.find?_map]
  have hN : (lensOf (drawingProg p)).getD (tableAddr (drawingAddrTable p) e) 0 = (macroWord p.1 e).length := by
    rw [lensOf_getD, tableAddr_drawingAddrTable]
    have h := (drawingProg_spec p e).2
    unfold drawingAddr at h
    unfold DecoProgram.len
    rw [← h, ← word_eraseDecorated, List.length_map]
  have hlab : ∀ j, decide (positionLabel p ((e,j) : StrandStart) = some l) =
      (((labelTable p).1.word (tableAddr' (labelTable p).2 e))[j]?).any fun t => t.2.1 == l := by
    intro j
    rw [positionLabel_table, decide_map_eq_some]
  have hfun : ((fun s : StrandStart => decide (positionLabel p s = some l)) ∘ fun j => ((e,j) : StrandStart)) =
      fun j => (((labelTable p).1.word (tableAddr' (labelTable p).2 e))[j]?).any fun t => t.2.1 == l := by
    funext j
    exact hlab j
  rw [hfun, find?_range_any]
  unfold ribbonHit ribbonStart
  rw [labsOf_getD, hN]
  simp only [labSumm]
  by_cases hAB : ((labelTable p).1.word (tableAddr' (labelTable p).2 e)).findIdx (fun t => t.2.1 == l) <
      ((labelTable p).1.word (tableAddr' (labelTable p).2 e)).length ∧
      ((labelTable p).1.word (tableAddr' (labelTable p).2 e)).findIdx (fun t => t.2.1 == l) < (macroWord p.1 e).length
  · simp only [hAB, and_self, ↓reduceIte, decide_true, Option.map_some]
  · simp only [hAB, ↓reduceIte, decide_false, Option.map_none, Bool.false_eq_true]

end SymPlGH.Record.Direct
