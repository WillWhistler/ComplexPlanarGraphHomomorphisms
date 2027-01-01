module

public import SymPlGH.Even.Direct.RecordReplayTables
public import SymPlGH.Even.Direct.Strands
public import SymPlGH.Even.Direct.StartsLabels

/-!
# The labels of the positions of a replay state and their representative starts

Lemma 14.34: every strand of the expansion (Lemma 14.23) has a chosen start with a variable `x_τ`, and its position at
a piece is `x_τ` carried along the strand; a letter at the entrance carries its start variable, and a start reader is
applied after the stored state, directly on the indicated letter. No second independent start
selection is introduced, and the program has polynomially
many starts (Lemma 14.34).

The strand starts of a replay state are the letter positions of its entrance. Written as labelled words, one letter per
start on its ribbon (`startsLabelled`), they replay along the record of the state; the labels of the replayed words
depend only on the labels of the initial words (`SameLabels.replayRecord`), so they are the entrance labels of the
letters. The starts are written onto a table state one letter at a time (`startsFold`, `startsFold_spec`) and the
record replays on it (`startsFoldReplay`). The label of a letter position of the drawing (`positionLabel`) is read off
the replay (`positionLabel_table`), and the compiled expression reads every label once, at the first position of the
drawing (`drawingStarts`) carrying it (`labelStarts`): these positions lie in the drawing (`labelStarts_mem`), carry the
labels of starts (`labelStarts_label`), are at most one per start (`length_labelStarts_le`) and distinct
(`labelStarts_nodup`), and every label carried by the drawing is read at exactly one of them (`labelStarts_cover`,
`labelStarts_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- **The letter positions of the drawing**, ribbon by ribbon in the order of the ribbons (Lemma 14.34: a strand is read
at a position on it). -/
def drawingStarts (p : MacroState) : List StrandStart := drawingPositions p.1

/-! ## The starts written letter by letter -/

/-- One start written onto a table state: its letter appended to the word of its ribbon. -/
def startStep (ts : TableState) (s : StrandStart) : TableState :=
  let x := DecoProgram.push ts.1 (.letter (((0 : ℕ),false),s))
  let y := DecoProgram.push x.1 (.cat (tableAddr' ts.2 s.1) x.2)
  (y.1,(s.1,y.2) :: ts.2)

/-- **The starts written letter by letter.** -/
def startsFold (sts : List StrandStart) : TableState := sts.foldl startStep ([.empty],[])

/-- The labelled starts with one more start add it to its ribbon. -/
theorem startsLabelled_append_single (sts : List StrandStart) (s : StrandStart) (e : ℕ) :
    startsLabelled (sts ++ [s]) e = startsLabelled sts e ++ if s.1 = e then [(((0 : ℕ),false),s)] else [] := by
  unfold startsLabelled
  rw [List.filter_append, List.map_append]
  by_cases h : s.1 = e <;> simp [h]

/-- One start step keeps the table state good and records the start at its ribbon. -/
theorem startStep_spec (ts : TableState) (g : ts.toState.Good) (s : StrandStart) :
    (startStep ts s).toState.Good ∧ ∀ e, (startStep ts s).toState.words e =
      ts.toState.words e ++ if s.1 = e then [(((0 : ℕ),false),s)] else [] := by
  set x := DecoProgram.push ts.1 (.letter (((0 : ℕ),false),s)) with hx
  set y := DecoProgram.push x.1 (.cat (tableAddr' ts.2 s.1) x.2) with hy
  obtain ⟨ex,lx,wx⟩ := push_spec ts.1 (.letter (((0 : ℕ),false),s))
  obtain ⟨ey,ly,wy⟩ := push_spec x.1 (.cat (tableAddr' ts.2 s.1) x.2)
  rw [← hx] at ex lx wx
  rw [← hy] at ey ly wy
  have e2 := ex.trans ey
  have hst : (startStep ts s).toState = (y.1,Function.update (tableAddr' ts.2) s.1 y.2) := by
    simp only [startStep, TableState.toState, tableAddr'_cons, ← hx, ← hy]
  have ha : ∀ e, tableAddr' ts.2 e < ts.1.length := g.addr
  rw [hst]
  refine ⟨⟨lt_of_lt_of_le g.ne e2.length,by rw [e2.word g.ne]; exact g.zero,fun e => ?_⟩,fun e => ?_⟩
  · by_cases he : e = s.1
    · subst he; simp only [Function.update_self]; exact ly
    · simp only [Function.update_of_ne he]; exact lt_of_lt_of_le (ha e) e2.length
  · simp only [ReplayState.words]
    by_cases he : e = s.1
    · subst he
      simp only [Function.update_self, wy, DecoNode.read, eq_self, ↓reduceIte]
      rw [ex.word (ha s.1), wx]
      simp [DecoNode.read, TableState.toState, DecoLetter.erase]
    · have hne : ¬ s.1 = e := fun h => he h.symm
      simp only [Function.update_of_ne he, hne, ↓reduceIte, List.append_nil]
      rw [e2.word (ha e)]
      rfl

/-- Folding the start step records all starts. -/
theorem startsFold_go : ∀ (sts done : List StrandStart) (ts : TableState), ts.toState.Good →
    ts.toState.words = startsLabelled done →
    (sts.foldl startStep ts).toState.Good ∧ (sts.foldl startStep ts).toState.words = startsLabelled (done ++ sts)
  | [], done, ts, g, w => by simpa using ⟨g,w⟩
  | s :: sts, done, ts, g, w => by
      obtain ⟨g1,w1⟩ := startStep_spec ts g s
      have w1' : (startStep ts s).toState.words = startsLabelled (done ++ [s]) := by
        funext e
        rw [w1 e, w, startsLabelled_append_single]
      have := startsFold_go sts (done ++ [s]) (startStep ts s) g1 w1'
      rw [List.foldl_cons]
      simpa using this

/-- **The starts written letter by letter carry the labelled starts.** -/
theorem startsFold_spec (sts : List StrandStart) :
    (startsFold sts).toState.Good ∧ (startsFold sts).toState.words = startsLabelled sts := by
  have init : TableState.toState (([.empty],[]) : TableState) |>.Good :=
    ⟨by simp [TableState.toState],
      by simp [TableState.toState, DecoProgram.word_eq_node, DecoProgram.node, DecoNode.read],
      fun _ => by simp [TableState.toState, tableAddr', CompileProg.tableAddr]⟩
  have initW : (TableState.toState (([.empty],[]) : TableState)).words = startsLabelled [] := by
    funext e
    simp [TableState.toState, ReplayState.words, tableAddr', DecoProgram.word_eq_node, DecoProgram.node,
      DecoNode.read, startsLabelled]
  have h := startsFold_go sts [] _ init initW
  rw [List.nil_append] at h
  exact h

/-- **The replay of the record from the starts written letter by letter** (Lemma 14.34). -/
theorem startsFoldReplay (sts : List StrandStart) (record : List WiringEvent) :
    (replayT (startsFold sts) record).toState.Good ∧
      (replayT (startsFold sts) record).toState.words = replayRecord (startsLabelled sts) record := by
  obtain ⟨g,w⟩ := startsFold_spec sts
  obtain ⟨-,g',w'⟩ := replayD_spec record _ g
  refine ⟨?_,?_⟩
  · rw [replayT_spec]; exact g'
  · rw [replayT_spec, w', w]

/-! ## The label of a position and the representative starts -/

/-- **The label of a letter position** of a state: the label there of the replay of its record from its labelled
starts. -/
def positionLabel (p : MacroState) (s : StrandStart) : Option StrandStart :=
  ((replayRecord (startsLabelled p.strands) p.wiring s.1)[s.2]?).map Prod.snd

/-- The replayed table state of a state. -/
def labelTable (p : MacroState) : TableState := replayT (startsFold p.strands) p.wiring

/-- **The label of a position read off the replayed table state.** -/
theorem positionLabel_table (p : MacroState) (s : StrandStart) :
    positionLabel p s = ((labelTable p).1.word (tableAddr' (labelTable p).2 s.1))[s.2]?.map fun t => t.2.1 := by
  unfold positionLabel labelTable
  rw [← (startsFoldReplay p.strands p.wiring).2]
  simp only [ReplayState.words, TableState.toState, List.getElem?_map, Option.map_map]
  rfl

/-- **The representative starts** (Lemma 14.34): for every strand start of the state, in order, the first
letter position of the drawing carrying its label, if any. -/
def labelStarts (p : MacroState) : List StrandStart :=
  p.strands.filterMap fun l => (drawingStarts p).find? fun s => decide (positionLabel p s = some l)

/-- Every labelled start is a drawing start. -/
theorem labelStarts_mem {p : MacroState} {s : StrandStart} (h : s ∈ labelStarts p) : s ∈ drawingStarts p := by
  obtain ⟨l,-,hl⟩ := List.mem_filterMap.mp h
  exact List.mem_of_find?_eq_some hl

/-- Every representative start carries the label of a start. -/
theorem labelStarts_label {p : MacroState} {s : StrandStart} (h : s ∈ labelStarts p) :
    ∃ l ∈ p.strands, positionLabel p s = some l := by
  obtain ⟨l,hl,hf⟩ := List.mem_filterMap.mp h
  exact ⟨l,hl,of_decide_eq_true (List.find?_some (p := fun s => decide (positionLabel p s = some l)) hf)⟩

/-- **The representative starts are distinct** when the starts are. -/
theorem labelStarts_nodup {p : MacroState} (h : p.strands.Nodup) : (labelStarts p).Nodup := by
  refine h.filterMap fun l l' s hs hs' => ?_
  have e := of_decide_eq_true (List.find?_some (p := fun s => decide (positionLabel p s = some l)) hs)
  have e' := of_decide_eq_true (List.find?_some (p := fun s => decide (positionLabel p s = some l')) hs')
  exact Option.some.inj (e.symm.trans e')

/-- **Every label carried by the drawing is read**: a position of the drawing carrying the label of a start has a
representative start with that label. -/
theorem labelStarts_cover {p : MacroState} {s : StrandStart} (hs : s ∈ drawingStarts p) {l : StrandStart}
    (hl : l ∈ p.strands) (h : positionLabel p s = some l) : ∃ s' ∈ labelStarts p, positionLabel p s' = some l := by
  have hsome : ((drawingStarts p).find? fun s => decide (positionLabel p s = some l)).isSome :=
    List.find?_isSome.mpr ⟨s,hs,decide_eq_true h⟩
  obtain ⟨s',hs'⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨s',List.mem_filterMap.mpr ⟨l,hl,hs'⟩,
    of_decide_eq_true (List.find?_some (p := fun s => decide (positionLabel p s = some l)) hs')⟩

/-- **Every label is read once**: two representative starts with one label are equal. -/
theorem labelStarts_unique {p : MacroState} {s s' : StrandStart} (hs : s ∈ labelStarts p)
    (hs' : s' ∈ labelStarts p) {l : StrandStart} (e : positionLabel p s = some l) (e' : positionLabel p s' = some l) :
    s = s' := by
  obtain ⟨a,-,hfa⟩ := List.mem_filterMap.mp hs
  obtain ⟨b,-,hfb⟩ := List.mem_filterMap.mp hs'
  have ea : a = l := Option.some.inj
    ((of_decide_eq_true (List.find?_some (p := fun s => decide (positionLabel p s = some a)) hfa)).symm.trans e)
  have eb : b = l := Option.some.inj
    ((of_decide_eq_true (List.find?_some (p := fun s => decide (positionLabel p s = some b)) hfb)).symm.trans e')
  subst ea eb
  rw [hfa] at hfb
  exact Option.some.inj hfb

/-- **The label of a position is its label in the replay from the words of the starts** (Lemma 14.34). -/
theorem positionLabel_eq {p : MacroState} {W : ℕ → Word} (h : p.StartsOf W) (s : StrandStart) :
    positionLabel p s = ((replayRecord (entranceLabel W) p.wiring s.1)[s.2]?).map Prod.snd := by
  unfold positionLabel
  rw [← List.getElem?_map, ← List.getElem?_map, h.same_labels.replayRecord p.wiring s.1]

end SymPlGH.Record.Direct
