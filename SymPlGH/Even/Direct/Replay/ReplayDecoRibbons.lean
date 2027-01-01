module

public import SymPlGH.Even.Direct.LabelStarts
public import SymPlGH.Even.Direct.SegmentReplay
public import SymPlGH.Even.Direct.Leaf.LeafWords
public import SymPlGH.Even.Direct.NodeRunFlow

/-!
# The start letters and the ribbons of the decorated replay

Lemma 14.34 (in its proof, the forward calculation. The history is replayed from the entrance
with the saved lists: a letter at the entrance carries its start variable, a turn takes the genuine dual, a join
concatenates and a split cuts; each stored word has an immutable address; every strand of the expansion has a
chosen start).

The replay of the starts of a state (`labelTable`) writes one dummy letter per start, labelled by the start, and replays
the record on it: the orientation of a replayed dummy letter is the parity of the turns since its start. Read through
letters `f` of the starts (`startLetterAt`), the replay of the starts is the replay of the starts written with the
letters `f` (`replayRecord_startsLabelledBy`). The letter of a start (`startLetter`) is read off the drawing at the
first position carrying its label, the parity of the turns there undone. When the starts are the positions of words `W`
and
the replay from `W` reproduces the drawing, the letter of every start carried by the drawing is its letter in `W`
(`startLetter_eq`), so on the ribbons of the drawing the replay of the starts read through their letters is the replay
from `W` (`replay_startLetter`): the forward replay is a function of the state.

The decorated replay program of a state (`realProgram`) is the program of the replay of the starts with every letter
node carrying the letter of its start; its expansions are those of the replay of the starts read through their letters
(`word_realProgram`). Its only letter nodes are the letters of the starts, the replay writing concatenations, duals and
the empty word. Every ribbon of the drawing has its own address, a node reading the word of the ribbon in the replay
(`ribbonWrappers`, `wrapperAddr`). The segments of a word (`occSegs`) are its leaf occurrences, one letter each, with
the orientation in which the letter is read and the direction of its strand, forward exactly when the letter is read in
its own orientation: every strand starts at the `false` end of the ribbon of its start. In a plain program the
decorated word of a node is the concatenation of the decorated words of its segments (`segDecoWord_occSegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The letters of the starts -/

/-- **The starts with their letters**: at every ribbon, the letter `f s` of every start `s` on it, in the order of the
starts, labelled by the start. -/
def startsLabelledBy (f : StrandStart → Letter) (sts : List StrandStart) : ℕ → LabelledWord :=
  fun e => (sts.filter fun s => s.1 = e).map fun s => (f s, s)

/-- **A replayed letter of the starts read through the letters `f`**: the letter `f s` of its label `s`, dualized when
the orientation of the dummy letter records an odd number of turns. -/
def startLetterAt (f : StrandStart → Letter) (t : Letter × StrandStart) : Letter × StrandStart :=
  (if t.1.2 then Letter.dual (f t.2) else f t.2, t.2)

/-- The start letter of a dual letter is the dual start letter. -/
theorem startLetterAt_dual (f : StrandStart → Letter) (t : Letter × StrandStart) :
    startLetterAt f (dualLabelled t) = dualLabelled (startLetterAt f t) := by
  obtain ⟨⟨x, b⟩, s⟩ := t
  cases b <;> simp [startLetterAt, dualLabelled, Letter.dual]

/-- The starts labelled by `f` are the starts labelled with their start letters. -/
theorem startsLabelledBy_eq (f : StrandStart → Letter) (sts : List StrandStart) :
    startsLabelledBy f sts = fun e => (startsLabelled sts e).map (startLetterAt f) := by
  funext e
  simp [startsLabelledBy, startsLabelled, startLetterAt, Function.comp_def]

/-- **The replay of the starts written with their letters is the replay of the starts read through their letters**
(Lemma 14.34: a turn takes the genuine dual of every letter). -/
theorem replayRecord_startsLabelledBy (f : StrandStart → Letter) (sts : List StrandStart)
    (record : List WiringEvent) :
    replayRecord (startsLabelledBy f sts) record =
      fun e => (replayRecord (startsLabelled sts) record e).map (startLetterAt f) := by
  rw [startsLabelledBy_eq, replayRecord_eq_replayG, replayRecord_eq_replayG]
  exact replayG_map (startLetterAt f) (dualA := dualLabelled) (passA := id) (dualB := dualLabelled) (passB := id)
    (startLetterAt_dual f) (fun _ => rfl) _ record

/-- The letter of the words `W` at a start. -/
def wordLetter (W : ℕ → Word) (s : StrandStart) : Letter := ((W s.1)[s.2]?).getD (0, false)

/-- **The entrance labels are the starts with their letters** when the starts are the positions of the words. -/
theorem entranceLabel_eq_startsLabelledBy {m : MacroState} {W : ℕ → Word} (h : m.StartsOf W) :
    entranceLabel W = startsLabelledBy (wordLetter W) m.strands := by
  funext e
  have hl : (entranceLabel W e).map Prod.snd = m.strands.filter fun s => s.1 = e := by
    rw [← h e]
    simp [startsLabelled, Function.comp_def]
  have hfix : (entranceLabel W e).map (fun t => (wordLetter W t.2, t.2)) = entranceLabel W e := by
    unfold entranceLabel
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp [wordLetter]
  rw [← hfix, show (entranceLabel W e).map (fun t => (wordLetter W t.2, t.2)) =
    ((entranceLabel W e).map Prod.snd).map (fun s => (wordLetter W s, s)) by rw [List.map_map]; rfl, hl]
  rfl

/-- **The replay from the entrance words is the replay of the starts read through the entrance letters.** -/
theorem replayRecord_entranceLabel {m : MacroState} {W : ℕ → Word} (h : m.StartsOf W) :
    replayRecord (entranceLabel W) m.wiring =
      fun e => (replayRecord (startsLabelled m.strands) m.wiring e).map (startLetterAt (wordLetter W)) := by
  rw [entranceLabel_eq_startsLabelledBy h, replayRecord_startsLabelledBy]

/-- The parity of the turns at a position: the orientation of the replayed dummy letter of the starts there. -/
def turnParity (p : MacroState) (r : StrandStart) : Bool :=
  (((replayRecord (startsLabelled p.strands) p.wiring r.1)[r.2]?).map fun t => t.1.2).getD false

/-- The first position of the drawing carrying the label `s`: the representative start of `s` (`labelStarts`). -/
def labelPos (p : MacroState) (s : StrandStart) : Option StrandStart :=
  (drawingStarts p).find? fun r => decide (positionLabel p r = some s)

/-- **The letter of a start** (Lemma 14.34): the letter of the
drawing at the first position carrying its label, the parity of the turns there undone. -/
def startLetter (p : MacroState) (s : StrandStart) : Letter :=
  match labelPos p s with
  | none => (0, false)
  | some r =>
      if turnParity p r then Letter.dual (((macroWord p.1 r.1)[r.2]?).getD (0, false))
      else ((macroWord p.1 r.1)[r.2]?).getD (0, false)

/-- A position is a drawing position exactly when its ribbon is named and its index is in range. -/
theorem mem_drawingPositions_iff {d : Macro} {r : ℕ × ℕ} :
    r ∈ drawingPositions d ↔ r.1 ∈ d.2.1.map Prod.fst ∧ r.2 < (macroWord d r.1).length := by
  constructor
  · intro h
    obtain ⟨e, he, hr⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    exact ⟨he, List.mem_range.mp hj⟩
  · rintro ⟨he, hj⟩
    exact mem_drawingPositions he hj

/-- **The letter of a start read on the drawing is its entrance letter** (Lemma 14.34): when the
starts are the positions
of the words `W` and the replay from `W` reproduces the ribbons of the drawing. -/
theorem startLetter_eq {p : MacroState} {W : ℕ → Word} (h : p.StartsOf W)
    (hist : ∀ e ∈ p.1.2.1.map Prod.fst, (replayRecord (entranceLabel W) p.wiring e).map Prod.fst = macroWord p.1 e)
    {s r : StrandStart} (hr : labelPos p s = some r) : startLetter p s = wordLetter W s := by
  have hmem : r ∈ drawingStarts p := List.mem_of_find?_eq_some hr
  have hlab : positionLabel p r = some s :=
    of_decide_eq_true (List.find?_some (p := fun r => decide (positionLabel p r = some s)) hr)
  obtain ⟨he, -⟩ := mem_drawingPositions_iff.mp hmem
  unfold positionLabel at hlab
  obtain ⟨t, ht, rfl⟩ : ∃ t, (replayRecord (startsLabelled p.strands) p.wiring r.1)[r.2]? = some t ∧ t.2 = s := by
    cases hx : (replayRecord (startsLabelled p.strands) p.wiring r.1)[r.2]? with
    | none => rw [hx] at hlab; simp at hlab
    | some t => rw [hx] at hlab; exact ⟨t, rfl, Option.some.inj hlab⟩
  have hpar : turnParity p r = t.1.2 := by simp [turnParity, ht]
  have hw : (macroWord p.1 r.1)[r.2]? = some (startLetterAt (wordLetter W) t).1 := by
    rw [← hist r.1 he, replayRecord_entranceLabel h]
    simp [ht]
  simp only [startLetter, hr, hpar, hw, Option.getD_some]
  obtain ⟨⟨x, b⟩, s'⟩ := t
  cases b <;> simp [startLetterAt, Letter.dual]

/-- **On the ribbons of the drawing the replay of the starts read through their letters is the replay from the
entrance words** (Lemma 14.34): the forward replay is a function of the state. -/
theorem replay_startLetter {p : MacroState} {W : ℕ → Word} (h : p.StartsOf W)
    (hist : ∀ e ∈ p.1.2.1.map Prod.fst, (replayRecord (entranceLabel W) p.wiring e).map Prod.fst = macroWord p.1 e)
    {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) :
    (replayRecord (startsLabelled p.strands) p.wiring e).map (startLetterAt (startLetter p)) =
      replayRecord (entranceLabel W) p.wiring e := by
  have hlen : (replayRecord (startsLabelled p.strands) p.wiring e).length = (macroWord p.1 e).length := by
    rw [← hist e he, replayRecord_entranceLabel h]
    simp
  rw [replayRecord_entranceLabel h]
  dsimp only
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨j, hj, htj⟩ := List.getElem_of_mem ht
  have hpos : (e, j) ∈ drawingStarts p := mem_drawingPositions he (by rw [← hlen]; exact hj)
  have hlab : positionLabel p (e, j) = some t.2 := by
    simp [positionLabel, List.getElem?_eq_getElem hj, htj]
  obtain ⟨r, hr⟩ : ∃ r, labelPos p t.2 = some r := by
    have hs : ((drawingStarts p).find? fun r => decide (positionLabel p r = some t.2)).isSome :=
      List.find?_isSome.mpr ⟨(e, j), hpos, decide_eq_true hlab⟩
    exact Option.isSome_iff_exists.mp hs
  simp [startLetterAt, startLetter_eq h hist hr]

/-! ## The decorated replay program -/

/-- A letter node read through `φ`, the other nodes unchanged. -/
def DecoNode.mapLetter (φ : Letter × StrandStart → Letter × StrandStart) : DecoNode → DecoNode
  | .empty => .empty
  | .letter t => .letter (φ t)
  | .cat l r => .cat l r
  | .dual j => .dual j
  | .deco g j => .deco g j

/-- A decorated letter read through `φ` on its labelled letter, its decorations kept. -/
def DecoLetter.mapLabelled (φ : Letter × StrandStart → Letter × StrandStart) (t : DecoLetter) : DecoLetter :=
  ((φ t.erase).1, (φ t.erase).2, t.2.2)

/-- The node of a letter-mapped program is the letter-mapped node. -/
theorem node_map_mapLetter (φ : Letter × StrandStart → Letter × StrandStart) (ps : DecoProgram) (i : ℕ) :
    DecoProgram.node (ps.map (DecoNode.mapLetter φ)) i = DecoNode.mapLetter φ (ps.node i) := by
  unfold DecoProgram.node
  by_cases hi : i < ps.length
  · rw [List.getD_eq_getElem (ps.map (DecoNode.mapLetter φ)) _ (by simpa using hi), List.getD_eq_getElem ps _ hi,
      List.getElem_map]
  · rw [List.getD_eq_default (ps.map (DecoNode.mapLetter φ)) _ (by simp; omega),
      List.getD_eq_default ps _ (by omega)]
    rfl

/-- **A program with its letter nodes read through `φ` expands to the expansions read through `φ`**, when `φ` commutes
with the dual. -/
theorem word_map_mapLetter (φ : Letter × StrandStart → Letter × StrandStart)
    (hφ : ∀ t, φ (dualLabelled t) = dualLabelled (φ t)) (ps : DecoProgram) :
    ∀ i, DecoProgram.word (ps.map (DecoNode.mapLetter φ)) i = (ps.word i).map (DecoLetter.mapLabelled φ) := by
  have hdual : ∀ t : DecoLetter, DecoLetter.mapLabelled φ (DecoLetter.dual t) =
      DecoLetter.dual (DecoLetter.mapLabelled φ t) := by
    intro t
    have he : (DecoLetter.dual t).erase = dualLabelled t.erase := DecoLetter.erase_dual t
    show ((φ (DecoLetter.dual t).erase).1, (φ (DecoLetter.dual t).erase).2, (DecoLetter.dual t).2.2) =
      DecoLetter.dual ((φ t.erase).1, (φ t.erase).2, t.2.2)
    rw [he, hφ]
    rfl
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rw [DecoProgram.word_eq_node, DecoProgram.word_eq_node, node_map_mapLetter]
  have hw : ∀ j, (if j < i then DecoProgram.word (ps.map (DecoNode.mapLetter φ)) j else []) =
      (if j < i then ps.word j else []).map (DecoLetter.mapLabelled φ) := by
    intro j
    split_ifs with hj
    · exact ih j hj
    · rfl
  generalize hn : ps.node i = n
  cases n with
  | empty => rfl
  | letter t => simp [DecoNode.mapLetter, DecoNode.read, DecoLetter.mapLabelled, DecoLetter.erase]
  | cat l r => simp only [DecoNode.mapLetter, DecoNode.read, hw, List.map_append]
  | dual j =>
      simp only [DecoNode.mapLetter, DecoNode.read, hw, List.map_reverse, List.map_map]
      congr 1
      exact List.map_congr_left fun t _ => (hdual t).symm
  | deco g j =>
      simp only [DecoNode.mapLetter, DecoNode.read, hw, List.map_map]
      exact List.map_congr_left fun t _ => rfl

/-- Mapping the letters keeps a program plain. -/
theorem plain_map_mapLetter (φ : Letter × StrandStart → Letter × StrandStart) {ps : DecoProgram}
    (h : ps.Plain) : DecoProgram.Plain (ps.map (DecoNode.mapLetter φ)) := by
  intro n hn g j e
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
  cases m with
  | deco g' j' => exact h _ hm g' j' rfl
  | letter t => exact DecoNode.noConfusion e
  | empty => exact DecoNode.noConfusion e
  | cat l r => exact DecoNode.noConfusion e
  | dual k => exact DecoNode.noConfusion e

/-- The start fold gives a plain program. -/
theorem plain_startsFold (sts : List StrandStart) : (startsFold sts).1.Plain := by
  have key : ∀ (l : List StrandStart) (ts : TableState), ts.1.Plain → (l.foldl startStep ts).1.Plain := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons s l ih =>
        intro ts h
        exact ih _ (plain_push (plain_push h (fun _ _ e => DecoNode.noConfusion e))
          (fun _ _ e => DecoNode.noConfusion e))
  exact key sts _ (by intro n hn g j e; simp at hn; rw [hn] at e; exact DecoNode.noConfusion e)

/-- The labelled table is plain. -/
theorem plain_labelTable (p : MacroState) : (labelTable p).1.Plain := by
  have e : (labelTable p).1 = (replayD (startsFold p.strands).toState p.wiring).1 := by
    rw [labelTable, ← replayT_spec]
    rfl
  rw [e]
  exact plain_replayD _ _ (plain_startsFold p.strands)

/-- **The decorated replay program of a state** (for Theorem 29.2): the program of the replay of its
starts with every letter
node carrying the letter of its start. -/
def realProgram (p : MacroState) : DecoProgram :=
  (labelTable p).1.map (DecoNode.mapLetter (startLetterAt (startLetter p)))

/-- The real program is plain. -/
theorem plain_realProgram (p : MacroState) : (realProgram p).Plain :=
  plain_map_mapLetter _ (plain_labelTable p)

/-- The real program has the length of the labelled table. -/
theorem length_realProgram (p : MacroState) : (realProgram p).length = (labelTable p).1.length := by
  simp [realProgram]

/-- **The words of the decorated replay program are the replay of the starts read through their letters.** -/
theorem word_realProgram (p : MacroState) (e : ℕ) :
    ((realProgram p).word (tableAddr' (labelTable p).2 e)).map DecoLetter.erase =
      (replayRecord (startsLabelled p.strands) p.wiring e).map (startLetterAt (startLetter p)) := by
  rw [realProgram, word_map_mapLetter _ (startLetterAt_dual _), List.map_map]
  have hw := congrFun (startsFoldReplay p.strands p.wiring).2 e
  rw [← hw]
  simp only [ReplayState.words, TableState.toState, List.map_map]
  rfl

/-- The labelled table is good. -/
theorem good_labelTable (p : MacroState) : (labelTable p).toState.Good := (startsFoldReplay p.strands p.wiring).1

/-- The real program spells the empty word at zero. -/
theorem word_realProgram_zero (p : MacroState) : (realProgram p).word 0 = [] := by
  have hz : (labelTable p).1.word 0 = [] := (good_labelTable p).zero
  rw [realProgram, word_map_mapLetter _ (startLetterAt_dual _), hz]
  rfl

/-! ## The ribbons and their segments -/

/-- **The wrappers of the ribbons**: for every ribbon of the drawing, in order, a node reading the word of the ribbon in
the replay of the starts. -/
def ribbonWrappers (p : MacroState) : DecoProgram :=
  p.1.2.1.map fun r => .cat (tableAddr' (labelTable p).2 r.1) 0

/-- The decorated replay program with the wrappers of the ribbons. -/
def ribbonProgram (p : MacroState) : DecoProgram := realProgram p ++ ribbonWrappers p

/-- **The address of a ribbon** (Lemma 14.34): its wrapper; `0`, the empty
word, off the ribbons. -/
def wrapperAddr (p : MacroState) (e : ℕ) : ℕ :=
  if e ∈ p.1.2.1.map Prod.fst then (realProgram p).length + (p.1.2.1.map Prod.fst).idxOf e else 0

/-- The ribbon program is plain. -/
theorem plain_ribbonProgram (p : MacroState) : (ribbonProgram p).Plain := by
  intro n hn g j e
  rcases List.mem_append.mp hn with hn | hn
  · exact plain_realProgram p n hn g j e
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hn
    exact DecoNode.noConfusion e

/-- The ribbon program adds one node per ribbon to the real program. -/
theorem length_ribbonProgram (p : MacroState) :
    (ribbonProgram p).length = (realProgram p).length + p.1.2.1.length := by
  simp [ribbonProgram, ribbonWrappers]

/-- The wrapper address lies inside the ribbon program. -/
theorem wrapperAddr_lt (p : MacroState) (e : ℕ) : wrapperAddr p e < (ribbonProgram p).length := by
  rw [length_ribbonProgram]
  unfold wrapperAddr
  split_ifs with he
  · have := List.idxOf_lt_length_of_mem he
    simp only [List.length_map] at this
    omega
  · have h0 : 0 < (realProgram p).length := by rw [length_realProgram]; exact (good_labelTable p).ne
    omega

/-- **The word at the address of a ribbon is its word in the replay of the starts read through their letters**, in
every program extending the decorated replay program with the wrappers. -/
theorem word_wrapperAddr (p : MacroState) (more : DecoProgram) {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) :
    (ribbonProgram p ++ more).word (wrapperAddr p e) = (realProgram p).word (tableAddr' (labelTable p).2 e) := by
  set L := (realProgram p).length with hL
  set k := (p.1.2.1.map Prod.fst).idxOf e with hk
  have hkl : k < p.1.2.1.length := by
    have := List.idxOf_lt_length_of_mem he
    simpa using this
  have hae : wrapperAddr p e = L + k := by simp [wrapperAddr, he, hL, hk]
  have hlt : L + k < (ribbonProgram p).length := by rw [length_ribbonProgram]; omega
  have hta : tableAddr' (labelTable p).2 e < L := by
    rw [hL, length_realProgram]
    exact (good_labelTable p).addr e
  have hname : (p.1.2.1[k]'hkl).1 = e := by
    have hidx := List.getElem_idxOf (List.idxOf_lt_length_of_mem he)
    rw [List.getElem_map] at hidx
    exact hidx
  have hnode : (ribbonProgram p).node (L + k) = .cat (tableAddr' (labelTable p).2 e) 0 := by
    have hget : ∀ (h : L + k < (ribbonProgram p).length), (ribbonProgram p)[L + k]'h =
        DecoNode.cat (tableAddr' (labelTable p).2 (p.1.2.1[k]'hkl).1) 0 := by
      intro h
      simp only [ribbonProgram, ribbonWrappers]
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_map]
      congr
      omega
    unfold DecoProgram.node
    rw [List.getD_eq_getElem _ _ hlt, hget hlt, hname]
  have h0 : 0 < L + k := by
    have : 0 < L := by rw [hL, length_realProgram]; exact (good_labelTable p).ne
    omega
  rw [hae, DecoProgram.word_append _ _ hlt, DecoProgram.word_eq_node, hnode]
  simp only [DecoNode.read, show tableAddr' (labelTable p).2 e < L + k by omega, h0, ↓reduceIte]
  have hz : (ribbonProgram p).word 0 = [] := by
    rw [ribbonProgram, DecoProgram.word_append _ _ (by omega), word_realProgram_zero]
  rw [hz, List.append_nil, ribbonProgram, DecoProgram.word_append _ _ hta]

/-- **The segments of a word** (for Lemma 9.14): its leaf occurrences, one letter each, with the
orientation in which the
letter is read, the direction of its strand (forward exactly when the letter is read in its own orientation: every
strand starts at the `false` end of the ribbon of its start) and the rank `rk i` of the `i`-th letter. -/
def occSegs (P : DecoProgram) (a : ℕ) (rk : ℕ → ℕ) : List (ℕ × Bool × Bool × ℕ) :=
  (P.occs a).mapIdx fun i x => (x.1, x.2, x.2, rk i)

/-- There is one occurrence segment per occurrence. -/
theorem length_occSegs (P : DecoProgram) (a : ℕ) (rk : ℕ → ℕ) : (occSegs P a rk).length = (P.occs a).length := by
  simp [occSegs]

/-- **In a plain program the decorated word of a node is the concatenation of the decorated words of its segments.** -/
theorem segDecoWord_occSegs {P : DecoProgram} (hP : P.Plain) (a : ℕ) (rk : ℕ → ℕ) :
    segDecoWord P (occSegs P a rk) = P.word a := by
  have hm : (occSegs P a rk).map (fun s => decoWordAt P s.1 s.2.1) = (P.occs a).map fun x => P.wordAt x.1 x.2 := by
    refine List.ext_getElem (by simp [occSegs]) fun i h₁ h₂ => ?_
    simp [occSegs, decoWordAt, DecoProgram.wordAt]
  rw [segDecoWord, hm, ← List.flatMap_def, DecoProgram.word_eq_occs P hP a]

end SymPlGH.Record.Direct
