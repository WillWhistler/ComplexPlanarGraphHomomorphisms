module

public import SymPlGH.Even.Direct.RecordDecoReplay

/-!
# The forward replay on the decorated word program

See Lemma 14.23: the history is replayed forward from the entrance with the saved lists; a cut descends
one path of the current program and writes the two pieces at each node of it, and only concatenations, turns and
decorations outside cuts raise the height.

The replay keeps a decorated word program whose first node is the empty word and an address for every
ribbon. A slice of a ribbon is a suffix followed by a prefix (`DecoProgram.piece`), written into a fresh
node (`freeze`); writing a piece over an interval of a ribbon concatenates the prefix before it, the
piece and the suffix after it. The replay of an event follows `applyEvent` (`stepEvent`), and its
labelled words are those of the replay of the record (`replayState_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- The state of the replay: the program and the address of every ribbon. -/
abbrev ReplayState := DecoProgram × (ℕ → ℕ)

namespace ReplayState

/-- The labelled words of the ribbons. -/
def words (st : ReplayState) : ℕ → LabelledWord := fun e => (st.1.word (st.2 e)).map DecoLetter.erase

/-- The state is well formed: the first node reads the empty word and every ribbon address is a node. -/
structure Good (st : ReplayState) : Prop where
  ne : 0 < st.1.length
  zero : st.1.word 0 = []
  addr : ∀ e, st.2 e < st.1.length

end ReplayState

/-- A node reading the word at an address, written as a fresh node (the concatenation with the empty
word at address `0`). -/
def freeze (ps : DecoProgram) (a : ℕ) : DecoProgram × ℕ := DecoProgram.push ps (.cat a 0)

/-- Freezing an address copies its word. -/
theorem freeze_word (ps : DecoProgram) (a : ℕ) (hz : ps.word 0 = []) :
    (freeze ps a).1.word (freeze ps a).2 = ps.word a := by
  unfold freeze
  rw [DecoProgram.word_push_last]
  simp [DecoNode.read, hz]

/-- One program extends another. -/
def Ext (ps ps' : DecoProgram) : Prop := ∃ extra, ps' = ps ++ extra

/-- Every program extends itself. -/
theorem Ext.refl (ps : DecoProgram) : Ext ps ps := ⟨[],by simp⟩

/-- Extension of programs is transitive. -/
theorem Ext.trans {ps ps' ps'' : DecoProgram} (h : Ext ps ps') (h' : Ext ps' ps'') : Ext ps ps'' := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := h'
  exact ⟨a ++ b,by simp⟩

/-- An extension keeps the words at old addresses. -/
theorem Ext.word {ps ps' : DecoProgram} (h : Ext ps ps') {i : ℕ} (hi : i < ps.length) : ps'.word i = ps.word i := by
  obtain ⟨a,rfl⟩ := h
  exact DecoProgram.word_append ps a hi

/-- An extension is at least as long. -/
theorem Ext.length {ps ps' : DecoProgram} (h : Ext ps ps') : ps.length ≤ ps'.length := by
  obtain ⟨a,rfl⟩ := h
  simp

/-- Freezing extends the program. -/
theorem ext_freeze (ps : DecoProgram) (a : ℕ) : Ext ps (freeze ps a).1 := ⟨[.cat a 0],rfl⟩

/-- The frozen address lies inside the program. -/
theorem freeze_lt (ps : DecoProgram) (a : ℕ) : (freeze ps a).2 < (freeze ps a).1.length := by
  simp [freeze, DecoProgram.push]

/-- Writing a piece extends the program. -/
theorem ext_piece (ps : DecoProgram) (i k : ℕ) (f : Bool) : Ext ps (ps.piece i k f).1 :=
  (DecoProgram.piece_spec ps i k f).1

/-- A frozen piece of a node: a valid address in an extension, with the prefix or the suffix. -/
def pieceFrozen (ps : DecoProgram) (i k : ℕ) (f : Bool) : DecoProgram × ℕ :=
  freeze (ps.piece i k f).1 (ps.piece i k f).2

/-- A frozen piece extends the program and its address spells the piece. -/
theorem pieceFrozen_spec (ps : DecoProgram) (hz : ps.word 0 = []) (h0 : 0 < ps.length) (i k : ℕ) (f : Bool) :
    Ext ps (pieceFrozen ps i k f).1 ∧ (pieceFrozen ps i k f).2 < (pieceFrozen ps i k f).1.length ∧
      (pieceFrozen ps i k f).1.word (pieceFrozen ps i k f).2 =
        if f then (ps.word i).take k else (ps.word i).drop k := by
  have e := ext_piece ps i k f
  refine ⟨e.trans (ext_freeze _ _),freeze_lt _ _,?_⟩
  unfold pieceFrozen
  rw [freeze_word _ _ (by rw [e.word h0, hz]), (DecoProgram.piece_spec ps i k f).2]

/-- The slice of a ribbon at an interval, frozen. -/
def sliceD (st : ReplayState) (iv : WiringInterval) : DecoProgram × ℕ :=
  let d := pieceFrozen st.1 (st.2 iv.1) iv.2.1 false
  pieceFrozen d.1 d.2 iv.2.2 true

/-- A slice extends the program and its address spells the slice. -/
theorem sliceD_spec (st : ReplayState) (g : st.Good) (iv : WiringInterval) :
    Ext st.1 (sliceD st iv).1 ∧ (sliceD st iv).2 < (sliceD st iv).1.length ∧
      ((sliceD st iv).1.word (sliceD st iv).2).map DecoLetter.erase = sliceOf st.words iv := by
  obtain ⟨e1,l1,w1⟩ := pieceFrozen_spec st.1 g.zero g.ne (st.2 iv.1) iv.2.1 false
  have hz1 : (pieceFrozen st.1 (st.2 iv.1) iv.2.1 false).1.word 0 = [] := by rw [e1.word g.ne, g.zero]
  obtain ⟨e2,l2,w2⟩ := pieceFrozen_spec _ hz1 (lt_of_lt_of_le g.ne e1.length) _ iv.2.2 true
  refine ⟨e1.trans e2,l2,?_⟩
  simp only [sliceD]
  rw [w2, w1]
  simp [sliceOf, ReplayState.words, List.map_take, List.map_drop]

/-- Write the word at an address of an extension over an interval of a ribbon. -/
def writeD (st : ReplayState) (pc : DecoProgram × ℕ) (iv : WiringInterval) : ReplayState :=
  let old := st.2 iv.1
  let pre := pieceFrozen pc.1 old iv.2.1 true
  let post := pieceFrozen pre.1 old (iv.2.1 + iv.2.2) false
  let mid := DecoProgram.push post.1 (.cat pre.2 pc.2)
  let new := DecoProgram.push mid.1 (.cat mid.2 post.2)
  (new.1,Function.update st.2 iv.1 new.2)

/-- Writing into an interval extends the program and writes the piece into the replay words. -/
theorem writeD_spec (st : ReplayState) (g : st.Good) (pc : DecoProgram × ℕ) (hpc : Ext st.1 pc.1)
    (lpc : pc.2 < pc.1.length) (iv : WiringInterval) :
    Ext st.1 (writeD st pc iv).1 ∧ (writeD st pc iv).Good ∧
      (writeD st pc iv).words = writeInto st.words iv ((pc.1.word pc.2).map DecoLetter.erase) := by
  have z1 : pc.1.word 0 = [] := by rw [hpc.word g.ne, g.zero]
  have n1 : 0 < pc.1.length := lt_of_lt_of_le g.ne hpc.length
  have old1 : st.2 iv.1 < pc.1.length := lt_of_lt_of_le (g.addr iv.1) hpc.length
  obtain ⟨e2,l2,w2⟩ := pieceFrozen_spec pc.1 z1 n1 (st.2 iv.1) iv.2.1 true
  have z2 : (pieceFrozen pc.1 (st.2 iv.1) iv.2.1 true).1.word 0 = [] := by rw [e2.word n1, z1]
  have n2 := lt_of_lt_of_le n1 e2.length
  obtain ⟨e3,l3,w3⟩ := pieceFrozen_spec _ z2 n2 (st.2 iv.1) (iv.2.1 + iv.2.2) false
  set pre := pieceFrozen pc.1 (st.2 iv.1) iv.2.1 true
  set post := pieceFrozen pre.1 (st.2 iv.1) (iv.2.1 + iv.2.2) false
  have extAll : Ext st.1 post.1 := (hpc.trans e2).trans e3
  have eMid : Ext post.1 (DecoProgram.push post.1 (.cat pre.2 pc.2)).1 := ⟨_,rfl⟩
  have eNew : Ext (DecoProgram.push post.1 (.cat pre.2 pc.2)).1
      (DecoProgram.push (DecoProgram.push post.1 (.cat pre.2 pc.2)).1
        (.cat (DecoProgram.push post.1 (.cat pre.2 pc.2)).2 post.2)).1 := ⟨_,rfl⟩
  have extFinal := (extAll.trans eMid).trans eNew
  set mid := DecoProgram.push post.1 (.cat pre.2 pc.2)
  set new := DecoProgram.push mid.1 (.cat mid.2 post.2)
  have d1 : (writeD st pc iv).1 = new.1 := rfl
  have d2 : (writeD st pc iv).2 = Function.update st.2 iv.1 new.2 := rfl
  have newLt : new.2 < new.1.length := by simp [new, DecoProgram.push]
  have midLt : mid.2 < mid.1.length := by simp [mid, DecoProgram.push]
  refine ⟨d1 ▸ extFinal,⟨by rw [d1]; exact lt_of_lt_of_le g.ne extFinal.length,
    by rw [d1, extFinal.word g.ne, g.zero],fun e => ?_⟩,?_⟩
  · rw [d1, d2]
    by_cases he : e = iv.1
    · subst he
      rw [Function.update_self]
      exact newLt
    · rw [Function.update_of_ne he]
      exact lt_of_lt_of_le (g.addr e) extFinal.length
  · funext e
    simp only [ReplayState.words, writeInto, d1, d2]
    by_cases he : e = iv.1
    · subst he
      simp only [Function.update_self]
      rw [DecoProgram.word_push_last]
      simp only [DecoNode.read]
      rw [show mid.1.word mid.2 = post.1.word pre.2 ++ post.1.word pc.2 from by
        simp only [mid]; rw [DecoProgram.word_push_last]; rfl, eMid.word l3]
      rw [e3.word l2, w2, w3, e3.word (lt_of_lt_of_le lpc e2.length), e2.word lpc, e2.word old1,
        hpc.word (g.addr _)]
      simp [List.map_append, List.map_take, List.map_drop, List.append_assoc]
    · rw [Function.update_of_ne he, Function.update_of_ne he, extFinal.word (g.addr e)]
      rfl

/-- Extending the program keeps a good state and its words. -/
theorem good_extend (st : ReplayState) (g : st.Good) (ps : DecoProgram) (h : Ext st.1 ps) :
    ReplayState.Good (ps,st.2) ∧ ReplayState.words (ps,st.2) = st.words :=
  ⟨⟨lt_of_lt_of_le g.ne h.length,by show ps.word 0 = []; rw [h.word g.ne, g.zero],
    fun e => lt_of_lt_of_le (g.addr e) h.length⟩,by
    funext e; simp only [ReplayState.words]; rw [h.word (g.addr e)]⟩

/-- Write consecutive pieces of the word at an address over the listed intervals. -/
def writePiecesD : ReplayState → ℕ → List WiringInterval → ReplayState
  | st, _, [] => st
  | st, r, o :: outs =>
      let t := pieceFrozen st.1 r o.2.2 true
      let st₁ := writeD st t o
      let rest := pieceFrozen st₁.1 r o.2.2 false
      writePiecesD (rest.1,st₁.2) rest.2 outs

/-- Writing pieces extends the program and writes the pieces into the replay words. -/
theorem writePiecesD_spec : ∀ (outs : List WiringInterval) (st : ReplayState) (_g : st.Good) (r : ℕ)
    (_hr : r < st.1.length),
    Ext st.1 (writePiecesD st r outs).1 ∧ (writePiecesD st r outs).Good ∧
      (writePiecesD st r outs).words = writePieces st.words ((st.1.word r).map DecoLetter.erase) outs
  | [], st, g, r, _ => ⟨Ext.refl _,g,rfl⟩
  | o :: outs, st, g, r, hr => by
      obtain ⟨et,lt,wt⟩ := pieceFrozen_spec st.1 g.zero g.ne r o.2.2 true
      obtain ⟨e1,g1,w1⟩ := writeD_spec st g _ et lt o
      have hr1 : r < (writeD st (pieceFrozen st.1 r o.2.2 true) o).1.length := lt_of_lt_of_le hr e1.length
      obtain ⟨er,lr,wr⟩ := pieceFrozen_spec _ g1.zero g1.ne r o.2.2 false
      obtain ⟨g2,w2⟩ := good_extend _ g1 _ er
      obtain ⟨e3,g3,w3⟩ := writePiecesD_spec outs _ g2 _ lr
      refine ⟨(e1.trans er).trans e3,g3,?_⟩
      simp only [writePiecesD]
      rw [w3, w2, w1, wt, wr, e1.word hr]
      simp [writePieces, List.map_take, List.map_drop]

/-- A frozen piece extends the program. -/
theorem pieceFrozen_ext (ps : DecoProgram) (i k : ℕ) (f : Bool) : Ext ps (pieceFrozen ps i k f).1 :=
  (ext_piece ps i k f).trans (ext_freeze _ _)

/-- Writing into an interval extends the program of the piece. -/
theorem writeD_ext (st : ReplayState) (pc : DecoProgram × ℕ) (iv : WiringInterval) :
    Ext pc.1 (writeD st pc iv).1 :=
  (((pieceFrozen_ext _ _ _ _).trans (pieceFrozen_ext _ _ _ _)).trans ⟨_,rfl⟩).trans ⟨_,rfl⟩

/-- Pushing a node extends the program and its address spells the read node. -/
theorem push_spec (ps : DecoProgram) (n : DecoNode) :
    Ext ps (DecoProgram.push ps n).1 ∧ (DecoProgram.push ps n).2 < (DecoProgram.push ps n).1.length ∧
      (DecoProgram.push ps n).1.word (DecoProgram.push ps n).2 = n.read ps.word :=
  ⟨⟨[n],rfl⟩,by simp [DecoProgram.push],DecoProgram.word_push_last ps n⟩

/-- The cut event: an interval cut into two consecutive parts. -/
def cutD (st : ReplayState) (a b c : WiringInterval) : ReplayState :=
  let sl := sliceD st a
  let st₁ := writeD st (pieceFrozen sl.1 sl.2 b.2.2 true) b
  writeD st₁ (pieceFrozen st₁.1 sl.2 b.2.2 false) c

/-- A cut extends the program and writes its two pieces. -/
theorem cutD_spec (st : ReplayState) (g : st.Good) (a b c : WiringInterval) :
    Ext st.1 (cutD st a b c).1 ∧ (cutD st a b c).Good ∧
      (cutD st a b c).words = writeInto (writeInto st.words b ((sliceOf st.words a).take b.2.2)) c
        ((sliceOf st.words a).drop b.2.2) := by
  obtain ⟨es,ls,ws⟩ := sliceD_spec st g a
  have gs := good_extend st g _ es
  obtain ⟨et,lt,wt⟩ := pieceFrozen_spec _ gs.1.zero gs.1.ne (sliceD st a).2 b.2.2 true
  obtain ⟨e1,g1,w1⟩ := writeD_spec st g _ (es.trans et) lt b
  have e1' := writeD_ext st (pieceFrozen (sliceD st a).1 (sliceD st a).2 b.2.2 true) b
  have ls1 := lt_of_lt_of_le (lt_of_lt_of_le ls et.length) e1'.length
  obtain ⟨eu,lu,wu⟩ := pieceFrozen_spec _ g1.zero g1.ne (sliceD st a).2 b.2.2 false
  obtain ⟨e2,g2,w2⟩ := writeD_spec _ g1 _ eu lu c
  refine ⟨e1.trans e2,g2,?_⟩
  simp only [↓reduceIte, Bool.false_eq_true] at wt wu
  simp only [cutD]
  rw [w2, w1, wt, wu, e1'.word (lt_of_lt_of_le ls et.length), et.word ls]
  simp only [List.map_take, List.map_drop, ws]

/-- The join event: the concatenation of two intervals. -/
def joinD (st : ReplayState) (a b c : WiringInterval) : ReplayState :=
  let sa := sliceD st a
  let sb := sliceD (sa.1,st.2) b
  writeD st (DecoProgram.push sb.1 (.cat sa.2 sb.2)) c

/-- A join extends the program and writes the concatenation. -/
theorem joinD_spec (st : ReplayState) (g : st.Good) (a b c : WiringInterval) :
    Ext st.1 (joinD st a b c).1 ∧ (joinD st a b c).Good ∧
      (joinD st a b c).words = writeInto st.words c (sliceOf st.words a ++ sliceOf st.words b) := by
  obtain ⟨ea,la,wa⟩ := sliceD_spec st g a
  obtain ⟨ga,wga⟩ := good_extend st g _ ea
  obtain ⟨eb,lb,wb⟩ := sliceD_spec _ ga b
  obtain ⟨ep,lp,wp⟩ := push_spec (sliceD ((sliceD st a).1,st.2) b).1 (.cat (sliceD st a).2 (sliceD ((sliceD st a).1,st.2) b).2)
  obtain ⟨e1,g1,w1⟩ := writeD_spec st g _ ((ea.trans eb).trans ep) lp c
  refine ⟨e1,g1,?_⟩
  simp only [joinD]
  rw [w1, wp]
  simp only [DecoNode.read]
  rw [eb.word la, List.map_append, wa, wb, wga]

/-- The turn event: the genuine dual of an interval. -/
def turnD (st : ReplayState) (a b : WiringInterval) : ReplayState :=
  let sa := sliceD st a
  writeD st (DecoProgram.push sa.1 (.dual sa.2)) b

/-- A turn extends the program and writes the reversed dual slice. -/
theorem turnD_spec (st : ReplayState) (g : st.Good) (a b : WiringInterval) :
    Ext st.1 (turnD st a b).1 ∧ (turnD st a b).Good ∧
      (turnD st a b).words = writeInto st.words b ((sliceOf st.words a).reverse.map dualLabelled) := by
  obtain ⟨ea,la,wa⟩ := sliceD_spec st g a
  obtain ⟨ep,lp,wp⟩ := push_spec (sliceD st a).1 (.dual (sliceD st a).2)
  obtain ⟨e1,g1,w1⟩ := writeD_spec st g _ (ea.trans ep) lp b
  refine ⟨e1,g1,?_⟩
  simp only [turnD]
  rw [w1, wp]
  simp only [DecoNode.read]
  rw [← wa]
  simp only [List.map_reverse, List.map_map]
  rfl

/-- The continuation event: an interval written over another. -/
def contD (st : ReplayState) (a b : WiringInterval) : ReplayState := writeD st (sliceD st a) b

/-- A continuation extends the program and copies the slice. -/
theorem contD_spec (st : ReplayState) (g : st.Good) (a b : WiringInterval) :
    Ext st.1 (contD st a b).1 ∧ (contD st a b).Good ∧
      (contD st a b).words = writeInto st.words b (sliceOf st.words a) := by
  obtain ⟨ea,la,wa⟩ := sliceD_spec st g a
  obtain ⟨e1,g1,w1⟩ := writeD_spec st g _ ea la b
  exact ⟨e1,g1,by simp only [contD]; rw [w1, wa]⟩

/-- The subdivision event: consecutive pieces of an interval. -/
def subD (st : ReplayState) (a : WiringInterval) (outs : List WiringInterval) : ReplayState :=
  let sa := sliceD st a
  writePiecesD (sa.1,st.2) sa.2 outs

/-- A subdivision extends the program and writes the pieces. -/
theorem subD_spec (st : ReplayState) (g : st.Good) (a : WiringInterval) (outs : List WiringInterval) :
    Ext st.1 (subD st a outs).1 ∧ (subD st a outs).Good ∧
      (subD st a outs).words = writePieces st.words (sliceOf st.words a) outs := by
  obtain ⟨ea,la,wa⟩ := sliceD_spec st g a
  obtain ⟨ga,wga⟩ := good_extend st g _ ea
  obtain ⟨e1,g1,w1⟩ := writePiecesD_spec outs _ ga _ la
  exact ⟨ea.trans e1,g1,by simp only [subD]; rw [w1, wga]; show writePieces st.words _ outs = _; rw [wa]⟩

/-- **One event of the wiring record on the decorated program** (`applyEvent`). -/
def stepD (st : ReplayState) (ev : WiringEvent) : ReplayState :=
  if ev.1 = WiringEvent.cut then
    match ev.2 with
    | [a,b,c] => cutD st a b c
    | _ => st
  else if ev.1 = WiringEvent.join then
    match ev.2 with
    | [a,b,c] => joinD st a b c
    | _ => st
  else if ev.1 = WiringEvent.turn then
    match ev.2 with
    | [a,b] => turnD st a b
    | _ => st
  else if ev.1 = WiringEvent.subdivide then
    match ev.2 with
    | a :: outs => subD st a outs
    | _ => st
  else if ev.1 = WiringEvent.continuation then
    match ev.2 with
    | [a,b] => contD st a b
    | _ => st
  else st

/-- A replay step extends the program and applies the event. -/
theorem stepD_spec (st : ReplayState) (g : st.Good) (ev : WiringEvent) :
    Ext st.1 (stepD st ev).1 ∧ (stepD st ev).Good ∧ (stepD st ev).words = applyEvent st.words ev := by
  obtain ⟨k,l⟩ := ev
  have keep : Ext st.1 st.1 ∧ st.Good ∧ st.words = st.words := ⟨Ext.refl _,g,rfl⟩
  unfold stepD applyEvent
  split_ifs
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩
    all_goals first | exact keep | exact cutD_spec st g a b c
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩
    all_goals first | exact keep | exact joinD_spec st g a b c
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    all_goals first | exact keep | exact turnD_spec st g a b
  · rcases l with _ | ⟨a,outs⟩
    all_goals first | exact keep | exact subD_spec st g a outs
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    all_goals first | exact keep | exact contD_spec st g a b
  · exact keep

/-- **The forward replay of a wiring record** (Lemma 14.34). -/
def replayD (st : ReplayState) (record : List WiringEvent) : ReplayState := record.foldl stepD st

/-- Replaying a record extends the program and replays the events on the words. -/
theorem replayD_spec : ∀ (record : List WiringEvent) (st : ReplayState) (_g : st.Good),
    Ext st.1 (replayD st record).1 ∧ (replayD st record).Good ∧
      (replayD st record).words = replayRecord st.words record
  | [], st, g => ⟨Ext.refl _,g,rfl⟩
  | ev :: rest, st, g => by
      obtain ⟨e1,g1,w1⟩ := stepD_spec st g ev
      obtain ⟨e2,g2,w2⟩ := replayD_spec rest _ g1
      refine ⟨e1.trans e2,g2,?_⟩
      change (replayD (stepD st ev) rest).words = replayRecord (applyEvent st.words ev) rest
      rw [w2, w1]

/-- A labelled word written as a chain of letters and concatenations (address `0`, the empty word, for
the empty word). -/
def pushWord (ps : DecoProgram) : LabelledWord → DecoProgram × ℕ
  | [] => (ps,0)
  | l :: rest =>
      let r := pushWord ps rest
      let x := DecoProgram.push r.1 (.letter l)
      DecoProgram.push x.1 (.cat x.2 r.2)

/-- The entrance state: the labelled entrance word of every ribbon of the entrance, the empty word for
every other name. -/
def entranceState (entrance : MacroState) : ReplayState :=
  (entrance.1.2.1.map Prod.fst).foldl
    (fun st e => let r := pushWord st.1 (entranceLabel (entranceWords entrance) e); (r.1,Function.update st.2 e r.2))
    ([.empty],fun _ => 0)

/-! ## The replay keeps the program free of decorations -/

/-- Frozen pieces of a plain program are plain. -/
theorem plain_pieceFrozen {ps : DecoProgram} (h : ps.Plain) (i k : ℕ) (f : Bool) :
    (pieceFrozen ps i k f).1.Plain :=
  plain_push (plain_piece ps h i k f) (fun _ _ e => DecoNode.noConfusion e)

/-- Slices of a plain program are plain. -/
theorem plain_sliceD {st : ReplayState} (h : st.1.Plain) (iv : WiringInterval) : (sliceD st iv).1.Plain :=
  plain_pieceFrozen (plain_pieceFrozen h _ _ _) _ _ _

/-- Writing a plain piece gives a plain program. -/
theorem plain_writeD {st : ReplayState} {pc : DecoProgram × ℕ} (h : pc.1.Plain) (iv : WiringInterval) :
    (writeD st pc iv).1.Plain :=
  plain_push (plain_push (plain_pieceFrozen (plain_pieceFrozen h _ _ _) _ _ _)
    (fun _ _ e => DecoNode.noConfusion e)) (fun _ _ e => DecoNode.noConfusion e)

/-- Writing pieces into a plain program gives a plain program. -/
theorem plain_writePiecesD : ∀ (outs : List WiringInterval) (st : ReplayState) (r : ℕ), st.1.Plain →
    (writePiecesD st r outs).1.Plain
  | [], _, _, h => h
  | o :: outs, _st, _r, h =>
      plain_writePiecesD outs _ _ (plain_pieceFrozen (plain_writeD (plain_pieceFrozen h _ _ _) o) _ _ _)

/-- A replay step keeps a program plain. -/
theorem plain_stepD {st : ReplayState} (h : st.1.Plain) (ev : WiringEvent) : (stepD st ev).1.Plain := by
  obtain ⟨k,l⟩ := ev
  unfold stepD
  split_ifs
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩
    all_goals first | exact h | exact plain_writeD (plain_pieceFrozen (plain_writeD (plain_pieceFrozen
      (plain_sliceD h a) _ _ _) b) _ _ _) c
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩
    all_goals first | exact h | exact plain_writeD (plain_push (plain_sliceD (plain_sliceD h a) b)
      (fun _ _ e => DecoNode.noConfusion e)) c
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    all_goals first | exact h | exact plain_writeD (plain_push (plain_sliceD h a)
      (fun _ _ e => DecoNode.noConfusion e)) b
  · rcases l with _ | ⟨a,outs⟩
    all_goals first | exact h | exact plain_writePiecesD outs _ _ (plain_sliceD h a)
  · rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    all_goals first | exact h | exact plain_writeD (plain_sliceD h a) b
  · exact h

/-- Replaying a record keeps a program plain. -/
theorem plain_replayD : ∀ (record : List WiringEvent) (st : ReplayState), st.1.Plain → (replayD st record).1.Plain
  | [], _, h => h
  | ev :: rest, _st, h => plain_replayD rest _ (plain_stepD h ev)

end SymPlGH.Record.Direct
