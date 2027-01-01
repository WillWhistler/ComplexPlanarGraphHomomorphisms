module

public import SymPlGH.Even.Direct.GatherRuns
public import SymPlGH.Even.Direct.Tag3.Tag3ClearState
public import SymPlGH.Even.Direct.Bigon.BigonOldShape
public import SymPlGH.Even.Direct.ShapeHistory
public import SymPlGH.Even.Direct.WrittenLetters
public import SymPlGH.Even.Direct.WrittenPhysical

/-!
# The state after a run of steps of a move writes the live map

Theorem 14.10 and Lemma 14.23. A run of steps of the
clearing or of the gather of a white bigon from the data of a written state keeps the live map: the state after the run
(`MacroState.afterBorn` with the drawing and the events of the run and its born wires) is a shape of the same live map,
written by the data after the run (`ReplayTable.Shape.afterRunBorn`). The old nodes of the state that the run keeps keep
the words at their ports, so they keep the clauses of the shape; the other old nodes are nodes the run writes, with the
same clauses. Every letter is old or physical, the words of the ribbons of old letters stay based at the source one,
every ribbon of old letters keeps a port of each flag, the island probes read the old program or new words of old and
physical letters, the record stays well formed with the events of the run and a continuation of every born wire onto
itself, the strand starts are those of the state and one at every position of the word of every born wire (a wire born
by an ungluing starts a new strand), all named by the record, and the replay of the record reproduces the ribbons of old
letters: the run replays from the labelled words of the history of the state below its fresh base, whose positions are
its starts, and the words `Wb` of the born wires above it (`history_fresh_starts`). The physical clause is that of the
data after the run with its face assignment. With no born wire the state is `MacroState.afterMove`
(`ReplayTable.Shape.after_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-! ## Born wires -/

/-- The words of the born wires of a list of named words, the empty word elsewhere. -/
def bornWb (B : List (ℕ × Word)) : ℕ → Word := fun e => (B.lookup e).getD []

/-- **The starts of born wires**: every position of the word of each, in order (Theorem 14.10 and Lemma 14.23: the wire
born by an ungluing starts a new strand). -/
def bornStarts (B : List (ℕ × Word)) : List StrandStart :=
  B.flatMap fun p => (List.range p.2.length).map fun j => (p.1, j)

/-- The continuation of every born wire onto itself, which lists it in the record. -/
def bornEvents (B : List (ℕ × Word)) : List WiringEvent :=
  B.map fun p => (WiringEvent.continuation, [(p.1, 0, p.2.length), (p.1, 0, p.2.length)])

/-- **The replay state after a move with born wires**: the move, the continuations of the born wires onto themselves
after its events, and the starts of the born wires after the starts of the state. -/
def MacroState.afterBorn (s : MacroState) (d' : Macro) (events : List WiringEvent) (B : List (ℕ × Word)) :
    MacroState :=
  (d', (s.wiring ++ events ++ bornEvents B, (s.strands ++ bornStarts B, (s.probes, d'.nestingOf))))

/-- The state after a move with no born ribbons is the state after the move. -/
@[simp] theorem MacroState.afterBorn_nil (s : MacroState) (d' : Macro) (events : List WiringEvent) :
    s.afterBorn d' events [] = s.afterMove d' events := by
  simp [MacroState.afterBorn, MacroState.afterMove, bornEvents, bornStarts]

/-- The born events are the continuations of the whole born words. -/
theorem bornEvents_eq (B : List (ℕ × Word)) :
    bornEvents B = (B.map fun p => ((p.1, 0, p.2.length) : WiringInterval)).map
      fun iv => (WiringEvent.continuation, [iv, iv]) := by
  simp [bornEvents, Function.comp_def]

/-- **The continuations of the born wires keep the replay.** -/
theorem replayRecord_afterBorn (L : ℕ → LabelledWord) (record events : List WiringEvent) (B : List (ℕ × Word)) :
    replayRecord L (record ++ events ++ bornEvents B) = replayRecord L (record ++ events) := by
  rw [bornEvents_eq, replayRecord_selfContinuations]

/-- Every born ribbon is a name of the born events. -/
theorem mem_recordNames_bornEvents {B : List (ℕ × Word)} {p : ℕ × Word} (hp : p ∈ B) :
    p.1 ∈ recordNames (bornEvents B) := by
  simp only [recordNames, bornEvents, List.flatMap_map, List.mem_flatMap]
  exact ⟨p, hp, by simp⟩

/-- Born wires carrying words of one letter start one strand each. -/
theorem length_bornStarts_of_one : ∀ {B : List (ℕ × Word)}, (∀ p ∈ B, p.2.length = 1) →
    (bornStarts B).length = B.length
  | [], _ => rfl
  | p :: B, h => by
    have ih := length_bornStarts_of_one (B := B) fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p (by simp)
    simp only [bornStarts, List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      List.length_cons] at ih ⊢
    omega

/-- The names of the continuations of born wires are their names. -/
theorem bornEvents_names_le {B : List (ℕ × Word)} {X : ℕ} (h : ∀ p ∈ B, p.1 ≤ X) :
    ∀ e ∈ recordNames (bornEvents B), e ≤ X := by
  intro e he
  simp only [recordNames, bornEvents, List.flatMap_map, List.mem_flatMap] at he
  obtain ⟨p, hp, he⟩ := he
  simp at he
  rw [he]
  exact h p hp

/-- **The continuations of born wires are a well-formed record.** -/
theorem wiringWellFormed_bornEvents (B : List (ℕ × Word)) : WiringWellFormed (bornEvents B) := by
  have mem : ∀ ev ∈ bornEvents B, ∃ iv : WiringInterval, ev = (WiringEvent.continuation, [iv, iv]) := by
    intro ev hev
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hev
    exact ⟨_, rfl⟩
  refine ⟨fun ev hev => ?_, fun i j hi _ creates => ?_, fun i j hi _ _ _ _ _ _ => mem _ (List.getElem_mem hi)⟩
  · obtain ⟨iv, rfl⟩ := mem ev hev
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, iv, iv, rfl, rfl⟩)))
  · obtain ⟨iv, e⟩ := mem _ (List.getElem_mem hi)
    rw [e] at creates
    rcases creates with h | h | h <;> simp [WiringEvent.continuation, WiringEvent.cut, WiringEvent.join,
      WiringEvent.subdivide] at h

/-- The labelled starts of a concatenation are the concatenated starts. -/
theorem startsLabelled_append (A C : List StrandStart) (x : ℕ) :
    startsLabelled (A ++ C) x = startsLabelled A x ++ startsLabelled C x := by
  simp [startsLabelled, List.filter_append]

/-- A ribbon that is not born has no born labelled starts. -/
theorem startsLabelled_bornStarts_off {B : List (ℕ × Word)} {x : ℕ} (hx : x ∉ B.map Prod.fst) :
    startsLabelled (bornStarts B) x = [] := by
  unfold startsLabelled
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro st hst hx'
  simp only [bornStarts, List.mem_flatMap, List.mem_map, List.mem_range] at hst
  obtain ⟨p, hp, j, -, rfl⟩ := hst
  exact hx (List.mem_map.mpr ⟨p, hp, of_decide_eq_true hx'⟩)

/-- The positions of the entrance label are the positions of the word. -/
theorem entranceLabel_snd (W : ℕ → Word) (e : ℕ) :
    (entranceLabel W e).map Prod.snd = (List.range (W e).length).map fun j => (e, j) := by
  apply List.ext_getElem (by simp [entranceLabel])
  intro i h1 h2
  simp [entranceLabel]

/-- **The starts of born wires are the positions of their words.** -/
theorem startsLabelled_bornStarts : ∀ (B : List (ℕ × Word)), (B.map Prod.fst).Nodup → ∀ x : ℕ,
    (startsLabelled (bornStarts B) x).map Prod.snd = (entranceLabel (bornWb B) x).map Prod.snd
  | [], _, x => by simp [startsLabelled, bornStarts, bornWb, entranceLabel]
  | (y, w) :: B, nd, x => by
    have ih := startsLabelled_bornStarts B (List.nodup_cons.mp nd).2 x
    have hy : y ∉ B.map Prod.fst := (List.nodup_cons.mp nd).1
    have split : bornStarts ((y, w) :: B) = (List.range w.length).map (fun j => (y, j)) ++ bornStarts B := by
      simp [bornStarts]
    rw [split, startsLabelled_append, List.map_append, entranceLabel_snd]
    by_cases e : y = x
    · subst e
      rw [startsLabelled_bornStarts_off hy, List.map_nil, List.append_nil]
      simp [startsLabelled, bornWb, List.filter_map, Function.comp_def]
    · have hb : bornWb ((y, w) :: B) x = bornWb B x := by
        have hne : (x == y) = false := beq_false_of_ne (Ne.symm e)
        simp [bornWb, List.lookup, hne]
      rw [hb, ← entranceLabel_snd (bornWb B) x, ← ih]
      have off : startsLabelled ((List.range w.length).map fun j => (y, j)) x = [] := by
        unfold startsLabelled
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro st hst hx'
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hst
        exact e (of_decide_eq_true hx')
      rw [off, List.map_nil, List.nil_append]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after a run of steps writes the live map** (Section 14): a run of the
gather from the data of a written state, whose born wires `B` above the base carry the labelled words of `Wb`, gives a
shape of the same live map written by the data after the run, the born wires starting new strands listed in the record
by their continuations onto themselves. -/
theorem Shape.afterRunBorn (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (rf : ℕ → ℕ) (shape : Shape T entrance M s hostIn legs [] physical old) (D : ClearData) (kk : ℕ)
    (E : List WiringEvent) (Wb : ℕ → Word) (written : D.Written T M) (faces : D.Faces T M)
    (planar : (clearData₀ s hostIn legs old root stem fringe rf).m.toMap.IsPlanar → D.m.toMap.IsPlanar)
    (record : T.GatherRecord s.1.1 s.1.1.length s.freshBase 0 kk (entranceLabel Wb)
      (clearData₀ s hostIn legs old root stem fringe rf) D E) (B : List (ℕ × Word))
    (bornAbove : ∀ p ∈ B, s.freshBase ≤ p.1) (bornNodup : (B.map Prod.fst).Nodup)
    (bornWords : ∀ e, s.freshBase ≤ e → Wb e = bornWb B e) :
    Shape T entrance M (s.afterBorn D.m E B) D.hostIn D.legs [] (T.stemPhysical M D.root D.stem D.fringe) D.old := by
  set D₀ := clearData₀ s hostIn legs old root stem fringe rf with hD₀
  have W' : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := written
  have h₀ := NamesOK.of_wellFormed shape.wellFormed
  have kw : ∀ e ∈ s.1.2.1.map Prod.fst, macroWord D₀.m e = macroWord s.1 e := fun e he =>
    clearData₀_word h₀ hostIn legs old root stem fringe rf he
  -- the old nodes of the state that the run keeps keep the words at their ports
  have keepOld : ∀ v ∈ old, v ∈ D.old → ∀ p ∈ v.2, macroWord D.m p.1 = macroWord s.1 p.1 := by
    intro v hv vD' p hp
    have vD : v ∈ D.m.2.2 := W'.nodes.symm.subset (List.mem_append_right _ vD')
    have vs : v ∈ s.1.2.2 := shape.nodes.symm.subset (List.mem_append_right _ hv)
    have ps := shape.wellFormed.ports v vs p hp
    rcases record.kept p.1 (W'.wf.ports v vD p hp) with ⟨-, hw⟩ | ⟨k, j, -, -, e⟩
    · exact hw.trans (kw p.1 ps)
    · have lt := s.drawingName_lt_freshBase ps
      rw [e] at lt
      unfold sweepName at lt
      omega
  obtain ⟨more, hmore, ok⟩ := record.prog
  have hmore' : D.m.1 = s.1.1 ++ (WordNode.empty :: more) := by
    rw [hmore]
    show (s.1.1 ++ [WordNode.empty]) ++ more = _
    simp
  have ext : ∃ more' : WordProgram, D.m.1 = s.1.1 ++ more' := ⟨_, hmore'⟩
  -- every old node after the run is a node the gather writes
  have gD : ∀ v ∈ D.old, T.GatherNode D.m v := by
    intro v hv
    rcases record.olds v hv with ho | g
    · have ho' : v ∈ old := ho
      have vm : v ∈ s.1.2.2 := shape.nodes.symm.subset (List.mem_append_right _ ho')
      have within : ∀ recipe, v.1 = .inr recipe → recipe.Within s.1.1.length := fun recipe hr =>
        shape.wellFormed.recipes v vm recipe hr
      have pw : v.2.flatMap (portWord (macroWord D.m)) = v.2.flatMap (portWord (macroWord s.1)) :=
        List.flatMap_congr fun p hp => by simp only [portWord, keepOld v ho' hv p hp]
      refine ⟨T.recordNode_of_extends ext within (shape.oldNodes v ho'), fun ⟨l, el⟩ =>
        (shape.oldNatural v ho' ⟨l, el⟩).imp (T.naturalNode_of_portWords el pw) id, fun recipe hr => ?_,
        fun p hp a ha => ?_⟩
      · rw [hmore']
        exact ownerForm_append T _ _ recipe (within recipe hr) (shape.normalForm v ho' recipe hr)
      · rw [keepOld v ho' hv p hp] at ha
        exact shape.oldPorts v ho' p hp a ha
    · exact g
  have oldPorts' : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters := fun v hv =>
    (gD v hv).2.2.2
  -- the new words of the program read old and physical letters
  have newLetters : ∀ w', s.1.1.length ≤ w' → ∀ a ∈ D.m.1.word w', T.LetterOK a.1 := by
    intro w' hw a ha
    rw [hmore'] at ha
    refine word_append_letters s.1.1 (WordNode.empty :: more) T.LetterOK (fun n hn => ?_) w' hw a ha
    rcases List.mem_cons.mp hn with rfl | hn
    · trivial
    · exact ok n hn
  -- the words of the ribbons of old letters are based, the ends of the old ribbons carry both flags
  have based₀ : T.OldBased D₀.m := fun e he hold => by
    have he' : e ∈ s.1.2.1.map Prod.fst := he
    rw [kw e he'] at hold ⊢
    exact shape.oldBased e he' hold
  have opp₀ : OldOpposite T.oldLetters D₀.m := fun e he hold => by
    have he' : e ∈ s.1.2.1.map Prod.fst := he
    rw [kw e he'] at hold
    exact shape.opposite e he' hold
  -- the history: the labelled words of the state below the fresh base, those of the born wires above it
  have entBelow := shape.entrance_below
  have startsBelow := startsBelow_of_named shape.strands
  obtain ⟨Wh, agree, starts, hist, -⟩ := shape.history_starts
  classical
  let W₂ : ℕ → Word := fun e => if s.freshBase ≤ e then Wb e else Wh e
  have inputsBelow : ∀ e ∈ recordNames s.wiring, ¬ s.freshBase ≤ e := fun e he => by
    obtain ⟨ev, hev, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp he'
    exact Nat.not_le.mpr (s.recordName_lt_freshBase hev hiv)
  have agreeBelow : ∀ e, ¬ s.freshBase ≤ e →
      replayRecord (entranceLabel W₂) s.wiring e = replayRecord (entranceLabel Wh) s.wiring e :=
    replayRecord_agree (fun e => s.freshBase ≤ e) s.wiring
      (fun x hx => entranceLabel_eq_of (by simp only [W₂, hx, ↓reduceIte])) inputsBelow
  have rep₀ : ReplaysOn T.oldLetters D₀.m (replayRecord (entranceLabel W₂) s.wiring) := fun e he hold => by
    have he' : e ∈ s.1.2.1.map Prod.fst := he
    rw [kw e he'] at hold ⊢
    rw [agreeBelow e (Nat.not_le.mpr (s.drawingName_lt_freshBase he'))]
    exact hist e he' hold
  have fresh₀ : ∀ k j, 0 ≤ k → replayRecord (entranceLabel W₂) s.wiring (sweepName s.freshBase k j) =
      entranceLabel Wb (sweepName s.freshBase k j) := by
    intro k j _
    have ge : s.freshBase ≤ sweepName s.freshBase k j := by unfold sweepName; omega
    rw [replayRecord_off _ _ _ fun h => inputsBelow _ h ge]
    exact entranceLabel_eq_of (by simp only [W₂, ge, ↓reduceIte])
  obtain ⟨rep, -⟩ := record.replay _ rep₀ fresh₀
  have planar₀ : D₀.m.toMap.IsPlanar := shape.plane.planar
  -- the record with the continuations of the born wires onto themselves
  have namesBorn : ∀ {e}, e ∈ recordNames (s.wiring ++ E) → e ∈ recordNames (s.wiring ++ E ++ bornEvents B) := by
    intro e he
    simp only [recordNames, List.flatMap_append, List.mem_append] at he ⊢
    exact Or.inl he
  have wiringBorn : WiringWellFormed (s.wiring ++ E ++ bornEvents B) := by
    rw [List.append_assoc]
    refine wiringWellFormed_append_of_base s _ shape.wiring
      (wiringWellFormed_append _ _ record.wf (wiringWellFormed_bornEvents B) (fun ev hev creates => ?_)
        (fun ev hev _ _ _ _ _ _ _ => ?_)) (fun ev hev out hout => ?_)
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hev
      rcases creates with h | h | h <;> simp [WiringEvent.continuation, WiringEvent.cut, WiringEvent.join,
        WiringEvent.subdivide] at h
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hev
      exact ⟨_, rfl⟩
    · rcases List.mem_append.mp hev with hev | hev
      · obtain ⟨k, j, -, e⟩ := record.outputs ev hev out hout
        rw [e]
        unfold sweepName
        exact Or.inr (by omega)
      · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hev
        exact Or.inl ⟨_, rfl⟩
  have strandsBorn : ∀ st ∈ s.strands ++ bornStarts B, st.1 ∈ recordNames (s.wiring ++ E ++ bornEvents B) := by
    intro st hst
    rcases List.mem_append.mp hst with h | h
    · exact namesBorn (by
        simp only [recordNames, List.flatMap_append, List.mem_append]
        exact Or.inl (shape.strands st h))
    · simp only [bornStarts, List.mem_flatMap, List.mem_map, List.mem_range] at h
      obtain ⟨p, hp, j, -, rfl⟩ := h
      simp only [recordNames, List.flatMap_append, List.mem_append] at ⊢
      exact Or.inr (mem_recordNames_bornEvents hp)
  -- the starts after the move are the positions of `W₂`
  have bornOff : ∀ x, x < s.freshBase → x ∉ B.map Prod.fst := fun x hx hxB => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hxB
    have := bornAbove p hp
    omega
  have startsBorn : (s.afterBorn D.m E B).StartsOf W₂ := by
    intro x
    show (startsLabelled (s.strands ++ bornStarts B) x).map Prod.snd = (entranceLabel W₂ x).map Prod.snd
    rw [startsLabelled_append, List.map_append]
    by_cases hx : s.freshBase ≤ x
    · have off : startsLabelled s.strands x = [] := by
        unfold startsLabelled
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro st hst hst'
        have := startsBelow st hst
        have := of_decide_eq_true hst'
        omega
      rw [off, List.map_nil, List.nil_append, startsLabelled_bornStarts B bornNodup x,
        entranceLabel_eq_of (W₁ := W₂) (W₂ := bornWb B) (by simp only [W₂, hx, ↓reduceIte]; exact bornWords x hx)]
    · rw [startsLabelled_bornStarts_off (bornOff x (Nat.not_le.mp hx)), List.map_nil, List.append_nil, starts x]
      exact congrArg (List.map Prod.snd) (entranceLabel_eq_of (by simp only [W₂, hx, ↓reduceIte]))
  refine
    { wellFormed := W'.wf
      plane := Macro.isPlaneDrawing_nestingOf D.m (planar planar₀)
      nodes := W'.nodes
      legWord := fun i hi => (W'.legWord T hi).trans (by simp [LiveMap.letter, PhysicalLabels.strand])
      hostWord := W'.hostWord
      oldNodes := fun v hv => (gD v hv).1
      oldNatural := fun v hv => (gD v hv).2.1
      normalForm := fun v hv => (gD v hv).2.2.1
      letters := W'.letters T oldPorts'
      oldPorts := oldPorts'
      oldBased := record.based based₀
      entranceNames := fun e he => by
        have := shape.entranceNames e he
        simp only [MacroState.afterBorn, MacroState.wiring, recordNames, List.flatMap_append, List.mem_append] at this ⊢
        exact Or.inl (Or.inl this)
      probes := ?_
      probesWithin := fun p hp => by
        show p.Within D.m.1.length
        rw [hmore',List.length_append]
        exact Expr.Within.mono (Nat.le_add_right _ _) (shape.probesWithin p hp)
      wiring := wiringBorn
      strands := strandsBorn
      opposite := record.opposite opp₀
      history := ⟨W₂, fun e he => by
        have lt := entBelow e he
        simp only [W₂, Nat.not_le.mpr lt, ↓reduceIte]
        exact agree e he, startsBorn, by
        show ReplaysOn T.oldLetters D.m (replayRecord (entranceLabel W₂) (s.wiring ++ E ++ bornEvents B))
        rw [replayRecord_afterBorn, replayRecord_append]
        exact rep⟩
      physicalClause := WrittenData.physicalClause W' ⟨D.rf, faces.darts, faces.olds, faces.leaves, faces.stems⟩ }
  · -- the island probes read the old program or new words of old and physical letters
    intro p hp
    obtain ⟨labels, words⟩ := shape.probes p hp
    refine ⟨labels, fun w' hw a ha => ?_⟩
    by_cases hlt : w' < s.1.1.length
    · have same : D.m.1.word w' = s.1.1.word w' := by rw [hmore']; exact WordProgram.word_append _ _ hlt
      exact words w' hw a (by rw [← same]; exact ha)
    · exact newLetters w' (by omega) a ha

/-- **The state after a run of steps with no born wire writes the live map**: `Shape.afterRunBorn` with no born
wire, the state after the move. -/
theorem Shape.after_run (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (rf : ℕ → ℕ) (shape : Shape T entrance M s hostIn legs [] physical old) (D : ClearData) (kk : ℕ)
    (E : List WiringEvent) (Wb : ℕ → Word) (written : D.Written T M) (faces : D.Faces T M)
    (planar : (clearData₀ s hostIn legs old root stem fringe rf).m.toMap.IsPlanar → D.m.toMap.IsPlanar)
    (record : T.GatherRecord s.1.1 s.1.1.length s.freshBase 0 kk (entranceLabel Wb)
      (clearData₀ s hostIn legs old root stem fringe rf) D E)
    (noBorn : ∀ e, s.freshBase ≤ e → Wb e = [] := by intro _ _; rfl) :
    Shape T entrance M (s.afterMove D.m E) D.hostIn D.legs [] (T.stemPhysical M D.root D.stem D.fringe) D.old := by
  rw [← MacroState.afterBorn_nil]
  exact Shape.afterRunBorn T entrance M s hostIn legs physical old root stem fringe rf shape D kk E Wb written faces
    planar record [] (fun _ h => absurd h List.not_mem_nil) List.nodup_nil (fun e he => noBorn e he)

end ReplayTable

end SymPlGH.Record.Direct
