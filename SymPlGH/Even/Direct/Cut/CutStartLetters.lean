module

public import SymPlGH.Even.Direct.Cut.CutStartsRoute

/-!
# The letter and the start at a starting end

Lemma 14.23 (the letters carry the start variable of their strand; a start
reader is applied after the stored state, directly on the indicated letter) and Lemma 14.37 (no word is expanded).

The band system of the cut graph reads the decorated program at a starting end only through its oriented letter and
its start (`startCode`). Both are computed without the decorated program: the letter is the letter of the end in the
word program of the state (`endRawLetter`: the stored ribbon letter at a port position, dualized at a dual port; the
letter of an owner recipe at its position), and the start depends only on the strand, through a representative
(`StartRep`): a place of the strand on a ribbon, whose start is its label in the replay of the starts, or, on a strand
meeting no port, its first recipe letter, whose start is the fresh label of its copy (`repStart`). At a starting end of
a coupon node and at a read at an owner the place of the end itself represents the strand (`portRep`); at a terminal
state the letter and the start so computed are those of the decorated program (`startLetter_term_terminal`,
`startLetter_own_terminal`): the ribbon words of the decorated program are the replayed words of the starts, and the
segment of a letter of an owner recipe on a strand meeting a port is the letter node of the port there.

The reset reads are listed from a list of labels (`portResetL`, Lemma 14.34): a read position whose label is not listed.
When the list holds, among the labels of the drawing, exactly the labels a node starts, these are the reset reads
(`portResetL_eq`), and the starting ends with representatives are the listed starting ends (`map_fst_startsRepList`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The letter and the start from their sources -/

/-- **A representative of a strand** (Lemma 14.34: every strand has a chosen start): a place `(e, j)` of the strand on a
ribbon, or, on a strand meeting no port, its first letter `y` in the words of its owner recipe. -/
inductive StartRep where
  | port (e j : ℕ)
  | virt (y : ℕ × ℕ)
  deriving DecidableEq

/-- **The letter at an end** in the word program of the state: at a port position the stored ribbon letter, dualized
at a dual port; at an owner the letter of its recipe word. -/
def endRawLetter (p : MacroState) : CEnd → Letter
  | .own x _ => Expr.letterOf p.1.1 x
  | .term v k i =>
      if (portOf p v k).2 then dualLetter (portLetter p (portOf p v k) i) else portLetter p (portOf p v k) i

/-- **The address of the copy of a recipe letter** in the written recipe words (Lemma 14.23: a strand meeting no port
starts at the copy of its first letter). -/
def virtAddr (p : MacroState) (y : ℕ × ℕ) : ℕ := ((chainOccs p y.1).getD y.2 (0, false)).1

/-- **The start of a strand from a representative**: the label of a place of the strand on a ribbon in the replay of
the starts, or the fresh label of the copy of the first letter of a strand meeting no port. -/
def repStart (p : MacroState) : StartRep → ℕ × ℕ
  | .port e j => (positionLabel p (e, j)).getD (0, 0)
  | .virt y => (freshRibbon p, virtAddr p y)

/-- **The letter and the start at an end** from a representative of its strand. -/
def startLetterOf (p : MacroState) (s : CEnd) (r : StartRep) : Letter × (ℕ × ℕ) := (endRawLetter p s, repStart p r)

/-- **The representative at a port position**: its place on the ribbon. -/
def portRep (p : MacroState) (v k i : ℕ) : StartRep := .port (portOf p v k).1 (ribbonPos p (portOf p v k) i)

/-! ## The reset reads from a list of labels -/

/-- **A reset read position from a list of labels** (Lemma 14.34): a read position whose label is not listed. -/
def portResetL (ns : List StrandStart) (p : MacroState) (q : ℕ × Bool) (i : ℕ) : Bool :=
  portRead p q i && decide (∀ lab ∈ positionLabel p (q.1, ribbonPos p q i), lab ∉ ns)

/-- **The reset read positions from a list of the labels the nodes start** (Lemma 14.34): a list holding, among the
labels of the drawing, exactly the labels a node starts gives the reset reads. -/
theorem portResetL_eq {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature}
    {Dd : ReplayDeco} {ns : List StrandStart} {p : MacroState}
    (hns : ∀ x lab, positionLabel p x = some lab → (lab ∈ ns ↔ Dd.NodeStarted NT p lab)) (q : ℕ × Bool) (i : ℕ) :
    portResetL ns p q i = portReset NT Dd p q i := by
  unfold portResetL portReset
  congr 1
  refine decide_eq_decide.mpr ⟨fun h lab hlab => ?_, fun h lab hlab => ?_⟩
  · exact fun hst => h lab hlab ((hns _ lab (Option.mem_def.mp hlab)).mpr hst)
  · exact fun hn => h lab hlab ((hns _ lab (Option.mem_def.mp hlab)).mp hn)

/-! ## The listed starts with their representatives -/

/-- The starts at the coupon nodes with their places, the reset reads given by a list of labels. -/
def couponPortStartsR (ns : List StrandStart) (p : MacroState) : List (CEnd × StartRep) :=
  (List.range p.1.2.2.length).flatMap fun v =>
    match (vertexAt p v).1 with
    | .inl _ => (List.range (vertexAt p v).2.length).flatMap fun k =>
        ((List.range (portLen p (portOf p v k))).filter fun i =>
          portDir p (portOf p v k) i || portResetL ns p (portOf p v k) i).map fun i => (.term v k i, portRep p v k i)
    | .inr _ => []

/-- The reset reads at the owners with their places, the reset reads given by a list of labels. -/
def readStartsR (ns : List StrandStart) (p : MacroState) : List (CEnd × StartRep) :=
  (List.range p.1.2.2.length).flatMap fun v =>
    match (vertexAt p v).1 with
    | .inr _ => (List.range (vertexAt p v).2.length).flatMap fun k =>
        (((portReadsOf p v k).filter fun iv => portResetL ns p (portOf p v k) iv.1).filter fun iv =>
          !portDir p (portOf p v k) iv.1).map fun iv => (exposedEnd p v k iv.1, portRep p v k iv.1)
    | .inl _ => []

/-- **The starting ends with representatives of their strands**: the starts at the coupon nodes and the reset reads at
the owners at their places, the cuts of the circles and the free legs with the representatives given. -/
def startsRepList (ns : List StrandStart) (p : MacroState) (cutsR : List ((ℕ × ℕ) × StartRep))
    (legsR : List (CEnd × StartRep)) : List (CEnd × StartRep) :=
  couponPortStartsR ns p ++ readStartsR ns p ++ cutsR.map (fun c => (CEnd.own c.1 false, c.2)) ++ legsR

section Lists

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {Dd : ReplayDeco}
  {ns : List StrandStart} {p : MacroState}
  (hns : ∀ x lab, positionLabel p x = some lab → (lab ∈ ns ↔ Dd.NodeStarted NT p lab))
include hns

/-- The coupon port starts with their representatives project to the coupon port starts. -/
theorem map_fst_couponPortStartsR : (couponPortStartsR ns p).map Prod.fst = couponPortStarts NT Dd p := by
  unfold couponPortStartsR couponPortStarts
  rw [List.map_flatMap]
  refine List.flatMap_congr fun v _ => ?_
  cases (vertexAt p v).1 with
  | inl l =>
      simp only [List.map_flatMap, List.map_map, portResetL_eq hns]
      rfl
  | inr r => rfl

/-- The read starts with their representatives project to the read starts. -/
theorem map_fst_readStartsR : (readStartsR ns p).map Prod.fst = readStarts NT Dd p := by
  unfold readStartsR readStarts portResetsOf
  rw [List.map_flatMap]
  refine List.flatMap_congr fun v _ => ?_
  cases (vertexAt p v).1 with
  | inl l => rfl
  | inr r =>
      simp only [List.map_flatMap, List.map_map, portResetL_eq hns]
      rfl

/-- **The starting ends of the list with representatives are the listed starting ends**, the reset reads given by the
labels the nodes start. -/
theorem map_fst_startsRepList (cutsR : List ((ℕ × ℕ) × StartRep)) (legsR : List (CEnd × StartRep)) :
    (startsRepList ns p cutsR legsR).map Prod.fst =
      startsList NT Dd p (cutsR.map Prod.fst) (legsR.map Prod.fst) := by
  simp only [startsRepList, startsList, cutStartsOf, List.map_append, map_fst_couponPortStartsR hns,
    map_fst_readStartsR hns, List.map_map]
  rfl

end Lists

/-! ## The letter and the start at a terminal state -/

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}

/-- **The replayed word of a ribbon in the decorated replay program**: its letters are the letters of the drawing and
its labelled letters are the replay of the starts read through their letters, when the replay of the starts
reproduces the ribbons. -/
theorem replayLetters_terminal (hF : SegFacts listOne tsrc p) {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) :
    ((realProgram p).word (tableAddr' (labelTable p).2 e)).map Prod.fst = macroWord p.1 e ∧
    ((realProgram p).word (tableAddr' (labelTable p).2 e)).map DecoLetter.erase =
      (replayWord p e).map (startLetterAt (startLetter p)) := by
  refine ⟨?_, word_realProgram p e⟩
  have h := ribbonLetters_of_history hF.history he
  have hw := word_wrapperAddr p [] he
  rw [List.append_nil] at hw
  rw [hw] at h
  exact h

/-- **The word of a ribbon in the program of the decorated replay** is the word of the replayed program at the
ribbon. -/
theorem ribbonWord_terminal {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) :
    ((termDeco NT listOne tsrc rail p).prog p).word ((termDeco NT listOne tsrc rail p).addrOf p e) =
      (realProgram p).word (tableAddr' (labelTable p).2 e) := by
  show (compressDeco (derivedProg _) wrapperAddr p).word (wrapperAddr p e) = _
  obtain ⟨extra, hx⟩ := prog_eq_ribbonProgram_append (fun _ => terminalDatum listOne tsrc rail NT p) p
  rw [hx, word_wrapperAddr p extra he]

/-- **The replayed word of a ribbon has one letter per letter of the ribbon.** -/
theorem length_replayWord (hF : SegFacts listOne tsrc p) {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) :
    (replayWord p e).length = (macroWord p.1 e).length := by
  obtain ⟨hlet, hlab⟩ := replayLetters_terminal hF he
  have h1 := congrArg List.length hlet
  have h2 := congrArg List.length hlab
  simp only [List.length_map] at h1 h2
  rw [← h2, h1]

/-- **The letter and the start at an end of a coupon node** are its letter in the word program of the state and its
label at its place in the replay of the starts. -/
theorem startLetter_term_terminal (hF : SegFacts listOne tsrc p) {v k i : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k)) :
    startLetterOf p (.term v k i) (portRep p v k i) =
      ((endLetter (termDeco NT listOne tsrc rail p) p (.term v k i)).1,
        (endLetter (termDeco NT listOne tsrc rail p) p (.term v k i)).2.1) := by
  have he := port_mem_ribbons hF hv hk
  have hw := ribbonWord_terminal (NT := NT) (listOne := listOne) (tsrc := tsrc) (rail := rail) he
  obtain ⟨hlet, hlab⟩ := replayLetters_terminal hF he
  set W := (realProgram p).word (tableAddr' (labelTable p).2 (portOf p v k).1) with hW
  have hlenW : W.length = portLen p (portOf p v k) := by
    have := congrArg List.length hlet
    simpa [portLen] using this
  have hlenR : (replayWord p (portOf p v k).1).length = portLen p (portOf p v k) := by
    have := congrArg List.length hlab
    simp only [List.length_map] at this
    rw [← this, hlenW]
  have hiW : i < W.length := by rw [hlenW]; exact hi
  -- the letter and the label of the replayed word at a position
  have hat : ∀ j (hj : j < W.length), W[j].1 = (macroWord p.1 (portOf p v k).1).getD j (0, false) ∧
      W[j].2.1 = (positionLabel p ((portOf p v k).1, j)).getD (0, 0) := by
    intro j hj
    have hjR : j < (replayWord p (portOf p v k).1).length := by rw [hlenR, ← hlenW]; exact hj
    have h1 := congrArg (fun l => l[j]?) hlet
    have h2 := congrArg (fun l => l[j]?) hlab
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at h1 h2
    rw [List.getElem?_eq_getElem hjR, Option.map_some, Option.some.injEq] at h2
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, ← h1]
      rfl
    · have h3 := congrArg Prod.snd h2
      simp only [DecoLetter.erase, startLetterAt] at h3
      unfold positionLabel
      rw [show replayRecord (startsLabelled p.strands) p.wiring (portOf p v k).1 = replayWord p (portOf p v k).1
        from rfl, List.getElem?_eq_getElem hjR, Option.map_some, Option.getD_some, h3]
  unfold startLetterOf endRawLetter repStart portRep endLetter portLetter
  simp only [decoWordAt]
  rw [hw]
  cases hb : (portOf p v k).2
  · obtain ⟨a1, a2⟩ := hat i hiW
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, ribbonPos, hb, List.getD_eq_getElem _ _ hiW]
    rw [a1, a2]
  · have hj : portLen p (portOf p v k) - 1 - i < W.length := by rw [hlenW]; omega
    obtain ⟨a1, a2⟩ := hat _ hj
    have hidx : i < (W.reverse.map DecoLetter.dual).length := by simpa using hiW
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ribbonPos, hb, List.getD_eq_getElem _ _ hidx,
      List.getElem_map, List.getElem_reverse]
    have hidx2 : W.length - 1 - i = portLen p (portOf p v k) - 1 - i := by rw [hlenW]
    simp only [hidx2, DecoLetter.dual]
    rw [a1, a2]

/-- **The labels of the ports of a node have one entry per letter.** -/
theorem length_portLabels (hF : SegFacts listOne tsrc p) {q : ℕ × Bool} (hq : q.1 ∈ p.1.2.1.map Prod.fst) :
    (portLabels p q).length = portLen p q := by
  have h := length_replayWord hF hq
  unfold portLabels portLen
  split_ifs
  · simp only [dualLabels, List.length_reverse, List.length_map]
    exact h
  · simp only [List.length_map]
    exact h

/-- **The label of a port at a position is the label of its place in the replay of the starts.** -/
theorem portLabels_label (hF : SegFacts listOne tsrc p) {q : ℕ × Bool} (hq : q.1 ∈ p.1.2.1.map Prod.fst) {i : ℕ}
    (hi : i < portLen p q) :
    ((portLabels p q)[i]?).map (fun z : LabelSeg => z.1) =
      some (some ((positionLabel p (q.1, ribbonPos p q i)).getD (0, 0))) := by
  have hlenR : (replayWord p q.1).length = portLen p q := length_replayWord hF hq
  have hpos : ribbonPos p q i < (replayWord p q.1).length := by
    rw [hlenR]
    unfold ribbonPos
    split_ifs <;> omega
  have hlab' : positionLabel p (q.1, ribbonPos p q i) = some ((replayWord p q.1)[ribbonPos p q i]'hpos).2 := by
    unfold positionLabel
    rw [show replayRecord (startsLabelled p.strands) p.wiring q.1 = replayWord p q.1 from rfl,
      List.getElem?_eq_getElem hpos, Option.map_some]
  rw [hlab', Option.getD_some]
  have hP : portLabels p q = if q.2 then dualLabels ((replayWord p q.1).map fun t => ((some t.2, !t.1.2, !t.1.2) :
      LabelSeg)) else (replayWord p q.1).map fun t => ((some t.2, !t.1.2, !t.1.2) : LabelSeg) := rfl
  rw [hP]
  cases hb : q.2
  · have hi' : i < (replayWord p q.1).length := by rw [hlenR]; exact hi
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some]
    simp [ribbonPos, hb]
  · have hj : portLen p q - 1 - i < (replayWord p q.1).length := by rw [hlenR]; omega
    have hlen2 : (((replayWord p q.1).map fun t => ((some t.2, !t.1.2, !t.1.2) : LabelSeg)).map LabelSeg.dual).length =
        portLen p q := by simp [hlenR]
    simp only [↓reduceIte, dualLabels]
    rw [List.getElem?_reverse (by rw [hlen2]; exact hi), hlen2]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, LabelSeg.dual]
    simp [ribbonPos, hb]

/-- **The letter and the start at an end of an owner at a port position** are its recipe letter and the label of the
place of the port in the replay of the starts: the segment of the letter is the letter node of the port there. -/
theorem startLetter_own_terminal (hF : SegFacts listOne tsrc p) (hPF : PortFacts listOne tsrc p) {v k i : ℕ}
    (hv : v < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p v).1 = .inr r) (hk : k < (vertexAt p v).2.length)
    (hi : i < portLen p (portOf p v k)) :
    startLetterOf p (exposedEnd p v k i) (portRep p v k i) =
      ((endLetter (termDeco NT listOne tsrc rail p) p (exposedEnd p v k i)).1,
        (endLetter (termDeco NT listOne tsrc rail p) p (exposedEnd p v k i)).2.1) := by
  obtain ⟨hlt, hee⟩ := exposedEnd_owner hPF hv hr hk hi
  rw [hee]
  have hvm := vertexAt_mem p hv
  have hltP : portOffset p v k + i < (r.tgtPos p.1.1).length := by simpa [Expr.tgtEnds] using hlt
  have hte : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] =
      (((r.tgtPos p.1.1)[portOffset p v k + i]).1, !((r.tgtPos p.1.1)[portOffset p v k + i]).2) := by
    simp [Expr.tgtEnds]
  rw [hte]
  set yb := (r.tgtPos p.1.1)[portOffset p v k + i] with hyb
  have hyp : yb.1 ∈ Expr.positions p.1.1 r := Expr.mem_positions_of_tgtPos p.1.1 (List.getElem_mem hltP)
  have hya : yb.1.1 ∈ r.addresses := Expr.addr_of_mem_positions p.1.1 hyp
  have hw : yb.1.1 ∈ recipeAddrs p := recipeAddrs_of_owner hvm hr hya
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hyp
  have hyj : yb.1.2 < (p.1.1.word yb.1.1).length := by
    obtain ⟨h1, h2⟩ := (Expr.mem_posWord p.1.1).mp hxa
    rw [h1]
    exact h2
  -- the word of the recipe address in the program of the decorated replay
  have hword := word_prog_derivedRa NT (fun _ => terminalDatum listOne tsrc rail NT p) p hw
  have hsegs : (terminalDatum listOne tsrc rail NT p).segs yb.1.1 = (Expr.posWord p.1.1 yb.1.1).map fun x =>
      ((letterKey listOne tsrc p (vertexAt p v) r x).1, (letterKey listOne tsrc p (vertexAt p v) r x).2.1,
        (letterKey listOne tsrc p (vertexAt p v) r x).2.2, rkTerminal listOne tsrc p x.1 x.2) := by
    simp only [terminalDatum, terminalSegs, addrOwner_eq hF.nodup hvm hr hya, hr]
  set WD := ((termDeco NT listOne tsrc rail p).prog p).word ((termDeco NT listOne tsrc rail p).raOf p yb.1.1)
    with hWD
  have hlenWD : WD.length = (p.1.1.word yb.1.1).length := by
    have := congrArg List.length hword
    simp only [List.length_map] at this
    rw [show ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).word
      (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p yb.1.1) = WD from rfl] at this
    rw [this, recipeLabelled, List.length_map, List.length_zipIdx]
  have hjW : yb.1.2 < WD.length := by rw [hlenWD]; exact hyj
  have hat := congrArg (fun l => l[yb.1.2]?) hword
  rw [show ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).word
    (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p yb.1.1) = WD from rfl, List.getElem?_map,
    List.getElem?_eq_getElem hjW, Option.map_some, recipeLabelled, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hyj, Option.map_some, Option.map_some, Option.some.injEq] at hat
  dsimp only at hat
  simp only [Nat.zero_add] at hat
  rw [hsegs, List.getElem?_map, Expr.getElem?_posWord p.1.1 hyj, Option.map_some, Option.map_some,
    Option.getD_some] at hat
  -- the segment of the letter is the letter node of the port at its place
  have hkey := congrArg (fun l => l[portOffset p v k + i]?) (tgtKeys_terminal hF hvm hr)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hltP, Option.map_some] at hkey
  have hPZ : portOffset p v k + i < (portSegsZero p (vertexAt p v)).length := by
    have := congrArg List.length (tgtKeys_terminal (listOne := listOne) (tsrc := tsrc) hF hvm hr)
    simp only [List.length_map] at this
    rw [← this]
    exact hltP
  rw [List.getElem?_eq_getElem hPZ, Option.map_some, Option.some.injEq] at hkey
  have hkey1 : (letterKey listOne tsrc p (vertexAt p v) r yb.1).1 = ((portSegsZero p (vertexAt p v))[portOffset p v k +
      i]'hPZ).1 := by
    have := congrArg (fun z : ℕ × Bool × Bool => z.1) hkey
    simp only [segKey] at this
    rw [hyb]
    split_ifs at this <;> exact this
  -- the label of the port at its place
  have hlab := congrArg (fun l => l[portOffset p v k + i]?) (portLabels_eq_portSegsZero hF.wf hvm)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hPZ, Option.map_some] at hlab
  have hq : (vertexAt p v).2[k]? = some (portOf p v k) := by
    rw [portOf_eq p hk]
    exact List.getElem?_eq_getElem hk
  have hrib := port_mem_ribbons hF hv hk
  have hpl := portLabels_label hF hrib hi
  obtain ⟨z, hz, hzl⟩ := Option.map_eq_some_iff.mp hpl
  have hflat := getElem?_flatMap_runIndex (portLabels p) (vertexAt p v).2 k i _ hq hz
  have hoff : (((vertexAt p v).2.take k).map fun a => (portLabels p a).length).sum = portOffset p v k := by
    unfold portOffset
    congr 1
    refine List.map_congr_left fun a ha => ?_
    exact length_portLabels hF (hF.wf.ports _ hvm a (List.mem_of_mem_take ha))
  rw [hoff, hlab, Option.some.injEq] at hflat
  have hnl : nodeLabel p ((portSegsZero p (vertexAt p v))[portOffset p v k + i]'hPZ).1 =
      (positionLabel p ((portOf p v k).1, ribbonPos p (portOf p v k) i)).getD (0, 0) := by
    have := congrArg (fun z : LabelSeg => z.1) hflat
    simp only at this
    rw [hzl] at this
    exact Option.some.inj this
  -- the letter and the start
  have hend : endLetter (termDeco NT listOne tsrc rail p) p (.own yb.1 (!yb.2)) = WD[yb.1.2] := by
    change WD.getD yb.1.2 ((0, false), (0, 0), []) = WD[yb.1.2]
    exact List.getD_eq_getElem _ _ hjW
  rw [hend]
  have h1 := congrArg Prod.fst hat
  have h2 := congrArg Prod.snd hat
  simp only [DecoLetter.erase, Prod.mk.eta] at h1 h2
  unfold startLetterOf endRawLetter repStart portRep
  refine Prod.ext ?_ ?_
  · show Expr.letterOf p.1.1 yb.1 = WD[yb.1.2].1
    rw [h1]
    unfold Expr.letterOf
    rw [List.getD_eq_getElem _ _ hyj]
  · show (positionLabel p ((portOf p v k).1, ribbonPos p (portOf p v k) i)).getD (0, 0) = WD[yb.1.2].2.1
    rw [h2, hkey1, hnl]

/-- **The letters and the starts at the listed starts at the ports** (Lemma 14.34): at a terminal
state, at every start of
a coupon node and at every reset read at an owner, the letter and the start computed from the place of the end are those
of the decorated program, whatever the list of labels. -/
theorem startLetterOf_portStarts (hF : SegFacts listOne tsrc p) (hPF : PortFacts listOne tsrc p)
    {ns : List StrandStart} {sr : CEnd × StartRep} (hsr : sr ∈ couponPortStartsR ns p ++ readStartsR ns p) :
    startLetterOf p sr.1 sr.2 =
      ((endLetter (termDeco NT listOne tsrc rail p) p sr.1).1,
        (endLetter (termDeco NT listOne tsrc rail p) p sr.1).2.1) := by
  rcases List.mem_append.mp hsr with h | h
  · unfold couponPortStartsR at h
    obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp h
    split at hm
    · obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact startLetter_term_terminal hF (List.mem_range.mp hv) (List.mem_range.mp hk)
        (List.mem_range.mp (List.mem_filter.mp hi).1)
    · simp at hm
  · unfold readStartsR at h
    obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp h
    split at hm
    · rename_i r hr
      obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hm
      obtain ⟨-, hlt, -⟩ := mem_readList_iff.mp (List.mem_filter.mp (List.mem_filter.mp hiv).1).1
      exact startLetter_own_terminal hF hPF (List.mem_range.mp hv) hr (List.mem_range.mp hk) hlt
    · simp at hm

end Terminal

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The letters and the starts at the listed starts at the ports of the route** (Lemma 14.34): at the respelled
terminal state, under the hypotheses of `routeDeco_laws`, for the decorated replay of the route. -/
theorem startLetterOf_portStarts_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {ns : List StrandStart} {sr : CEnd × StartRep}
    (hsr : sr ∈ couponPortStartsR ns (respellState p) ++ readStartsR ns (respellState p)) :
    startLetterOf (respellState p) sr.1 sr.2 =
      ((endLetter (routeDeco X p) (respellState p) sr.1).1, (endLetter (routeDeco X p) (respellState p) sr.1).2.1) := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  exact startLetterOf_portStarts hB.segs (portFacts_terminal hB.segs hB.opp hB.ports hB.once) hsr

end Route

end CutGraph

end SymPlGH.Record.Direct
