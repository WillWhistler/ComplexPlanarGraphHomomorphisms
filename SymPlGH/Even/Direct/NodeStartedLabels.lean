module

public import SymPlGH.Even.Direct.Cut.CutStartLetters
public import SymPlGH.Even.Direct.TerminalNodeStarted

/-!
# The labels the nodes start, from their sources

Lemma 14.34 (one start is chosen, every further start equals its transported slot; a start reader is applied
after the stored state, directly on the indicated letter) and Lemma 14.37 (the leg of a
decoder continues the strand of its rail).

The read of a label that a node starts continues its strand (`ReplayDeco.NodeStarted`, `ReplayDeco.resetRun`). The
labels the nodes start are listed without the decorated program (`nodeStartedLabels`), from the state and the free legs
of the coupons inside the owners with the representatives of their strands:

* **at the coupon nodes off list `1`** (`couponStartLabels`): the labels of the places of their leaving positions in the
  replay of the starts;
* **at the owners** (`legStartLabels`): the starts of the representatives on a ribbon of the free legs at which a coupon
  of the recipe starts a strand read by a start variable (`startEndAt`): the end inside a table of list `1` of a fresh
  output or of an input read at its input, and the end inside an occurrence of an output letter, the leg of a decoder
  excepted.

At a terminal state, when the free legs are listed with representatives giving their starts, a label carried by a
letter of the drawing is listed exactly when a node starts it (`mem_nodeStartedLabels_terminal`): the letters of the
cuts carry fresh labels; the strand of a start of an owner meeting the drawing meets a port, so it is off the rails, and
its free end inside its coupon is a free leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The lists -/

section Lists

variable {n : ℕ} {S : CouponSignature n} (NT : NodeTables S)

/-- **The labels at the leaving positions of the coupon nodes off list `1`** (Lemma 14.34): a coupon node not of list
`1` starts the strands of its leaving letters, which carry the labels of their places in the replay of the starts. -/
def couponStartLabels (p : MacroState) : List StrandStart :=
  p.1.2.2.flatMap fun v => match v.1 with
    | .inl l => if NT.listOne l then [] else v.2.flatMap fun q =>
        ((List.range (portLen p q)).filter fun i => portDir p q i).filterMap fun i =>
          positionLabel p (q.1, ribbonPos p q i)
    | .inr _ => []

/-- **An end at which a coupon `(l, s, t)` of a recipe starts a strand read by a start variable**
(Lemmas 14.34 and 14.37): at a table of list `1`, the end inside the table of a fresh output or of an input read at its
input; at an occurrence, the end inside it of an output letter, the last one at a decoder with a leg excepted. -/
def startEndAt (p : MacroState) (c : ℕ × ℕ × ℕ) : CEnd → Bool
  | .own x b =>
      if NT.listOne c.1 then
        (!b && decide (x.1 = c.2.2) &&
          (NT.freshFlags c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length).getD x.2 false) ||
        (b && decide (x.1 = c.2.1) &&
          (NT.inFlags c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length).getD x.2 false)
      else
        !b && decide (x.1 = c.2.2) && match NT.occOf c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) with
          | some k => !((decoderLeg NT p.1.1 c.1 c.2.2 k).isSome && decide (x.2 + 1 = (p.1.1.word c.2.2).length))
          | none => false
  | .term _ _ _ => false

/-- **The label of a free leg at a coupon**: the start of its representative on a ribbon, when the coupon starts a
strand read by a start variable at the leg. -/
def legLabelAt (p : MacroState) (c : ℕ × ℕ × ℕ) (sr : CEnd × StartRep) : Option StrandStart :=
  match sr.2 with
  | .port e j => if startEndAt NT p c sr.1 then some (repStart p (.port e j)) else none
  | .virt _ => none

/-- **The labels the owners start, from the free legs** (Lemma 14.34): at every coupon of every owner
recipe, the start of the representative on a ribbon of every free leg at which the coupon starts a strand read by a
start variable. -/
def legStartLabels (p : MacroState) (legsR : List (CEnd × StartRep)) : List StrandStart :=
  p.1.2.2.flatMap fun v => match v.1 with
    | .inr r => (recipeTriples r).flatMap fun c => legsR.filterMap (legLabelAt NT p c)
    | .inl _ => []

/-- **The labels the nodes start, from their sources** (Lemma 14.34): at the coupon nodes off list `1` and at
the owners. -/
def nodeStartedLabels (p : MacroState) (legsR : List (CEnd × StartRep)) : List StrandStart :=
  couponStartLabels NT p ++ legStartLabels NT p legsR

/-- **The reset starts from a list of labels** (Lemma 14.34): the representative starts whose labels are not listed. -/
def resetStartsOf (ns : List StrandStart) (p : MacroState) : List StrandStart :=
  (labelStarts p).filter fun s => decide (∀ lab ∈ positionLabel p s, lab ∉ ns)

end Lists

/-! ## The ports at a terminal state -/

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}

/-- **The places of a port are its positions on the ribbon**, reflected at a dual port. -/
theorem getElem?_portPlaces {q : ℕ × Bool} {i : ℕ} (hi : i < portLen p q) :
    (portPlaces p q)[i]? = some (q.1, ribbonPos p q i) := by
  have hi' : i < (macroWord p.1 q.1).length := hi
  unfold portPlaces ribbonPos portLen
  cases hq : q.2
  · simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_map, List.getElem?_range hi', Option.map_some]
  · simp only [↓reduceIte]
    rw [List.getElem?_reverse (by simpa using hi'), List.length_map, List.length_range, List.getElem?_map,
      List.getElem?_range (by omega), Option.map_some]

/-- **The direction of a port position is the direction of its labelled segment** in the replay of the starts. -/
theorem portLabels_dir (hF : SegFacts listOne tsrc p) {q : ℕ × Bool} (hq : q.1 ∈ p.1.2.1.map Prod.fst) {i : ℕ}
    (hi : i < portLen p q) : ((portLabels p q)[i]?).map (fun z : LabelSeg => z.2.2) = some (portDir p q i) := by
  have hlenR : (replayWord p q.1).length = portLen p q := length_replayWord hF hq
  have hP : portLabels p q = if q.2 then dualLabels ((replayWord p q.1).map fun t => ((some t.2, !t.1.2, !t.1.2) :
      LabelSeg)) else (replayWord p q.1).map fun t => ((some t.2, !t.1.2, !t.1.2) : LabelSeg) := rfl
  rw [hP]
  unfold portDir
  cases hb : q.2
  · have hi' : i < (replayWord p q.1).length := by rw [hlenR]; exact hi
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
      List.getD_eq_getElem _ _ hi']
  · have hj : portLen p q - 1 - i < (replayWord p q.1).length := by rw [hlenR]; omega
    have hlen2 : (((replayWord p q.1).map fun t => ((some t.2, !t.1.2, !t.1.2) : LabelSeg)).map
        LabelSeg.dual).length = portLen p q := by simp [hlenR]
    simp only [↓reduceIte, dualLabels]
    rw [List.getElem?_reverse (by rw [hlen2]; exact hi), hlen2]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, LabelSeg.dual,
      List.getD_eq_getElem _ _ hj, Bool.not_not]

/-- **A segment of a port of a terminal state** is its letter at its position: the label of the letter is the label of
its place in the replay of the starts, and its direction is the direction of the position. -/
theorem portSeg_terminal (hF : SegFacts listOne tsrc p) {q : ℕ × Bool} (hq : q.1 ∈ p.1.2.1.map Prod.fst) {i : ℕ}
    {s : ℕ × Bool × Bool × ℕ} (hs : ((termDeco NT listOne tsrc rail p).portSegs p q)[i]? = some s) :
    i < portLen p q ∧ s.2.2.1 = portDir p q i ∧
      positionLabel p (q.1, ribbonPos p q i) = some (nodeLabel p s.1) := by
  have hqr := (portSegs_getElem? NT (fun _ => terminalDatum listOne tsrc rail NT p) p q hs).1
  have hlen := length_portSegs_terminal' (NT := NT) (rail := rail) hF hq
  have hi : i < portLen p q := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hs).1
  have hlab : (portLabels p q)[i]? = some ((some (nodeLabel p s.1), s.2.1, s.2.2.1) : LabelSeg) := by
    rw [portLabels_eq_portSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p hqr, List.getElem?_map, hs]
    rfl
  refine ⟨hi, ?_, ?_⟩
  · have h := portLabels_dir hF hq hi
    rw [hlab] at h
    exact Option.some.inj h
  · have h := portLabels_label hF hq hi
    rw [hlab] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hpos : ribbonPos p q i < (replayWord p q.1).length := by
      rw [length_replayWord hF hq]
      have hpl : portLen p q = (macroWord p.1 q.1).length := rfl
      unfold ribbonPos
      split_ifs <;> omega
    have hsome : positionLabel p (q.1, ribbonPos p q i) = some ((replayWord p q.1)[ribbonPos p q i]'hpos).2 := by
      unfold positionLabel
      rw [show replayRecord (startsLabelled p.strands) p.wiring q.1 = replayWord p q.1 from rfl,
        List.getElem?_eq_getElem hpos, Option.map_some]
    rw [hsome] at h ⊢
    rw [h]
    rfl

end Ports

/-! ## The coupon nodes -/

section Coupons

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}

/-- A coupon start label is a label read at a port of a coupon node not of list one. -/
theorem mem_couponStartLabels {lab : StrandStart} :
    lab ∈ couponStartLabels NT p ↔ ∃ v ∈ p.1.2.2, ∃ l, v.1 = .inl l ∧ NT.listOne l = false ∧ ∃ q ∈ v.2,
      ∃ i < portLen p q, portDir p q i = true ∧ positionLabel p (q.1, ribbonPos p q i) = some lab := by
  unfold couponStartLabels
  constructor
  · intro h
    obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp h
    split at hm
    · rename_i l hl
      split_ifs at hm with hl1
      · exact absurd hm List.not_mem_nil
      · obtain ⟨q, hq, hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨i, hi, hil⟩ := List.mem_filterMap.mp hm
        obtain ⟨hir, hid⟩ := List.mem_filter.mp hi
        exact ⟨v, hv, l, hl, by simpa using hl1, q, hq, i, List.mem_range.mp hir, hid, hil⟩
    · exact absurd hm List.not_mem_nil
  · rintro ⟨v, hv, l, hl, hl1, q, hq, i, hi, hid, hil⟩
    refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
    rw [hl]
    simp only [hl1, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨q, hq, List.mem_filterMap.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, hid⟩,
      hil⟩⟩

/-- **The labels at the leaving positions of the coupon nodes off list `1` are started by them**, at a terminal
state. -/
theorem nodeStarted_of_couponStartLabels (hF : SegFacts listOne tsrc p) {lab : StrandStart}
    (h : lab ∈ couponStartLabels NT p) : (termDeco NT listOne tsrc rail p).NodeStarted NT p lab := by
  obtain ⟨v, hv, l, hl, hl1, q, hq, i, hi, hid, hil⟩ := mem_couponStartLabels.mp h
  have hq1 : q.1 ∈ p.1.2.1.map Prod.fst := hF.wf.ports v hv q hq
  have hlen := length_portSegs_terminal' (NT := NT) (rail := rail) hF hq1
  obtain ⟨s, hs⟩ : ∃ s, ((termDeco NT listOne tsrc rail p).portSegs p q)[i]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hi)⟩
  obtain ⟨-, hsd, hsl⟩ := portSeg_terminal (NT := NT) (rail := rail) hF hq1 hs
  rw [hil, Option.some.injEq] at hsl
  have hunit := len_portSegs_terminal (NT := NT) (rail := rail) (p := p) q s (List.mem_of_getElem? hs)
  obtain ⟨t, ht⟩ : ∃ t, t ∈ decoWordAt ((termDeco NT listOne tsrc rail p).prog p) s.1 s.2.1 := by
    have hl : (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) s.1 s.2.1).length = 1 := by
      rw [length_decoWordAt]
      exact hunit
    exact List.exists_mem_of_length_pos (by omega)
  have htl := label_portSeg (NT := NT) (fun _ => terminalDatum listOne tsrc rail NT p) (List.mem_of_getElem? hs) ht
  refine ⟨v, hv, List.mem_map.mpr ⟨t, ?_, by rw [htl, hsl]⟩⟩
  unfold ReplayDeco.startLetters
  rw [hl]
  simp only [hl1, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨q, hq, List.mem_flatMap.mpr ⟨s, List.mem_filter.mpr ⟨List.mem_of_getElem? hs,
    by simpa [← hid] using hsd⟩, ht⟩⟩

/-- **A start letter of a coupon node of a terminal state carries the label of a leaving position of its ports.** -/
theorem couponStartLabels_of_startLetter (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {l : ℕ}
    (hl : v.1 = .inl l) (hl1 : NT.listOne l = false) {q : ℕ × Bool} (hq : q ∈ v.2) {s : ℕ × Bool × Bool × ℕ}
    (hs : s ∈ (termDeco NT listOne tsrc rail p).portSegs p q) (hsd : s.2.2.1 = true) {t : DecoLetter}
    (ht : t ∈ decoWordAt ((termDeco NT listOne tsrc rail p).prog p) s.1 s.2.1) :
    t.2.1 ∈ couponStartLabels NT p := by
  have hq1 : q.1 ∈ p.1.2.1.map Prod.fst := hF.wf.ports v hv q hq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨hil, hid, hsl⟩ := portSeg_terminal (NT := NT) (rail := rail) hF hq1 hi
  have htl := label_portSeg (NT := NT) (fun _ => terminalDatum listOne tsrc rail NT p) hs ht
  exact mem_couponStartLabels.mpr ⟨v, hv, l, hl, hl1, q, hq, i, hil, by rw [← hid, hsd], by rw [hsl, htl]⟩

end Coupons

/-! ## The owners -/

section Owners

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState} {X : CompressedExpansion R.signature}
  {carries : Fin R.signature.coupons → Bool} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
  {chartL stripL : ℕ → Bool}

/-- **An end at which a coupon starts a strand read by a start variable** is the end inside a table of a fresh output
or of an input read at its input, or the end inside an occurrence of an output letter, not the leg of a decoder. -/
theorem startEndAt_cases {c : ℕ × ℕ × ℕ} {x : ℕ × ℕ} {b : Bool} (h : startEndAt NT p c (.own x b) = true) :
    (NT.listOne c.1 = true ∧ b = false ∧ x.1 = c.2.2 ∧
      (NT.freshFlags c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length).getD x.2 false = true) ∨
    (NT.listOne c.1 = true ∧ b = true ∧ x.1 = c.2.1 ∧
      (NT.inFlags c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length).getD x.2 false = true) ∨
    (NT.listOne c.1 = false ∧ b = false ∧ x.1 = c.2.2 ∧ ∃ k, NT.occOf c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some
        k ∧
      ¬ ((decoderLeg NT p.1.1 c.1 c.2.2 k).isSome ∧ x.2 + 1 = (p.1.1.word c.2.2).length)) := by
  simp only [startEndAt] at h
  by_cases hl : NT.listOne c.1 = true
  · simp only [hl, ↓reduceIte] at h
    cases b <;> simp_all
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    right; right
    cases hk : NT.occOf c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) with
    | none => simp [hk] at h
    | some k =>
        rw [hk] at h
        cases b
        · refine ⟨by simpa using hl, rfl, ?_⟩
          simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h
          refine ⟨h.1, k, rfl, fun hc => ?_⟩
          simp_all
        · simp at h

/-- The direction of a letter at an end at which its strand does not leave it. -/
theorem labOf_dir_of_endOut {lab : ℕ → List LabelSeg} {x : ℕ × ℕ} {b : Bool} (h : Expr.endOut lab (x, b) = false) :
    (Expr.labOf lab x).2.2 = !b := by
  unfold Expr.endOut at h
  cases hd : (Expr.labOf lab x).2.2 <;> cases b <;> simp_all

/-- **The owner of an address is unique.** -/
theorem owner_unique (hF : SegFacts listOne tsrc p) {v v' : MacroVertex} (hv : v ∈ p.1.2.2) (hv' : v' ∈ p.1.2.2)
    {r r' : Recipe} (hr : v.1 = .inr r) (hr' : v'.1 = .inr r') {a : ℕ} (ha : a ∈ r.addresses)
    (ha' : a ∈ r'.addresses) : v = v' :=
  Option.some.inj ((addrOwner_eq hF.nodup hv hr ha).symm.trans (addrOwner_eq hF.nodup hv' hr' ha'))

/-- **The label of the decorated letter at an end of a letter of an owner recipe** at a terminal state is the label
of its strand. -/
theorem endLetter_label_terminal (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {x : ℕ × ℕ} (hx : x ∈ Expr.positions p.1.1 r) (b : Bool) :
    (endLetter (termDeco NT listOne tsrc rail p) p (.own x b)).2.1 = startLabel listOne tsrc p v r x := by
  have hya : x.1 ∈ r.addresses := Expr.addr_of_mem_positions p.1.1 hx
  have hw : x.1 ∈ recipeAddrs p := recipeAddrs_of_owner hv hr hya
  obtain ⟨a, -, hxa⟩ := List.mem_flatMap.mp hx
  have hyj : x.2 < (p.1.1.word x.1).length := by
    obtain ⟨h1, h2⟩ := (Expr.mem_posWord p.1.1).mp hxa
    rw [h1]
    exact h2
  have hword := word_prog_derivedRa NT (fun _ => terminalDatum listOne tsrc rail NT p) p hw
  have hsegs : (terminalDatum listOne tsrc rail NT p).segs x.1 = (Expr.posWord p.1.1 x.1).map fun y =>
      ((letterKey listOne tsrc p v r y).1, (letterKey listOne tsrc p v r y).2.1,
        (letterKey listOne tsrc p v r y).2.2, rkTerminal listOne tsrc p y.1 y.2) := by
    simp only [terminalDatum, terminalSegs, addrOwner_eq hF.nodup hv hr hya, hr]
  set WD := ((termDeco NT listOne tsrc rail p).prog p).word ((termDeco NT listOne tsrc rail p).raOf p x.1) with hWD
  have hlenWD : WD.length = (p.1.1.word x.1).length := by
    have := congrArg List.length hword
    simp only [List.length_map] at this
    rw [show ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).word
      (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p x.1) = WD from rfl] at this
    rw [this, recipeLabelled, List.length_map, List.length_zipIdx]
  have hjW : x.2 < WD.length := by rw [hlenWD]; exact hyj
  have hat := congrArg (fun l => l[x.2]?) hword
  rw [show ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).prog p).word
    (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p x.1) = WD from rfl, List.getElem?_map,
    List.getElem?_eq_getElem hjW, Option.map_some, recipeLabelled, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hyj, Option.map_some, Option.map_some, Option.some.injEq] at hat
  dsimp only at hat
  simp only [Nat.zero_add] at hat
  rw [hsegs, List.getElem?_map, Expr.getElem?_posWord p.1.1 hyj, Option.map_some, Option.map_some,
    Option.getD_some] at hat
  have h2 := congrArg Prod.snd hat
  simp only [DecoLetter.erase, Prod.mk.eta] at h2
  have hend : endLetter (termDeco NT listOne tsrc rail p) p (.own x b) = WD[x.2] := by
    change WD.getD x.2 ((0, false), (0, 0), []) = WD[x.2]
    exact List.getD_eq_getElem _ _ hjW
  rw [hend, h2]
  rfl

/-- **The letter of a segment of a recipe word at a terminal state** is one letter, carrying the label of its
strand. -/
theorem terminalSeg_single (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) {j : ℕ} (hj : j < (p.1.1.word a).length) :
    ∃ t, decoWordAt ((termDeco NT listOne tsrc rail p).prog p) (letterKey listOne tsrc p v r (a, j)).1
        (letterKey listOne tsrc p v r (a, j)).2.1 = [t] ∧ t.2.1 = startLabel listOne tsrc p v r (a, j) := by
  obtain ⟨-, h2⟩ := terminalSeg_letter (NT := NT) hF (rkTerminal listOne tsrc p)
    (terminalMem listOne tsrc rail NT p) (circleCuts listOne tsrc rail p) hv hr ha hj
  exact List.map_eq_singleton_iff.mp h2

/-- **A fresh output of a table of a recipe leaving it is a start letter** at a terminal state. -/
theorem tableOut_startLetter (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {j : ℕ} (hj : j < (p.1.1.word c.2.2).length)
    (hfr : (NT.freshFlags c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length).getD j false = true)
    (hd : (Expr.labOf (ownerLab listOne tsrc p v) (c.2.2, j)).2.2 = true) :
    ∃ t ∈ (termDeco NT listOne tsrc rail p).tableReadLetters NT p c,
      t.2.1 = startLabel listOne tsrc p v r (c.2.2, j) := by
  have hca := recipeTriples_addresses r c hc
  have hl1 := length_terminalSegs (rail := rail) (NT := NT) hF hv hr hca.1
  have hl2 := length_terminalSegs (rail := rail) (NT := NT) hF hv hr hca.2
  obtain ⟨hg, -⟩ := terminal_segAt (rail := rail) (NT := NT) hF hv hr hca.2 hj
  obtain ⟨t, htw, htl⟩ := terminalSeg_single (NT := NT) (rail := rail) hF hv hr hca.2 hj
  have hout : (termDeco NT listOne tsrc rail p).outSeg p c j = ((termDeco NT listOne tsrc rail p).segsAt p
      ((termDeco NT listOne tsrc rail p).raOf p c.2.2)).getD j (0, false, false, 0) := rfl
  refine ⟨t, ?_, htl⟩
  unfold ReplayDeco.tableReadLetters
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (hl2 ▸ hj), ?_⟩,
    ?_⟩)
  · unfold segFresh segFlags
    rw [hl1, hl2, hfr, hout, hg]
    simp [letterKey_dir, hd]
  · rw [hout, hg, htw]
    exact List.mem_singleton_self t

/-- **An input of a table of a recipe read at its input and leaving it is a start letter** at a terminal state. -/
theorem tableIn_startLetter (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {j : ℕ} (hj : j < (p.1.1.word c.2.1).length)
    (hin : (NT.inFlags c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length).getD j false = true)
    (hd : (Expr.labOf (ownerLab listOne tsrc p v) (c.2.1, j)).2.2 = false) :
    ∃ t ∈ (termDeco NT listOne tsrc rail p).tableReadLetters NT p c,
      t.2.1 = startLabel listOne tsrc p v r (c.2.1, j) := by
  have hca := recipeTriples_addresses r c hc
  have hl1 := length_terminalSegs (rail := rail) (NT := NT) hF hv hr hca.1
  have hl2 := length_terminalSegs (rail := rail) (NT := NT) hF hv hr hca.2
  obtain ⟨hg, -⟩ := terminal_segAt (rail := rail) (NT := NT) hF hv hr hca.1 hj
  obtain ⟨t, htw, htl⟩ := terminalSeg_single (NT := NT) (rail := rail) hF hv hr hca.1 hj
  refine ⟨t, ?_, htl⟩
  unfold ReplayDeco.tableReadLetters
  have hj' : j < ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p c.2.1)).length :=
    hl1 ▸ hj
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj', ?_⟩, ?_⟩)
  · unfold segInFresh segInFlags
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj', Option.map_some, Option.getD_some,
      hl1, hl2, hin, hg]
    simp [letterKey_dir, hd]
  · rw [hg, htw]
    exact List.mem_singleton_self t

/-- Related options are both present or both absent. -/
theorem isSome_eq_of_rel {α β : Type} {r : α → β → Prop} {a : Option α} {b : Option β} (h : Option.Rel r a b) :
    a.isSome = b.isSome := by
  cases h <;> rfl

/-- A list of singletons flattened is the list of their elements. -/
theorem flatMap_singleton_eq {α β : Type} {l : List α} {g : α → List β} {f : α → β} (h : ∀ a ∈ l, g a = [f a]) :
    l.flatMap g = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
      rfl

/-- Dropping the last entry of a mapped range is the mapped shorter range. -/
theorem dropLast_map_range {β : Type} (F : ℕ → β) (n : ℕ) :
    ((List.range n).map F).dropLast = (List.range (n - 1)).map F := by
  cases n with
  | zero => rfl
  | succ n => rw [List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat, Nat.add_sub_cancel]

/-- **The labels of the start letters of an occurrence at a terminal state** are those of the leaving output letters
of the drawing's word at its target, the leg of a decoder excepted: the words of the decorated replay at the recipe
addresses are copies of the drawing's words, with the legs of their decoders. -/
theorem occReadLetters_terminal (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {lab : StrandStart} :
    lab ∈ ((termDeco NT listOne tsrc rail p).occReadLetters NT p c).map (fun t => t.2.1) ↔
      ∃ k, NT.occOf c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some k ∧ ∃ j < (p.1.1.word c.2.2).length,
        (Expr.labOf (ownerLab listOne tsrc p v) (c.2.2, j)).2.2 = true ∧
        ¬ ((decoderLeg NT p.1.1 c.1 c.2.2 k).isSome ∧ j + 1 = (p.1.1.word c.2.2).length) ∧
        lab = startLabel listOne tsrc p v r (c.2.2, j) := by
  have hca := recipeTriples_addresses r c hc
  have hcr1 := copyRel_derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p
    (recipeAddrs_of_owner hv hr hca.1)
  have hcr2 := copyRel_derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p
    (recipeAddrs_of_owner hv hr hca.2)
  have hword1 : ((termDeco NT listOne tsrc rail p).words p).word ((termDeco NT listOne tsrc rail p).raOf p c.2.1) =
      p.1.1.word c.2.1 := hcr1.word
  have hword2 : ((termDeco NT listOne tsrc rail p).words p).word ((termDeco NT listOne tsrc rail p).raOf p c.2.2) =
      p.1.1.word c.2.2 := hcr2.word
  have hleg : ∀ k, (decoderLeg NT ((termDeco NT listOne tsrc rail p).words p) c.1
      ((termDeco NT listOne tsrc rail p).raOf p c.2.2) k).isSome = (decoderLeg NT p.1.1 c.1 c.2.2 k).isSome :=
    fun k => (isSome_eq_of_rel (decoderLeg_copyRel NT hcr2 c.1 k)).symm
  -- the segments of the target, one letter each
  set n := (p.1.1.word c.2.2).length with hn
  set key : ℕ → ℕ × Bool × Bool × ℕ := fun j => ((letterKey listOne tsrc p v r (c.2.2, j)).1,
    (letterKey listOne tsrc p v r (c.2.2, j)).2.1, (letterKey listOne tsrc p v r (c.2.2, j)).2.2,
    rkTerminal listOne tsrc p c.2.2 j) with hkey
  have hsegs : (termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p c.2.2) =
      (List.range n).map key := by
    have h := derivedSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
      (circleCuts listOne tsrc rail p) NT hv hr hca.2
    rw [Expr.posWord, List.map_map] at h
    exact h
  set F : ℕ → DecoLetter × Bool := fun j =>
    ((decoWordAt ((termDeco NT listOne tsrc rail p).prog p) (key j).1 (key j).2.1).headD ((0, false), (0, 0), []),
      (key j).2.2.1) with hF'
  have hsing : ∀ j < n, decoWordAt ((termDeco NT listOne tsrc rail p).prog p) (key j).1 (key j).2.1 =
      [(F j).1] ∧ (F j).1.2.1 = startLabel listOne tsrc p v r (c.2.2, j) := by
    intro j hj
    obtain ⟨t, ht, htl⟩ := terminalSeg_single (NT := NT) (rail := rail) hF hv hr hca.2 hj
    have e : (F j).1 = t := by simp only [hF', hkey, ht, List.headD_cons]
    exact ⟨by rw [e]; exact ht, by rw [e]; exact htl⟩
  have hls : ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p c.2.2)).flatMap
      (fun s => (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) s.1 s.2.1).map fun t => (t, s.2.2.1)) =
      (List.range n).map F := by
    rw [hsegs, List.flatMap_map]
    refine flatMap_singleton_eq fun j hj => ?_
    rw [(hsing j (List.mem_range.mp hj)).1]
    rfl
  have hdir : ∀ j, (F j).2 = (Expr.labOf (ownerLab listOne tsrc p v) (c.2.2, j)).2.2 := fun j => letterKey_dir _ _ _ _
  unfold ReplayDeco.occReadLetters
  rw [hword1, hword2]
  cases hk : NT.occOf c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) with
  | none => simp
  | some k =>
      simp only [hleg k, hls]
      constructor
      · intro hm
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
        obtain ⟨hy, hyd⟩ := List.mem_filter.mp hy
        refine ⟨k, rfl, ?_⟩
        split_ifs at hy with hdl
        · rw [dropLast_map_range] at hy
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          have hj' := List.mem_range.mp hj
          exact ⟨j, by omega, by rw [← hdir]; simpa using hyd, fun h => by omega, (hsing j (by omega)).2⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          have hj' := List.mem_range.mp hj
          exact ⟨j, hj', by rw [← hdir]; simpa using hyd, fun h => hdl h.1, (hsing j hj').2⟩
      · rintro ⟨k', hk', j, hj, hjd, hjl, rfl⟩
        obtain rfl := Option.some.inj hk'
        refine List.mem_map.mpr ⟨(F j).1, List.mem_map.mpr ⟨F j, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩,
          (hsing j hj).2⟩
        · split_ifs with hdl
          · rw [dropLast_map_range]
            exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by have h1 : j + 1 ≠ n := fun h => hjl ⟨hdl, h⟩; omega), rfl⟩
          · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
        · simpa [hdir] using hjd

/-- A leg start label is a label read at a leg of an owner. -/
theorem mem_legStartLabels {legsR : List (CEnd × StartRep)} {lab : StrandStart} :
    lab ∈ legStartLabels NT p legsR ↔ ∃ v ∈ p.1.2.2, ∃ r, v.1 = .inr r ∧ ∃ c ∈ recipeTriples r, ∃ sr ∈ legsR,
      ∃ e j, sr.2 = .port e j ∧ startEndAt NT p c sr.1 = true ∧ lab = repStart p (.port e j) := by
  unfold legStartLabels
  constructor
  · intro h
    obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp h
    rcases hr : v.1 with l | r
    · rw [hr] at hm
      exact absurd hm List.not_mem_nil
    · rw [hr] at hm
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨sr, hsr, hm⟩ := List.mem_filterMap.mp hm
      unfold legLabelAt at hm
      rcases hr2 : sr.2 with ⟨e, j⟩ | y
      · rw [hr2] at hm
        simp only at hm
        split_ifs at hm with hse
        exact ⟨v, hv, r, hr, c, hc, sr, hsr, e, j, hr2, hse, (Option.some.inj hm).symm⟩
      · rw [hr2] at hm
        exact absurd hm (by simp)
  · rintro ⟨v, hv, r, hr, c, hc, sr, hsr, e, j, hr2, hse, rfl⟩
    refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
    rw [hr]
    refine List.mem_flatMap.mpr ⟨c, hc, List.mem_filterMap.mpr ⟨sr, hsr, ?_⟩⟩
    unfold legLabelAt
    rw [hr2]
    simp [hse]

variable (hF : SegFacts listOne tsrc p) (hSF : StartsFacts (termDeco NT listOne tsrc rail p) listOne tsrc rail p)
  {legsR : List (CEnd × StartRep)} (hlegs : ∀ s, s ∈ legsR.map Prod.fst ↔ LegStart listOne tsrc rail p s)
  (hrep : ∀ sr ∈ legsR, repStart p sr.2 = (endLetter (termDeco NT listOne tsrc rail p) p sr.1).2.1)
include hF hSF hlegs hrep

/-- **The label of a free end of an owner carried by a letter of the drawing is listed** when the owner starts a
strand there: the strand meets a port, so it is off the rails; its free end is a free leg, and the representative of
the leg gives its label, a place of a ribbon. -/
theorem legStartLabels_of_freeEnd {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {e₀ : (ℕ × ℕ) × Bool} (he : Expr.FreeEnd p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r e₀)
    {x lab : StrandStart} (hlab : lab = startLabel listOne tsrc p v r e₀.1) (hx : positionLabel p x = some lab)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (htest : startEndAt NT p c (.own e₀.1 e₀.2) = true) :
    lab ∈ legStartLabels NT p legsR := by
  cases hk : portIndex listOne tsrc p.1.1 r e₀.1 with
  | none =>
      exfalso
      obtain ⟨-, hfr⟩ := start_fresh hv hr he.1 hk
      exact positionLabel_ne_fresh hx (by rw [hlab, hfr])
  | some k =>
      obtain ⟨vi, hvi, rfl⟩ := exists_index_of_mem p hv
      obtain ⟨y, b, hy, hxy⟩ := portIndex_some hk
      have hte := Expr.tgtEnds_of_tgtPos p.1.1 hy
      have hn : k < (Expr.tgtEnds p.1.1 r).length := (List.getElem?_eq_some_iff.mp hte).1
      obtain ⟨k', i, hk', hi, hkk⟩ := exists_port_of_tgt hSF.ports hvi hr hn
      have hrail : rail (Expr.letterOf p.1.1 e₀.1) = false := by
        have h1 := hSF.rails.tgt vi hvi r hr k' hk' i hi (by rw [← hkk]; exact hn)
        rw [hSF.off vi hvi k' hk' i hi] at h1
        have h2 : (Expr.tgtEnds p.1.1 r)[portOffset p vi k' + i]'(by rw [← hkk]; exact hn) = (y, !b) := by
          have := hte
          rw [hkk, List.getElem?_eq_getElem (by rw [← hkk]; exact hn)] at this
          exact Option.some.inj this
        rw [h2] at h1
        rw [← hSF.rails.linked vi hvi r hr e₀.1 y hxy]
        exact h1
      have hleg : LegStart listOne tsrc rail p (.own e₀.1 e₀.2) :=
        ⟨vi, r, e₀.1, e₀.2, hvi, hr, rfl, he.1, hrail, he.2.1, he.2.2.1, he.2.2.2⟩
      obtain ⟨sr, hsr, hsr1⟩ := List.mem_map.mp ((hlegs _).mpr hleg)
      have hrs := hrep sr hsr
      rw [hsr1, endLetter_label_terminal hF hv hr he.1] at hrs
      rcases hr2 : sr.2 with ⟨e, j⟩ | yv
      · rw [hr2] at hrs
        exact mem_legStartLabels.mpr ⟨_, hv, r, hr, c, hc, sr, hsr, e, j, hr2, by rw [hsr1]; exact htest,
          by rw [hlab, hrs]⟩
      · exfalso
        rw [hr2] at hrs
        exact positionLabel_ne_fresh hx (by rw [hlab, ← hrs]; rfl)

/-- **A label a node of a terminal state starts, carried by a letter of the drawing, is listed** (Lemma 14.34). -/
theorem mem_nodeStartedLabels_of_started (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hTS : TableShapes listOne tsrc transportLabel coreOf stripL p) {x lab : StrandStart}
    (hx : positionLabel p x = some lab) (hst : (termDeco NT listOne tsrc rail p).NodeStarted NT p lab) :
    lab ∈ nodeStartedLabels NT p legsR := by
  obtain ⟨v, hv, hl⟩ := hst
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
  rcases ReplayDeco.mem_startLetters ht with ⟨lc, hlc, hl1, q, hq, s, hs, hsd, hts⟩ | ⟨r, hr, hcases⟩
  · exact List.mem_append_left _ (couponStartLabels_of_startLetter hF hv hlc hl1 hq hs hsd hts)
  · apply List.mem_append_right
    have hnd := owner_nodup hF hv hr
    rcases hcases with ⟨c, hc, ⟨hl1, htc⟩ | ⟨hl1, htc⟩⟩ | ⟨w, hw, htw⟩
    · -- a table of the recipe
      have hca := recipeTriples_addresses r c hc
      have hlen1 := length_terminalSegs (rail := rail) (NT := NT) hF hv hr hca.1
      have hlen2 := length_terminalSegs (rail := rail) (NT := NT) hF hv hr hca.2
      rcases ReplayDeco.mem_tableReadLetters htc with ⟨j, hj, hjf, hjd, htj⟩ | ⟨j, hj, hjf, hjd, htj⟩
      · -- a source segment read at its input and leaving it
        obtain ⟨hjl, he⟩ := freeEnd_readIn_terminal hF hC hTS hv hr hc hl1 hj hjf hjd
        obtain ⟨hg, hlabj⟩ := terminal_segAt (rail := rail) (NT := NT) hF hv hr hca.1 hjl
        rw [hg] at htj
        refine legStartLabels_of_freeEnd hF hSF hlegs hrep hv hr he (hlabj t htj) hx hc ?_
        have hin : (NT.inFlags c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length).getD j false = true := by
          have h := hjf
          unfold segInFresh segInFlags at h
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
            Option.getD_some, hlen1, hlen2] at h
          exact h
        rw [List.getD_eq_getElem?_getD] at hin
        simp [startEndAt, hl1, hin]
      · -- an output segment read at its start and leaving it
        obtain ⟨hjl, hfs⟩ := freeStart_freshOut_terminal hF hC hTS hv hr hc hl1 hj hjf hjd
        obtain ⟨hg, hlabj⟩ := terminal_segAt (rail := rail) (NT := NT) hF hv hr hca.2 hjl
        have hout : (termDeco NT listOne tsrc rail p).outSeg p c j = ((termDeco NT listOne tsrc rail p).segsAt p
            ((termDeco NT listOne tsrc rail p).raOf p c.2.2)).getD j (0, false, false, 0) := rfl
        rw [hout, hg] at htj
        refine legStartLabels_of_freeEnd hF hSF hlegs hrep hv hr
          (Expr.freeEnd_of_freeStart p.1.1 listOne tsrc _ hnd hfs) (hlabj t htj) hx hc ?_
        have hfr : (NT.freshFlags c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length).getD j false = true := by
          have h := hjf
          unfold segFresh segFlags at h
          rw [hlen1, hlen2] at h
          exact h
        rw [List.getD_eq_getElem?_getD] at hfr
        simp [startEndAt, hl1, hfr]
    · -- an occurrence of the recipe
      have hca := recipeTriples_addresses r c hc
      have hm := (occReadLetters_terminal (NT := NT) (rail := rail) hF hv hr hc).mp (List.mem_map_of_mem htc)
      obtain ⟨k, hk, j, hj, hjd, hjl, htl⟩ := hm
      have hl1' : listOne c.1 = false := hC.listOneEq ▸ hl1
      refine legStartLabels_of_freeEnd hF hSF hlegs hrep hv hr
        (Expr.freeEnd_of_freeStart p.1.1 listOne tsrc _ hnd ⟨c, hc, rfl, hj, hjd, by simp [Expr.joinPartner, hl1']⟩)
        htl hx hc ?_
      simp only [startEndAt, hl1, Bool.false_eq_true, ↓reduceIte, hk]
      have hjl' : (decoderLeg NT p.1.1 c.1 c.2.2 k).isSome = true → ¬ j + 1 = (p.1.1.word c.2.2).length :=
        fun h1 h2 => hjl ⟨h1, h2⟩
      cases hd : decoderLeg NT p.1.1 c.1 c.2.2 k with
      | none => simp
      | some _ => simp [hd] at hjl' ⊢; exact hjl'
    · -- a cut of a word of the recipe: a fresh label, which no letter of the drawing carries
      exact absurd (cutLetters_fresh_terminal hF hv hr hw htw) (positionLabel_ne_fresh hx)

omit hSF in
/-- **A listed label is started by a node** at a terminal state (Lemma 14.34). -/
theorem nodeStarted_of_mem_nodeStartedLabels {lab : StrandStart} (h : lab ∈ nodeStartedLabels NT p legsR) :
    (termDeco NT listOne tsrc rail p).NodeStarted NT p lab := by
  rcases List.mem_append.mp h with h | h
  · exact nodeStarted_of_couponStartLabels hF h
  · obtain ⟨v', hv', r', hr', c, hc, sr, hsr, e, j, hr2, hse, rfl⟩ := mem_legStartLabels.mp h
    obtain ⟨vi, r, x, b, hvi, hr, hs1, hx, -, -, -, hout⟩ := (hlegs sr.1).mp (List.mem_map_of_mem hsr)
    have hvm := vertexAt_mem p hvi
    have hrs := hrep sr hsr
    rw [hs1, endLetter_label_terminal hF hvm hr hx, hr2] at hrs
    rw [hrs]
    have hxa : x.1 ∈ r.addresses := Expr.addr_of_mem_positions p.1.1 hx
    have hxj : x.2 < (p.1.1.word x.1).length := by
      obtain ⟨a, -, hxa'⟩ := List.mem_flatMap.mp hx
      obtain ⟨h1, h2⟩ := (Expr.mem_posWord p.1.1).mp hxa'
      rw [h1]
      exact h2
    have hd := labOf_dir_of_endOut hout
    rw [hs1] at hse
    have hca := recipeTriples_addresses r' c hc
    -- the coupon is a coupon of the owner of the leg
    have hxc : x.1 ∈ r'.addresses := by
      rcases startEndAt_cases hse with ⟨-, -, hx1, -⟩ | ⟨-, -, hx1, -⟩ | ⟨-, -, hx1, -⟩
      · exact hx1 ▸ hca.2
      · exact hx1 ▸ hca.1
      · exact hx1 ▸ hca.2
    have hvv := owner_unique hF hvm hv' hr hr' hxa hxc
    subst hvv
    rw [hr] at hr'
    obtain rfl := Sum.inr.inj hr'
    -- a start letter of the coupon
    have hstart : ∀ t ∈ (if NT.listOne c.1 then (termDeco NT listOne tsrc rail p).tableReadLetters NT p c
        else (termDeco NT listOne tsrc rail p).occReadLetters NT p c),
        (termDeco NT listOne tsrc rail p).NodeStarted NT p t.2.1 := fun t ht => by
      refine ⟨vertexAt p vi, hvm, List.mem_map.mpr ⟨t, ?_, rfl⟩⟩
      unfold ReplayDeco.startLetters
      rw [hr]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, ht⟩)
    obtain ⟨x1, x2⟩ := x
    rcases startEndAt_cases hse with ⟨hl1, rfl, hx1, hfr⟩ | ⟨hl1, rfl, hx1, hin⟩ | ⟨hl1, rfl, hx1, k, hk, hnl⟩
    · simp only at hx1 hfr hd hxj
      subst hx1
      obtain ⟨t, ht, htl⟩ := tableOut_startLetter (NT := NT) (rail := rail) hF hvm hr hc hxj hfr (by simpa using hd)
      rw [← htl]
      exact hstart t (by simp only [hl1, ↓reduceIte]; exact ht)
    · simp only at hx1 hin hd hxj
      subst hx1
      obtain ⟨t, ht, htl⟩ := tableIn_startLetter (NT := NT) (rail := rail) hF hvm hr hc hxj hin (by simpa using hd)
      rw [← htl]
      exact hstart t (by simp only [hl1, ↓reduceIte]; exact ht)
    · simp only at hx1 hnl hd hxj
      subst hx1
      have hm := (occReadLetters_terminal (NT := NT) (rail := rail) hF hvm hr hc).mpr
        ⟨k, hk, x2, hxj, by simpa using hd, hnl, rfl⟩
      obtain ⟨t, ht, htl⟩ := List.mem_map.mp hm
      rw [← htl]
      exact hstart t (by simp only [hl1, Bool.false_eq_true, ↓reduceIte]; exact ht)

/-- **The labels the nodes of a terminal state start, from their sources** (Lemma 14.34): with the free legs
listed with representatives giving their starts, a label carried by a letter of the drawing is listed exactly when a
node starts it. -/
theorem mem_nodeStartedLabels_terminal (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hTS : TableShapes listOne tsrc transportLabel coreOf stripL p) {x lab : StrandStart}
    (hx : positionLabel p x = some lab) :
    lab ∈ nodeStartedLabels NT p legsR ↔ (termDeco NT listOne tsrc rail p).NodeStarted NT p lab :=
  ⟨nodeStarted_of_mem_nodeStartedLabels hF hlegs hrep,
    mem_nodeStartedLabels_of_started hF hSF hlegs hrep hC hTS hx⟩

open Classical in
/-- **The reset starts of a terminal state** (Lemma 14.34): the representative starts whose labels no node starts. -/
theorem resetStarts_eq (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hTS : TableShapes listOne tsrc transportLabel coreOf stripL p) :
    resetStartsOf (nodeStartedLabels NT p legsR) p = (labelStarts p).filter fun s =>
      decide (∀ lab ∈ positionLabel p s, ¬ (termDeco NT listOne tsrc rail p).NodeStarted NT p lab) := by
  unfold resetStartsOf
  refine List.filter_congr fun s _ => decide_eq_decide.mpr ⟨fun h lab hlab => ?_, fun h lab hlab => ?_⟩
  · exact fun hst => h lab hlab ((mem_nodeStartedLabels_terminal hF hSF hlegs hrep hC hTS hlab).mpr hst)
  · exact fun hn => h lab hlab ((mem_nodeStartedLabels_terminal hF hSF hlegs hrep hC hTS hlab).mp hn)

end Owners

end CutGraph

end SymPlGH.Record.Direct
