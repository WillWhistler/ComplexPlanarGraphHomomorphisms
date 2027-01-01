module

public import SymPlGH.Even.Direct.Cut.CutStartLetters
public import SymPlGH.Even.Direct.Cut.CutReadsProgram
public import SymPlGH.Even.Direct.Cut.CutTargetProgram
public import SymPlGH.Even.Direct.TrackElimBits
public import SymPlGH.Even.Direct.Cut.CutSysPrograms5

/-!
# The starting ends of the cut graph as a program

Lemmas 14.23 and 14.37 (no word is
expanded).

The starting ends with representatives of their strands (`startsRepList`) are computed by one program from the state,
the cuts of the circles and the free legs with their representatives (`startsProgram`, `startsProgram_run`). The
direction at a position of a port is read by one descent of the replayed program of the starts (`portDirProgram`),
whether it is read by one membership among the representative starts (`portReadProgram`), whether its label is not
listed among the labels the nodes start by one more descent and one more membership (`resetLabProgram`; the reset reads,
Lemma 14.34). The labels are given by a program on the input (`startsProgram` takes it). At a coupon node the positions
below a bound `B` are tested, at an owner only the read positions are; the end of the owner at a port position is the
end
of its target there (`tgtBlocksProgram`, `tgtEndWalkProgram`). When every port of a coupon node has length at most `B`,
the program lists the starting ends exactly (`startsProgram_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Record.Direct.CompileProg hiding readsProgram readsProgram_run readEntryProgram readEntryProgram_run appP
  appP_run
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run entProgram entProgram_run
  inProgram inProgram_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

/-! ## The encoding of the representatives -/

/-- A representative as a sum: a place of a ribbon, or a recipe letter. -/
def StartRep.toSum : StartRep → (ℕ × ℕ) ⊕ (ℕ × ℕ)
  | .port e j => .inl (e, j)
  | .virt y => .inr y

/-- The representative of a sum. -/
def StartRep.ofSum : (ℕ × ℕ) ⊕ (ℕ × ℕ) → StartRep
  | .inl ej => .port ej.1 ej.2
  | .inr y => .virt y

/-- Converting a start representative to its sum form and back gives it back. -/
theorem StartRep.ofSum_toSum (r : StartRep) : StartRep.ofSum r.toSum = r := by cases r <;> rfl

/-- The bit encoding of the sum form of a start representative. -/
abbrev repSumB : BitEncoding ((ℕ × ℕ) ⊕ (ℕ × ℕ)) := sumBitEncoding (prodBitEncoding NB NB) (prodBitEncoding NB NB)

/-- **The bit encoding of a representative of a strand.** -/
def startRepBits : BitEncoding StartRep where
  encode r := repSumB.encode r.toSum
  decode bits := (repSumB.decode bits).map StartRep.ofSum
  decode_encode r := by
    rw [Computability.Encoding.decode_encode]
    simp [StartRep.ofSum_toSum]

/-- The bit encoding of an end with its start representative. -/
abbrev cERB : BitEncoding (CEnd × StartRep) := prodBitEncoding cEndBits startRepBits

section Builders

variable {I : Type} {eI : BitEncoding I}

/-- **The end of an owner letter** `(x, b)` as a program: its code. -/
def ownEndProgram (x : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (b : Program I Bool eI BB) :
    Program I CEnd eI cEndBits :=
  Program.ofEncodedWord cEndBits ((encodeAsBits cEndCodeBits).comp ((constant eI NB 0).fanout
      (((projectFirst NB NB).comp x).fanout (((projectSecond NB NB).comp x).fanout
        (ifProgram b (constant eI NB 1) (constant eI NB 0))))))
    (fun i => .own (x.run i) (b.run i)) fun i => by
      simp only [Program.comp_run, encodeAsBits_run, Program.fanout_run, constant_run, projectFirst_run,
        projectSecond_run, ifProgram_run]
      rfl

/-- Running the program `ownEndProgram x b` on `i` returns `.own (x.run i) (b.run i)`. -/
@[simp] theorem ownEndProgram_run (x : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (b : Program I Bool eI BB) (i : I) :
    (ownEndProgram x b).run i = .own (x.run i) (b.run i) := rfl

/-- **The end at a position of a port of a coupon node** as a program: its code. -/
def termEndProgram (v k j : Program I ℕ eI NB) : Program I CEnd eI cEndBits :=
  Program.ofEncodedWord cEndBits ((encodeAsBits cEndCodeBits).comp ((constant eI NB 1).fanout (v.fanout (k.fanout j))))
    (fun i => .term (v.run i) (k.run i) (j.run i)) fun _ => rfl

/-- Running the program `termEndProgram v k j` on `i` returns `.term (v.run i) (k.run i) (j.run i)`. -/
@[simp] theorem termEndProgram_run (v k j : Program I ℕ eI NB) (i : I) :
    (termEndProgram v k j).run i = .term (v.run i) (k.run i) (j.run i) := rfl

/-- **The representative at a place of a ribbon** as a program. -/
def portRepProgram (e j : Program I ℕ eI NB) : Program I StartRep eI startRepBits :=
  Program.ofEncodedWord startRepBits ((encodeAsBits repSumB).comp ((sumInl _ _).comp (e.fanout j)))
    (fun i => .port (e.run i) (j.run i)) fun _ => rfl

/-- Running the program `portRepProgram e j` on `i` returns `.port (e.run i) (j.run i)`. -/
@[simp] theorem portRepProgram_run (e j : Program I ℕ eI NB) (i : I) :
    (portRepProgram e j).run i = .port (e.run i) (j.run i) := rfl

end Builders

/-! ## The context of the starts -/

/-- The context of the starts: the replayed program of the starts, the representative starts, the lengths of the
drawing program with its address table, and the length of the word program. -/
abbrev SCtx := TableState × (List StrandStart × ((List ℕ × List (ℕ × ℕ)) × ℕ))

/-- The bit encoding of the start context. -/
abbrev sCtxB : BitEncoding SCtx := prodBitEncoding TSB (prodBitEncoding (listBitEncoding sSB)
  (prodBitEncoding (prodBitEncoding LNB tableB) NB))

/-- The context of the starts of a state. -/
def sCtxOf (p : MacroState) : SCtx :=
  (labelTable p, (labelStarts p, ((CompileProg.lensOf (drawingProg p), CompileProg.drawingAddrTable p), p.1.1.length)))

/-- **The context of the starts** as a program. -/
def sCtxProgram : Program MacroState SCtx macroStateBits sCtxB :=
  let I := macroStateBits
  let strands : Program _ (List StrandStart) I (listBitEncoding sSB) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond macroBits _))
  let wiring : Program _ (List WiringEvent) I (listBitEncoding wiringEventBits) :=
    (projectFirst _ _).comp (projectSecond macroBits _)
  let ts : Program _ TableState I TSB := replayTProgram.comp ((startsFoldProgram.comp strands).fanout wiring)
  let L : Program _ ℕ I NB := (lengthFramedList wordNodeBits).comp ((projectFirst _ _).comp (projectFirst _ _))
  ts.fanout (labelStartsProgram.fanout (((lensProgram.comp drawingProgProgram).fanout drawingAddrProgram).fanout L))

/-- Running the program `sCtxProgram` on `p` returns `sCtxOf p`. -/
theorem sCtxProgram_run (p : MacroState) : sCtxProgram.run p = sCtxOf p := by
  simp only [sCtxProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    replayTProgram_run, startsFoldProgram_run, labelStartsProgram_run, lensProgram_run, drawingProgProgram_run,
    drawingAddrProgram_run, lengthFramedList_run]
  rfl

/-- **The replayed words of the starts are the words of the replayed program.** -/
theorem replayWord_eq_table (p : MacroState) (e : ℕ) :
    replayWord p e = ((labelTable p).1.word (tableAddr' (labelTable p).2 e)).map DecoLetter.erase := by
  have h := congrFun (startsFoldReplay p.strands p.wiring).2 e
  exact h.symm

/-! ## The direction and the read at a position -/

/-- **The direction at a position of a port**, input `(q, (i, (n, ts)))`: the orientation of the letter of the
replayed program at the position, reflected at a dual port. -/
def portDirProgram : Program ((ℕ × Bool) × (ℕ × (ℕ × TableState))) Bool
    (prodBitEncoding PB (prodBitEncoding NB (prodBitEncoding NB TSB))) BB :=
  let I := prodBitEncoding PB (prodBitEncoding NB (prodBitEncoding NB TSB))
  let e : Program _ ℕ I NB := (projectFirst NB BB).comp (projectFirst _ _)
  let b : Program _ Bool I BB := (projectSecond NB BB).comp (projectFirst _ _)
  let i : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let n : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let ts : Program _ TableState I TSB := (projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let j : Program _ ℕ I NB := ifProgram b (subtract.comp ((subtract.comp (n.fanout (constant I NB 1))).fanout i)) i
  let a : Program _ ℕ I NB := tableAddrProgram.comp (e.fanout ((projectSecond _ _).comp ts))
  let lt : Program _ (Option (Letter × (ℕ × ℕ))) I (optionBitEncoding LabB) :=
    decoLetterAtProgram.comp (((projectFirst _ _).comp ts).fanout (a.fanout j))
  let o : Program _ Bool I BB := (projectSecond NB BB).comp ((projectFirst PB _).comp
    ((optionGetD LabB ((0, false), (0, 0))).comp lt))
  ifProgram b o (notP o)

/-- The direction at a position of a port from a replayed program of the starts. -/
def portDirT (ts : TableState) (q : ℕ × Bool) (i n : ℕ) : Bool :=
  if q.2 then ((((ts.1.word (tableAddr ts.2 q.1))[n - 1 - i]?).map DecoLetter.erase).getD ((0, false), (0, 0))).1.2
  else !((((ts.1.word (tableAddr ts.2 q.1))[i]?).map DecoLetter.erase).getD ((0, false), (0, 0))).1.2

/-- Running the program `portDirProgram` on `(q, (i, (n, ts)))` returns `portDirT ts q i n`. -/
theorem portDirProgram_run (q : ℕ × Bool) (i n : ℕ) (ts : TableState) :
    portDirProgram.run (q, (i, (n, ts))) = portDirT ts q i n := by
  simp only [portDirProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, subtract_run, tableAddrProgram_run, decoLetterAtProgram_run, optionGetD_run, notP_run]
  unfold portDirT
  cases q.2 <;> simp

/-- **The direction from the replayed program of the starts is the direction of the port position.** -/
theorem portDirT_label (p : MacroState) (q : ℕ × Bool) (i : ℕ) :
    portDirT (labelTable p) q i (portLen p q) = portDir p q i := by
  unfold portDirT portDir
  rw [replayWord_eq_table]
  have ht : tableAddr (labelTable p).2 q.1 = tableAddr' (labelTable p).2 q.1 := rfl
  rw [ht]
  cases q.2 <;> simp [List.getD_eq_getElem?_getD, List.getElem?_map]

/-- **Whether a position of a port is read**, input `(q, (i, (n, sts)))`. -/
def portReadProgram : Program ((ℕ × Bool) × (ℕ × (ℕ × List StrandStart))) Bool
    (prodBitEncoding PB (prodBitEncoding NB (prodBitEncoding NB (listBitEncoding sSB)))) BB :=
  let I := prodBitEncoding PB (prodBitEncoding NB (prodBitEncoding NB (listBitEncoding sSB)))
  let e : Program _ ℕ I NB := (projectFirst NB BB).comp (projectFirst _ _)
  let b : Program _ Bool I BB := (projectSecond NB BB).comp (projectFirst _ _)
  let i : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let n : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let sts : Program _ (List StrandStart) I (listBitEncoding sSB) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let j : Program _ ℕ I NB := ifProgram b (subtract.comp ((subtract.comp (n.fanout (constant I NB 1))).fanout i)) i
  ltP ((firstIndexFramedList sSB).comp ((e.fanout j).fanout sts)) ((lengthFramedList sSB).comp sts)

/-- Whether a position of a port is read, from a list of representative starts. -/
def portReadT (sts : List StrandStart) (q : ℕ × Bool) (i n : ℕ) : Bool :=
  decide ((q.1, if q.2 then n - 1 - i else i) ∈ sts)

/-- Running the program `portReadProgram` on `(q, (i, (n, sts)))` returns `portReadT sts q i n`. -/
theorem portReadProgram_run (q : ℕ × Bool) (i n : ℕ) (sts : List StrandStart) :
    portReadProgram.run (q, (i, (n, sts))) = portReadT sts q i n := by
  simp only [portReadProgram, ltP_run, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, subtract_run, firstIndexFramedList_run, lengthFramedList_run]
  unfold portReadT
  rw [decide_eq_decide, List.idxOf_lt_length_iff]

/-- The port read at the labelled starts is the port read. -/
theorem portReadT_label (p : MacroState) (q : ℕ × Bool) (i : ℕ) :
    portReadT (labelStarts p) q i (portLen p q) = portRead p q i := rfl

/-! ## The reset reads from a list of labels -/

/-- The label at a position of a port from a replayed program of the starts. -/
def labAtT (ts : TableState) (q : ℕ × Bool) (i n : ℕ) : Option StrandStart :=
  (((ts.1.word (tableAddr ts.2 q.1))[if q.2 then n - 1 - i else i]?).map DecoLetter.erase).map Prod.snd

/-- **The label from the replayed program of the starts is the label of the place of the port position.** -/
theorem labAtT_label (p : MacroState) (q : ℕ × Bool) (i : ℕ) :
    labAtT (labelTable p) q i (portLen p q) = positionLabel p (q.1, ribbonPos p q i) := by
  unfold labAtT ribbonPos
  rw [positionLabel_table]
  have ht : tableAddr (labelTable p).2 q.1 = tableAddr' (labelTable p).2 q.1 := rfl
  rw [ht, Option.map_map]
  rfl

/-- Whether the label at a position of a port is not listed. -/
def resetLabT (ts : TableState) (ns : List StrandStart) (q : ℕ × Bool) (i n : ℕ) : Bool :=
  decide (∀ lab ∈ labAtT ts q i n, lab ∉ ns)

/-- Whether a position of a port is a reset read from a list of labels. -/
def portResetT (ts : TableState) (sts ns : List StrandStart) (q : ℕ × Bool) (i n : ℕ) : Bool :=
  portReadT sts q i n && resetLabT ts ns q i n

/-- The port reset at the labelled table and starts is the port reset. -/
theorem portResetT_label (p : MacroState) (ns : List StrandStart) (q : ℕ × Bool) (i : ℕ) :
    portResetT (labelTable p) (labelStarts p) ns q i (portLen p q) = portResetL ns p q i := by
  unfold portResetT resetLabT portResetL
  rw [portReadT_label, labAtT_label]

/-- The bit encoding of the input of the reset program. -/
abbrev rLInB : BitEncoding ((ℕ × Bool) × (ℕ × (ℕ × (TableState × List StrandStart)))) :=
  prodBitEncoding PB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding TSB (listBitEncoding sSB))))

/-- **Whether the label at a position of a port is not listed**, input `(q, (i, (n, (ts, ns))))`: one descent of the
replayed program of the starts and one membership among the labels. -/
def resetLabProgram : Program ((ℕ × Bool) × (ℕ × (ℕ × (TableState × List StrandStart)))) Bool rLInB BB :=
  let I := rLInB
  let e : Program _ ℕ I NB := (projectFirst NB BB).comp (projectFirst _ _)
  let b : Program _ Bool I BB := (projectSecond NB BB).comp (projectFirst _ _)
  let i : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let n : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let ts : Program _ TableState I TSB :=
    (projectFirst TSB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ _)))
  let ns : Program _ (List StrandStart) I (listBitEncoding sSB) :=
    (projectSecond TSB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ _)))
  let j : Program _ ℕ I NB := ifProgram b (subtract.comp ((subtract.comp (n.fanout (constant I NB 1))).fanout i)) i
  let a : Program _ ℕ I NB := tableAddrProgram.comp (e.fanout ((projectSecond _ _).comp ts))
  let lt : Program _ (Option (Letter × (ℕ × ℕ))) I (optionBitEncoding LabB) :=
    decoLetterAtProgram.comp (((projectFirst _ _).comp ts).fanout (a.fanout j))
  let J := prodBitEncoding LabB I
  let lab : Program _ StrandStart J sSB := (projectSecond PB sSB).comp (projectFirst LabB I)
  let nsJ : Program _ (List StrandStart) J (listBitEncoding sSB) := ns.comp (projectSecond LabB I)
  optCase lt ((0, false), (0, 0))
    (notP (ltP ((firstIndexFramedList sSB).comp (lab.fanout nsJ)) ((lengthFramedList sSB).comp nsJ)))
    (constant I BB true)

/-- Running the program `resetLabProgram` on `(q, (i, (n, (ts, ns))))` returns `resetLabT ts ns q i
n`. -/
theorem resetLabProgram_run (q : ℕ × Bool) (i n : ℕ) (ts : TableState) (ns : List StrandStart) :
    resetLabProgram.run (q, (i, (n, (ts, ns)))) = resetLabT ts ns q i n := by
  simp only [resetLabProgram]
  rw [optCase_run]
  unfold resetLabT labAtT
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, decoLetterAtProgram_run,
    tableAddrProgram_run, ifProgram_run, subtract_run, constant_run]
  generalize ((ts.1.word (tableAddr ts.2 q.1))[if q.2 = true then n - 1 - i else i]?) = o
  cases o <;> simp [notP_run, ltP_run, firstIndexFramedList_run, lengthFramedList_run, List.idxOf_lt_length_iff]

/-! ## The starts at the ports, in the form of the program -/

/-- The length of a port from the context. -/
def portLenT (c : SCtx) (q : ℕ × Bool) : ℕ := c.2.2.1.1.getD (tableAddr c.2.2.1.2 q.1) 0

/-- The length of a word of the drawing from the context. -/
def wordLenT (c : SCtx) (w : ℕ) : ℕ := c.2.2.1.1.getD (min w c.2.2.2) 0

/-- The offset of a port of a node from the context. -/
def portOffT (c : SCtx) (ports : List (ℕ × Bool)) (k : ℕ) : ℕ := ((ports.take k).map (portLenT c)).sum

/-- The end of a target at a position from its words with their lengths. -/
def wEnd (wl : List ((ℕ × Bool) × ℕ)) (m : ℕ) : (ℕ × ℕ) × Bool := ((wl.foldl walkStep (m, none)).2).getD ((0, 0), false)

/-- **The starts at a port of a coupon node** below a bound, from the context and the labels the nodes start. -/
def couponPortT (B : ℕ) (c : SCtx) (ns : List StrandStart) (v k : ℕ) (q : ℕ × Bool) (n : ℕ) :
    List (CEnd × StartRep) :=
  ((((List.range B).filter fun i => decide (i < n)).filter fun i =>
    portDirT c.1 q i n || portResetT c.1 c.2.1 ns q i n)).map
      fun i => (CEnd.term v k i, StartRep.port q.1 (if q.2 then n - 1 - i else i))

/-- **The reset reads at a port of an owner**, from the context and the labels the nodes start. -/
def ownerPortT (c : SCtx) (ns : List StrandStart) (q : ℕ × Bool) (n off : ℕ) (wl : List ((ℕ × Bool) × ℕ)) :
    List (CEnd × StartRep) :=
  (((readListAt n q c.2.1).filter fun iv => resetLabT c.1 ns q iv.1 n).filter fun iv =>
    !portDirT c.1 q iv.1 n).map fun iv =>
    (CEnd.own (wEnd wl (off + iv.1)).1 (wEnd wl (off + iv.1)).2,
      StartRep.port q.1 (if q.2 then n - 1 - iv.1 else iv.1))

/-- The starts at the coupon nodes in the form of the program. -/
def vertexCouponT (B : ℕ) (c : SCtx) (ns : List StrandStart) (v : ℕ) (vtx : MacroVertex) : List (CEnd × StartRep) :=
  match vtx.1 with
  | .inl _ => (vtx.2.mapIdx fun k q => (k, q)).flatMap fun kq => couponPortT B c ns v kq.1 kq.2 (portLenT c kq.2)
  | .inr _ => []

/-- The reset reads at the owners in the form of the program. -/
def vertexOwnerT (c : SCtx) (ns : List StrandStart) (vtx : MacroVertex) : List (CEnd × StartRep) :=
  match vtx.1 with
  | .inr r => (vtx.2.mapIdx fun k q => (k, q)).flatMap fun kq =>
      ownerPortT c ns kq.2 (portLenT c kq.2) (portOffT c vtx.2 kq.1)
        ((tgtBlocks r).map fun wb => (wb, wordLenT c wb.1))
  | .inl _ => []

/-- **The starting ends with representatives** in the form of the program. -/
def startsRepT (B : ℕ) (c : SCtx) (ns : List StrandStart) (vs : List MacroVertex)
    (cutsR : List ((ℕ × ℕ) × StartRep)) (legsR : List (CEnd × StartRep)) : List (CEnd × StartRep) :=
  (vs.mapIdx fun v vtx => (v, vtx)).flatMap (fun vv => vertexCouponT B c ns vv.1 vv.2) ++
    vs.flatMap (vertexOwnerT c ns) ++ cutsR.map (fun x => (CEnd.own x.1 false, x.2)) ++ legsR

/-! ## The starts at the ports as programs -/

/-- The context of the starts with the labels the nodes start. -/
abbrev SNC := SCtx × List StrandStart

/-- The bit encoding of the start context with its strand starts. -/
abbrev sNCB : BitEncoding SNC := prodBitEncoding sCtxB (listBitEncoding sSB)

/-- The input of the coupon port program: port data with the start context. -/
abbrev CPIn := (ℕ × (ℕ × ((ℕ × Bool) × ℕ))) × SNC

/-- The bit encoding of the input of the coupon port program. -/
abbrev cPInB : BitEncoding CPIn :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding PB NB))) sNCB

/-- The bit encoding of a list of ends with their start representatives. -/
abbrev cERLB : BitEncoding (List (CEnd × StartRep)) := listBitEncoding cERB

/-- **The starts at a port of a coupon node**, input `((v, (k, (q, n))), (ctx, labels))`. -/
def couponPortProgram (B : ℕ) : Program CPIn (List (CEnd × StartRep)) cPInB cERLB :=
  let I := cPInB
  let v : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst _ _)
  let k : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectFirst _ _))
  let q : Program _ (ℕ × Bool) I PB := (projectFirst PB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    (projectFirst _ _)))
  let n : Program _ ℕ I NB := (projectSecond PB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    (projectFirst _ _)))
  let cn : Program _ SNC I sNCB := projectSecond _ _
  let c : Program _ SCtx I sCtxB := (projectFirst _ _).comp cn
  let ns : Program _ (List StrandStart) I (listBitEncoding sSB) := (projectSecond _ _).comp cn
  let ts : Program _ TableState I TSB := (projectFirst _ _).comp c
  let sts : Program _ (List StrandStart) I (listBitEncoding sSB) := (projectFirst _ _).comp ((projectSecond _ _).comp c)
  let pos0 : Program _ (List ℕ) I (listBitEncoding NB) := constant I _ (List.range B)
  let pos1 : Program _ (List ℕ) I (listBitEncoding NB) := filterWithProgram pos0 (ltP (entProgram NB) (inProgram n))
  let test : Program (ℕ × CPIn) Bool (prodBitEncoding NB I) BB :=
    ifProgram (portDirProgram.comp ((inProgram q).fanout ((entProgram NB).fanout ((inProgram n).fanout (inProgram ts)))))
      (constant _ BB true) (andP (portReadProgram.comp ((inProgram q).fanout ((entProgram NB).fanout ((inProgram n).fanout (inProgram sts)))))
        (resetLabProgram.comp ((inProgram q).fanout ((entProgram NB).fanout ((inProgram n).fanout ((inProgram ts).fanout (inProgram ns)))))))
  let pos2 : Program _ (List ℕ) I (listBitEncoding NB) := filterWithProgram pos1 test
  let e : Program (ℕ × CPIn) ℕ (prodBitEncoding NB I) NB := (projectFirst NB BB).comp (inProgram q)
  let b : Program (ℕ × CPIn) Bool (prodBitEncoding NB I) BB := (projectSecond NB BB).comp (inProgram q)
  let j : Program (ℕ × CPIn) ℕ (prodBitEncoding NB I) NB :=
    ifProgram b (subtract.comp ((subtract.comp ((inProgram n).fanout (constant _ NB 1))).fanout (entProgram NB))) (entProgram NB)
  mapWithProgram pos2 ((termEndProgram (inProgram v) (inProgram k) (entProgram NB)).fanout (portRepProgram e j))

/-- Running the program `couponPortProgram B` on `((v, (k, (q, n))), (c, ns))` returns `couponPortT
B c ns v k q n`. -/
theorem couponPortProgram_run (B v k : ℕ) (q : ℕ × Bool) (n : ℕ) (c : SCtx) (ns : List StrandStart) :
    (couponPortProgram B).run ((v, (k, (q, n))), (c, ns)) = couponPortT B c ns v k q n := by
  obtain ⟨ts, sts, ⟨lens, tbl⟩, L⟩ := c
  simp only [couponPortProgram, mapWithProgram_run, filterWithProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, constant_run, ltP_run, entProgram_run, inProgram_run, ifProgram_run, andP_run, portDirProgram_run,
    portReadProgram_run, resetLabProgram_run, termEndProgram_run, portRepProgram_run, subtract_run, couponPortT, portResetT]
  have h1 : ∀ i, (if portDirT ts q i n = true then true else (portReadT sts q i n && resetLabT ts ns q i n)) =
      (portDirT ts q i n || (portReadT sts q i n && resetLabT ts ns q i n)) := fun i => by
    cases portDirT ts q i n <;> simp
  simp only [h1]
  rfl

/-- The input of the owner port program: port data with the start context. -/
abbrev OPIn := ((ℕ × Bool) × (ℕ × (ℕ × List ((ℕ × Bool) × ℕ)))) × SNC

/-- The bit encoding of the input of the owner port program. -/
abbrev oPInB : BitEncoding OPIn :=
  prodBitEncoding (prodBitEncoding PB (prodBitEncoding NB (prodBitEncoding NB (listBitEncoding wordLenB)))) sNCB

/-- **The reset reads at a port of an owner**, input `((q, (n, (off, words))), (ctx, labels))`. -/
def ownerPortProgram : Program OPIn (List (CEnd × StartRep)) oPInB cERLB :=
  let I := oPInB
  let q : Program _ (ℕ × Bool) I PB := (projectFirst PB _).comp (projectFirst _ _)
  let n : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond PB _).comp (projectFirst _ _))
  let off : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond PB _).comp
    (projectFirst _ _)))
  let wl : Program _ (List ((ℕ × Bool) × ℕ)) I (listBitEncoding wordLenB) := (projectSecond NB _).comp
    ((projectSecond NB _).comp ((projectSecond PB _).comp (projectFirst _ _)))
  let cn : Program _ SNC I sNCB := projectSecond _ _
  let c : Program _ SCtx I sCtxB := (projectFirst _ _).comp cn
  let ns : Program _ (List StrandStart) I (listBitEncoding sSB) := (projectSecond _ _).comp cn
  let ts : Program _ TableState I TSB := (projectFirst _ _).comp c
  let sts : Program _ (List StrandStart) I (listBitEncoding sSB) := (projectFirst _ _).comp ((projectSecond _ _).comp c)
  let reads : Program _ (List (ℕ × ℕ)) I (listBitEncoding (prodBitEncoding NB NB)) :=
    readListAtProgram.comp ((q.fanout n).fanout sts)
  let i : Program ((ℕ × ℕ) × OPIn) ℕ (prodBitEncoding (prodBitEncoding NB NB) I) NB :=
    (projectFirst NB NB).comp (entProgram (prodBitEncoding NB NB))
  let reset : Program ((ℕ × ℕ) × OPIn) Bool (prodBitEncoding (prodBitEncoding NB NB) I) BB :=
    resetLabProgram.comp ((inProgram q).fanout (i.fanout ((inProgram n).fanout ((inProgram ts).fanout (inProgram ns)))))
  let test : Program ((ℕ × ℕ) × OPIn) Bool (prodBitEncoding (prodBitEncoding NB NB) I) BB :=
    notP (portDirProgram.comp ((inProgram q).fanout (i.fanout ((inProgram n).fanout (inProgram ts)))))
  let rs : Program _ (List (ℕ × ℕ)) I (listBitEncoding (prodBitEncoding NB NB)) :=
    filterWithProgram (filterWithProgram reads reset) test
  let endP : Program ((ℕ × ℕ) × OPIn) ((ℕ × ℕ) × Bool) (prodBitEncoding (prodBitEncoding NB NB) I) EndB :=
    (optionGetD EndB ((0, 0), false)).comp ((projectSecond NB _).comp (walkFoldProgram.comp
      ((((add.comp ((inProgram off).fanout i)).fanout (constant _ _ none))).fanout (inProgram wl))))
  let e : Program ((ℕ × ℕ) × OPIn) ℕ (prodBitEncoding (prodBitEncoding NB NB) I) NB := (projectFirst NB BB).comp (inProgram q)
  let b : Program ((ℕ × ℕ) × OPIn) Bool (prodBitEncoding (prodBitEncoding NB NB) I) BB :=
    (projectSecond NB BB).comp (inProgram q)
  let j : Program ((ℕ × ℕ) × OPIn) ℕ (prodBitEncoding (prodBitEncoding NB NB) I) NB :=
    ifProgram b (subtract.comp ((subtract.comp ((inProgram n).fanout (constant _ NB 1))).fanout i)) i
  mapWithProgram rs ((ownEndProgram ((projectFirst _ BB).comp endP) ((projectSecond _ BB).comp endP)).fanout (portRepProgram e j))

/-- Running the program `ownerPortProgram` on `((q, (n, (off, wl))), (c, ns))` returns `ownerPortT c
ns q n off wl`. -/
theorem ownerPortProgram_run (q : ℕ × Bool) (n off : ℕ) (wl : List ((ℕ × Bool) × ℕ)) (c : SCtx)
    (ns : List StrandStart) : ownerPortProgram.run ((q, (n, (off, wl))), (c, ns)) = ownerPortT c ns q n off wl := by
  obtain ⟨ts, sts, ⟨lens, tbl⟩, L⟩ := c
  simp only [ownerPortProgram, mapWithProgram_run, filterWithProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, constant_run, entProgram_run, inProgram_run, ifProgram_run, notP_run, portDirProgram_run, readListAtProgram_run,
    resetLabProgram_run, ownEndProgram_run, portRepProgram_run, subtract_run, add_run, optionGetD_run, walkFoldProgram_run,
    ownerPortT, wEnd]

/-! ## The starts at the nodes as programs -/

/-- The input of the vertex coupon program: an indexed vertex with the start context. -/
abbrev VCIn := (ℕ × MacroVertex) × SNC
/-- The bit encoding of the input of the vertex coupon program. -/
abbrev vCInB : BitEncoding VCIn := prodBitEncoding (prodBitEncoding NB vertB) sNCB

/-- **The starts at a coupon node**, input `((v, vertex), ctx)`: the starts at each of its ports below the bound. -/
def vertexCouponProgram (B : ℕ) : Program VCIn (List (CEnd × StartRep)) vCInB cERLB :=
  let I := vCInB
  let v : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst _ _)
  let vtx : Program _ MacroVertex I vertB := (projectSecond NB _).comp (projectFirst _ _)
  let c : Program _ SNC I sNCB := projectSecond _ _
  let kinds : Program _ (Option ℕ × Option SymPlGH.Record.Direct.Expr) I _ :=
    kindProgram.comp ((projectFirst _ RB).comp vtx)
  let J := prodBitEncoding NB I
  let ports : Program (ℕ × VCIn) (List (ℕ × Bool)) J RB := (projectSecond _ RB).comp (inProgram vtx)
  let K := prodBitEncoding (prodBitEncoding NB PB) J
  let kq : Program ((ℕ × (ℕ × Bool)) × (ℕ × VCIn)) (ℕ × (ℕ × Bool)) K (prodBitEncoding NB PB) := entProgram _
  let cK : Program ((ℕ × (ℕ × Bool)) × (ℕ × VCIn)) SNC K sNCB := (inProgram (inProgram c))
  let n : Program ((ℕ × (ℕ × Bool)) × (ℕ × VCIn)) ℕ K NB :=
    portLenProgram.comp (((projectSecond NB PB).comp kq).fanout
      ((projectFirst _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp cK)))))
  let port : Program ((ℕ × (ℕ × Bool)) × (ℕ × VCIn)) (List (CEnd × StartRep)) K cERLB :=
    (couponPortProgram B).comp (((inProgram (inProgram v)).fanout (((projectFirst NB PB).comp kq).fanout
      (((projectSecond NB PB).comp kq).fanout n))).fanout cK)
  optCase ((projectFirst _ _).comp kinds) 0 (flatMapWithProgram (enumProgram ports) port) (constant I cERLB [])

/-- Running the program `vertexCouponProgram B` on `(vv, (c, ns))` returns `vertexCouponT B c ns
vv.1 vv.2`. -/
theorem vertexCouponProgram_run (B : ℕ) (vv : ℕ × MacroVertex) (c : SCtx) (ns : List StrandStart) :
    (vertexCouponProgram B).run (vv, (c, ns)) = vertexCouponT B c ns vv.1 vv.2 := by
  obtain ⟨v, kind, row⟩ := vv
  obtain ⟨ts, sts, ⟨lens, tbl⟩, L⟩ := c
  simp only [vertexCouponProgram]
  rw [optCase_run]
  cases kind with
  | inl l =>
      simp only [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inl,
        Program.fanout_run, optionSome_run, constant_run, flatMapWithProgram_run, enumProgram_run, inProgram_run, entProgram_run,
        portLenProgram_run, couponPortProgram_run, vertexCouponT]
      rfl
  | inr r =>
      simp [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inr,
        Program.fanout_run, optionSome_run, constant_run, vertexCouponT]

/-- The input of the vertex owner program: a vertex with the start context. -/
abbrev VOIn := MacroVertex × SNC
/-- The bit encoding of the input of the vertex owner program. -/
abbrev vOInB : BitEncoding VOIn := prodBitEncoding vertB sNCB

/-- **The reset reads at an owner**, input `(vertex, (ctx, labels))`: the reset reads at each of its ports, with the
ends of its target. -/
def vertexOwnerProgram : Program VOIn (List (CEnd × StartRep)) vOInB cERLB :=
  let I := vOInB
  let vtx : Program _ MacroVertex I vertB := projectFirst _ _
  let cn : Program _ SNC I sNCB := projectSecond _ _
  let c : Program _ SCtx I sCtxB := (projectFirst _ _).comp cn
  let kinds : Program _ (Option ℕ × Option SymPlGH.Record.Direct.Expr) I _ :=
    kindProgram.comp ((projectFirst _ RB).comp vtx)
  let J := prodBitEncoding exprBits I
  let r : Program (SymPlGH.Record.Direct.Expr × VOIn) SymPlGH.Record.Direct.Expr J exprBits := projectFirst _ _
  let cJ : Program (SymPlGH.Record.Direct.Expr × VOIn) SCtx J sCtxB := inProgram c
  let cnJ : Program (SymPlGH.Record.Direct.Expr × VOIn) SNC J sNCB := inProgram cn
  let ports : Program (SymPlGH.Record.Direct.Expr × VOIn) (List (ℕ × Bool)) J RB := (projectSecond _ RB).comp (inProgram vtx)
  let lt : Program (SymPlGH.Record.Direct.Expr × VOIn) (List ℕ × List (ℕ × ℕ)) J (prodBitEncoding LNB tableB) :=
    (projectFirst _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cJ))
  let L : Program (SymPlGH.Record.Direct.Expr × VOIn) ℕ J NB :=
    (projectSecond _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cJ))
  let lens : Program (SymPlGH.Record.Direct.Expr × VOIn) (List ℕ) J LNB := (projectFirst LNB tableB).comp lt
  -- the words of the target with their lengths
  let wl : Program (SymPlGH.Record.Direct.Expr × VOIn) (List ((ℕ × Bool) × ℕ)) J (listBitEncoding wordLenB) :=
    mapWithProgram (tgtBlocksProgram.comp r) ((entProgram PB).fanout ((selectFramedListGetD NB 0).comp
      ((minNatural.comp (((projectFirst NB BB).comp (entProgram (eI := J) PB)).fanout (inProgram L))).fanout (inProgram lens))))
  -- the lengths of the ports
  let plens : Program (SymPlGH.Record.Direct.Expr × VOIn) (List ℕ) J LNB :=
    mapWithProgram ports (portLenProgram.comp ((entProgram PB).fanout (inProgram lt)))
  let K := prodBitEncoding (prodBitEncoding NB PB) J
  let kq : Program ((ℕ × (ℕ × Bool)) × (SymPlGH.Record.Direct.Expr × VOIn)) (ℕ × (ℕ × Bool)) K
    (prodBitEncoding NB PB) := entProgram _
  let q : Program ((ℕ × (ℕ × Bool)) × (SymPlGH.Record.Direct.Expr × VOIn)) (ℕ × Bool) K PB :=
    (projectSecond NB PB).comp kq
  let k : Program ((ℕ × (ℕ × Bool)) × (SymPlGH.Record.Direct.Expr × VOIn)) ℕ K NB := (projectFirst NB PB).comp kq
  let n : Program ((ℕ × (ℕ × Bool)) × (SymPlGH.Record.Direct.Expr × VOIn)) ℕ K NB :=
    portLenProgram.comp (q.fanout (inProgram lt))
  let off : Program ((ℕ × (ℕ × Bool)) × (SymPlGH.Record.Direct.Expr × VOIn)) ℕ K NB :=
    naturalListSum.comp ((takeFramedList NB).comp (k.fanout (inProgram plens)))
  let port : Program ((ℕ × (ℕ × Bool)) × (SymPlGH.Record.Direct.Expr × VOIn)) (List (CEnd × StartRep)) K cERLB :=
    ownerPortProgram.comp ((q.fanout (n.fanout (off.fanout (inProgram wl)))).fanout (inProgram cnJ))
  optCase ((projectSecond _ _).comp kinds) (.identity 0) (flatMapWithProgram (enumProgram ports) port) (constant I cERLB [])

/-- Running the program `vertexOwnerProgram` on `(vtx, (c, ns))` returns `vertexOwnerT c ns vtx`. -/
theorem vertexOwnerProgram_run (vtx : MacroVertex) (c : SCtx) (ns : List StrandStart) :
    vertexOwnerProgram.run (vtx, (c, ns)) = vertexOwnerT c ns vtx := by
  obtain ⟨kind, row⟩ := vtx
  obtain ⟨ts, sts, ⟨lens, tbl⟩, L⟩ := c
  simp only [vertexOwnerProgram]
  rw [optCase_run]
  cases kind with
  | inl l =>
      simp [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inl,
        Program.fanout_run, optionSome_run, constant_run, vertexOwnerT]
  | inr r =>
      simp only [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inr,
        Program.fanout_run, optionSome_run, constant_run, flatMapWithProgram_run, enumProgram_run, inProgram_run, entProgram_run,
        mapWithProgram_run, tgtBlocksProgram_run, selectFramedListGetD_run, minNatural_run, portLenProgram_run,
        takeFramedList_run, naturalListSum_run, ownerPortProgram_run, vertexOwnerT]
      refine List.flatMap_congr fun kq _ => ?_
      simp only [portLenT, portOffT, wordLenT, List.map_take, List.getD_eq_getElem?_getD]
      rfl

/-! ## The starts as a program -/

/-- The input of the starts program: a state with its start lists. -/
abbrev StIn := MacroState × (List ((ℕ × ℕ) × StartRep) × List (CEnd × StartRep))
/-- The bit encoding of the input of the starts program. -/
abbrev stInB : BitEncoding StIn :=
  prodBitEncoding macroStateBits
    (prodBitEncoding (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) startRepBits)) cERLB)

/-- **The starting ends with representatives of their strands** (Lemma 14.34), input `(state, (cuts, legs))`, the
cuts of the circles and the free legs with representatives given, the coupon positions tested below `B`, the labels the
nodes start computed by the program `nsP`. -/
def startsProgram (B : ℕ) (nsP : Program StIn (List StrandStart) stInB (listBitEncoding sSB)) :
    Program StIn (List (CEnd × StartRep)) stInB cERLB :=
  let I := stInB
  let p : Program _ MacroState I macroStateBits := projectFirst _ _
  let cutsR : Program _ (List ((ℕ × ℕ) × StartRep)) I _ := (projectFirst _ _).comp (projectSecond _ _)
  let legsR : Program _ (List (CEnd × StartRep)) I cERLB := (projectSecond _ _).comp (projectSecond _ _)
  let c : Program _ SNC I sNCB := (sCtxProgram.comp p).fanout nsP
  let vs : Program _ (List MacroVertex) I (listBitEncoding vertB) :=
    (projectSecond tableB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp p))
  let coupons : Program _ (List (CEnd × StartRep)) I cERLB :=
    flatMapWithProgram (enumProgram vs) ((vertexCouponProgram B).comp ((entProgram _).fanout (inProgram c)))
  let owners : Program _ (List (CEnd × StartRep)) I cERLB :=
    flatMapWithProgram vs (vertexOwnerProgram.comp ((entProgram vertB).fanout (inProgram c)))
  let cutE : Program (((ℕ × ℕ) × StartRep) × StIn) (CEnd × StartRep)
      (prodBitEncoding (prodBitEncoding (prodBitEncoding NB NB) startRepBits) I) cERB :=
    (ownEndProgram ((projectFirst _ _).comp (entProgram _)) (constant _ BB false)).fanout ((projectSecond _ _).comp (entProgram _))
  appP (appP (appP coupons owners) (mapWithProgram cutsR cutE)) legsR

/-- **The program of the starts computes them in the form of the program.** -/
theorem startsProgram_run (B : ℕ) (nsP : Program StIn (List StrandStart) stInB (listBitEncoding sSB)) (p : MacroState)
    (cutsR : List ((ℕ × ℕ) × StartRep)) (legsR : List (CEnd × StartRep)) :
    (startsProgram B nsP).run (p, (cutsR, legsR)) =
      startsRepT B (sCtxOf p) (nsP.run (p, (cutsR, legsR))) p.1.2.2 cutsR legsR := by
  simp only [startsProgram, appP_run, flatMapWithProgram_run, enumProgram_run, mapWithProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, sCtxProgram_run, vertexCouponProgram_run,
    vertexOwnerProgram_run, ownEndProgram_run, constant_run, startsRepT]

/-! ## The program lists the starting ends -/

/-- Pairing entries with their indices is a map over the range of the length. -/
alias mapIdx_pair_eq := SymPlGH.Record.Direct.CutGraph.mapIdx_pair_eq_range

/-- A flat map is a flat map over the range of the length. -/
theorem flatMap_eq_range {α β : Type} (l : List α) (d : α) (f : α → List β) :
    l.flatMap f = (List.range l.length).flatMap fun i => f (l.getD i d) := by
  have h : l = (List.range l.length).map fun i => l.getD i d := by
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  conv_lhs => rw [h]
  rw [List.flatMap_map]

/-- Filtering the range of `B` by `i < n` gives the range of `n` when `n ≤ B`. -/
theorem filter_range_lt {n B : ℕ} (h : n ≤ B) : (List.range B).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    simp
  · intro a ha
    simpa using List.mem_range.mp ha

/-- The port length of the start context is the port length. -/
theorem portLenT_sCtxOf (p : MacroState) : portLenT (sCtxOf p) = portLen p := funext (portLen_eq_lens p)

/-- The word length of the start context is the length of the word. -/
theorem wordLenT_sCtxOf (p : MacroState) (w : ℕ) : wordLenT (sCtxOf p) w = (p.1.1.word w).length := by
  show (lensOf (drawingProg p)).getD (min w p.1.1.length) 0 = _
  rw [lensOf_getD]
  unfold len
  rw [← List.length_map Prod.fst, word_eraseDecorated, drawingProg_word_min]

/-- **The pass over the words of a target is the end of the target at the position.** -/
theorem wEnd_sCtxOf (p : MacroState) (r : SymPlGH.Record.Direct.Expr) (m : ℕ) :
    wEnd ((tgtBlocks r).map fun wb => (wb, wordLenT (sCtxOf p) wb.1)) m =
      ((Expr.tgtEnds p.1.1 r)[m]?).getD ((0, 0), false) := by
  unfold wEnd
  have h := foldl_walkStep (fun w => (p.1.1.word w).length) (tgtBlocks r) m
  rw [tgtEndWalk_eq] at h
  simp only [wordLenT_sCtxOf]
  rw [h]

/-- The starts at a port of a coupon node of length at most the bound. -/
theorem couponPortT_sCtxOf {B : ℕ} (p : MacroState) (ns : List StrandStart) (v k : ℕ)
    (hB : portLen p (portOf p v k) ≤ B) :
    couponPortT B (sCtxOf p) ns v k (portOf p v k) (portLenT (sCtxOf p) (portOf p v k)) =
      ((List.range (portLen p (portOf p v k))).filter fun i =>
        portDir p (portOf p v k) i || portResetL ns p (portOf p v k) i).map fun i =>
          (.term v k i, portRep p v k i) := by
  rw [portLenT_sCtxOf]
  unfold couponPortT
  rw [filter_range_lt hB]
  simp only [sCtxOf, portDirT_label, portResetT_label, portRep, ribbonPos]

/-- The reads at a port of an owner. -/
theorem ownerPortT_sCtxOf {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}
    (hF : PortFacts listOne tsrc p) (ns : List StrandStart) {v k : ℕ} (hv : v < p.1.2.2.length) {r :
        SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt p v).1 = .inr r) (hk : k < (vertexAt p v).2.length) :
    ownerPortT (sCtxOf p) ns (portOf p v k) (portLenT (sCtxOf p) (portOf p v k))
        (portOffT (sCtxOf p) (vertexAt p v).2 k) ((tgtBlocks r).map fun wb => (wb, wordLenT (sCtxOf p) wb.1)) =
      (((portReadsOf p v k).filter fun iv => portResetL ns p (portOf p v k) iv.1).filter fun iv =>
        !portDir p (portOf p v k) iv.1).map fun iv => (exposedEnd p v k iv.1, portRep p v k iv.1) := by
  have hoff : portOffT (sCtxOf p) (vertexAt p v).2 k = portOffset p v k := by
    unfold portOffT portOffset
    rw [portLenT_sCtxOf]
  rw [hoff, portLenT_sCtxOf]
  unfold ownerPortT
  have hres : ((readListAt (portLen p (portOf p v k)) (portOf p v k) (sCtxOf p).2.1).filter fun iv =>
      resetLabT (sCtxOf p).1 ns (portOf p v k) iv.1 (portLen p (portOf p v k))) =
      (portReadsOf p v k).filter fun iv => portResetL ns p (portOf p v k) iv.1 := by
    refine List.filter_congr fun iv hiv => ?_
    have hr := (mem_readList_iff.mp hiv).2.2
    unfold resetLabT portResetL
    rw [hr, Bool.true_and]
    simp only [sCtxOf, labAtT_label]
  rw [hres]
  simp only [wEnd_sCtxOf]
  simp only [sCtxOf, portDirT_label]
  refine List.map_congr_left fun iv hiv => ?_
  have hi : iv.1 < portLen p (portOf p v k) :=
    (mem_readList_iff.mp (List.mem_filter.mp (List.mem_filter.mp hiv).1).1).2.1
  obtain ⟨hlt, he⟩ := exposedEnd_owner hF hv hr hk hi
  rw [he, List.getElem?_eq_getElem hlt, Option.getD_some]
  rfl

/-- The starts at the coupon nodes, their ports of length at most the bound. -/
theorem couponParts_sCtxOf {B : ℕ} (p : MacroState) (ns : List StrandStart)
    (hB : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ∀ q ∈ v.2, portLen p q ≤ B) :
    (p.1.2.2.mapIdx fun v vtx => (v, vtx)).flatMap (fun vv => vertexCouponT B (sCtxOf p) ns vv.1 vv.2) =
      couponPortStartsR ns p := by
  rw [mapIdx_pair_eq _ (.inl 0, []), List.flatMap_map]
  unfold couponPortStartsR
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.mp hv
  change vertexCouponT B (sCtxOf p) ns v (vertexAt p v) = _
  unfold vertexCouponT
  cases hl : (vertexAt p v).1 with
  | inl l =>
      simp only []
      rw [mapIdx_pair_eq _ (0, false), List.flatMap_map]
      refine List.flatMap_congr fun k hk => ?_
      exact couponPortT_sCtxOf p ns v k (hB _ (vertexAt_mem p hv') l hl _ (portOf_mem p (List.mem_range.mp hk)))
  | inr r => rfl

/-- The reads at the owners. -/
theorem ownerParts_sCtxOf {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}
    (hF : PortFacts listOne tsrc p) (ns : List StrandStart) :
    p.1.2.2.flatMap (vertexOwnerT (sCtxOf p) ns) = readStartsR ns p := by
  rw [flatMap_eq_range _ (.inl 0, [])]
  unfold readStartsR
  refine List.flatMap_congr fun v hv => ?_
  have hv' := List.mem_range.mp hv
  change vertexOwnerT (sCtxOf p) ns (vertexAt p v) = _
  unfold vertexOwnerT
  cases hl : (vertexAt p v).1 with
  | inr r =>
      simp only []
      rw [mapIdx_pair_eq _ (0, false), List.flatMap_map]
      refine List.flatMap_congr fun k hk => ?_
      exact ownerPortT_sCtxOf hF ns hv' hl (List.mem_range.mp hk)
  | inl l => rfl

/-- **The program lists the starting ends with their representatives** (Lemma 14.34): when the ports of the coupon
nodes have length at most `B`, the program computes `startsRepList` at the labels its program of labels computes. -/
theorem startsProgram_spec {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}
    (hF : PortFacts listOne tsrc p) {B : ℕ} (hB : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ∀ q ∈ v.2, portLen p q ≤ B)
    (nsP : Program StIn (List StrandStart) stInB (listBitEncoding sSB)) (cutsR : List ((ℕ × ℕ) × StartRep))
    (legsR : List (CEnd × StartRep)) :
    (startsProgram B nsP).run (p, (cutsR, legsR)) = startsRepList (nsP.run (p, (cutsR, legsR))) p cutsR legsR := by
  rw [startsProgram_run]
  unfold startsRepT startsRepList
  rw [couponParts_sCtxOf p _ hB, ownerParts_sCtxOf hF]

end SymPlGH.Record.Direct.CutGraph
