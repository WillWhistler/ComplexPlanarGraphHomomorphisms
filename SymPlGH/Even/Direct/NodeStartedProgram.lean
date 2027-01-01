module

public import SymPlGH.Even.Direct.Cut.CutStartsProgram
public import SymPlGH.Even.Direct.NodeStartedLabels
public import SymPlGH.Even.Direct.Cut.CutStartLetterProgram
public import SymPlGH.Even.Direct.Cut.CutVirtProgram

/-!
# The labels the nodes start as a program

Lemmas 14.34 and 14.37 (no word is
expanded) and Lemma 14.34 (the read of a label that a node starts continues its strand).

The labels the nodes start (`nodeStartedLabels`) are computed by one program from the state and the free legs with the
representatives of their strands (`nodeStartedProgram`, `nodeStartedProgram_run`), given the node tables as programs and
the flags of the tables at an index as programs:

* at a coupon node off list `1`, the labels of the leaving positions of its ports below a bound `B`, read off the
  replayed program of the starts (`couponLabelsProgram`);
* at an owner, for every coupon of its recipe and every free leg with a representative on a ribbon, the test of the leg
  (`startEndAtProgram`: the flags of a table at the lengths of its words, the datum coupon of an occurrence and the
  leg of a decoder from the windows of the word program) and the start of the representative (`legLabelProgram`).

The representative starts whose labels no node starts are the reset starts (`resetStartsProgram`,
`resetStartsProgram_run`; `resetStarts_eq` at a terminal state).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg hiding readsProgram readsProgram_run readEntryProgram readEntryProgram_run appP
  appP_run
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run entProgram entProgram_run
  inProgram inProgram_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

/-! ## The forms of the program -/

section Forms

variable {n : ℕ} {S : CouponSignature n} (NT : NodeTables S)

/-- The labels at the leaving positions of a port below a bound, from the context. -/
def portLabelsT (B : ℕ) (c : SCtx) (q : ℕ × Bool) (m : ℕ) : List StrandStart :=
  (((List.range B).filter fun i => decide (i < m)).filter fun i => portDirT c.1 q i m).filterMap fun i =>
    labAtT c.1 q i m

/-- The labels the coupon nodes off list `1` start, in the form of the program. -/
def couponLabelsT (B : ℕ) (c : SCtx) (vs : List MacroVertex) : List StrandStart :=
  vs.flatMap fun vtx => match vtx.1 with
    | .inl l => if NT.listOne l then [] else vtx.2.flatMap fun q => portLabelsT B c q (portLenT c q)
    | .inr _ => []

/-- The test of a free leg at a coupon in the form of the program: the lengths of the words from the context, the
datum coupon of an occurrence and the leg of a decoder from the windows. -/
def startEndAtT (b : ℕ) (c : SCtx) (wins : List WInfo) (ws : WordProgram) (cp : ℕ × ℕ × ℕ) : CEnd → Bool
  | .own x bo =>
      if NT.listOne cp.1 then
        (!bo && decide (x.1 = cp.2.2) &&
          (NT.freshFlags cp.1 (wordLenT c cp.2.1) (wordLenT c cp.2.2)).getD x.2 false) ||
        (bo && decide (x.1 = cp.2.1) && (NT.inFlags cp.1 (wordLenT c cp.2.1) (wordLenT c cp.2.2)).getD x.2 false)
      else
        !bo && decide (x.1 = cp.2.2) && match occPair NT b wins cp.1 cp.2.1 cp.2.2 with
          | some k => !((decLegW NT b wins ws cp.1 cp.2.2 k.val).isSome && decide (x.2 + 1 = wordLenT c cp.2.2))
          | none => false
  | .term _ _ _ => false

/-- The start at a place of a ribbon from the replayed program of the starts. -/
def placeLabelT (ts : TableState) (ej : ℕ × ℕ) : StrandStart :=
  ((((ts.1.word (tableAddr ts.2 ej.1))[ej.2]?).map DecoLetter.erase).getD ((0, false), (0, 0))).2

/-- The label of a free leg at a coupon in the form of the program. -/
def legLabelT (b : ℕ) (c : SCtx) (wins : List WInfo) (ws : WordProgram) (cp : ℕ × ℕ × ℕ)
    (sr : CEnd × StartRep) : Option StrandStart :=
  match sr.2 with
  | .port e j => if startEndAtT NT b c wins ws cp sr.1 then some (placeLabelT c.1 (e, j)) else none
  | .virt _ => none

/-- The coupons of a recipe from its postfix tokens. -/
def couponsT (r : SymPlGH.Record.Direct.Expr) : List (ℕ × ℕ × ℕ) :=
  (r.serialize.filter fun t => decide (t.1 = 0)).map fun t => (t.2.1, t.2.2.1, t.2.2.2)

/-- The labels the owners start, from the free legs, in the form of the program. -/
def legLabelsT (b : ℕ) (c : SCtx) (wins : List WInfo) (ws : WordProgram) (vs : List MacroVertex)
    (legsR : List (CEnd × StartRep)) : List StrandStart :=
  vs.flatMap fun vtx => match vtx.1 with
    | .inr r => (couponsT r).flatMap fun cp => legsR.filterMap (legLabelT NT b c wins ws cp)
    | .inl _ => []

/-! ## The forms are the lists -/

/-- **The coupons of a recipe are read off its postfix tokens.** -/
theorem couponsT_eq : ∀ r : SymPlGH.Record.Direct.Expr, couponsT r = recipeTriples r
  | .coupon l s t => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by
      have hf := couponsT_eq f
      have hg := couponsT_eq g
      unfold couponsT at hf hg ⊢
      simp [Expr.serialize, List.filter_append, hf, hg, recipeTriples]
  | .tensor f g => by
      have hf := couponsT_eq f
      have hg := couponsT_eq g
      unfold couponsT at hf hg ⊢
      simp [Expr.serialize, List.filter_append, hf, hg, recipeTriples]

/-- The place label read at the labelled table is the representative start of the port. -/
theorem placeLabelT_label (p : MacroState) (e j : ℕ) : placeLabelT (labelTable p) (e, j) = repStart p (.port e j) := by
  show (((((labelTable p).1.word (tableAddr (labelTable p).2 e))[j]?).map DecoLetter.erase).getD
    ((0, false), (0, 0))).2 = (positionLabel p (e, j)).getD (0, 0)
  rw [positionLabel_table]
  have ht : tableAddr (labelTable p).2 e = tableAddr' (labelTable p).2 e := rfl
  rw [ht]
  cases ((labelTable p).1.word (tableAddr' (labelTable p).2 e))[j]? <;> rfl

/-- **The labels at the leaving positions of the coupon nodes in the form of the program** are those of the coupon
nodes off list `1`, when their ports have length at most the bound. -/
theorem couponLabelsT_sCtxOf {B : ℕ} (p : MacroState)
    (hB : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ∀ q ∈ v.2, portLen p q ≤ B) :
    couponLabelsT NT B (sCtxOf p) p.1.2.2 = couponStartLabels NT p := by
  unfold couponLabelsT couponStartLabels
  refine List.flatMap_congr fun v hv => ?_
  cases hl : v.1 with
  | inl l =>
      simp only []
      split_ifs
      · rfl
      · refine List.flatMap_congr fun q hq => ?_
        unfold portLabelsT
        rw [portLenT_sCtxOf, filter_range_lt (hB v hv l hl q hq)]
        simp only [sCtxOf, portDirT_label, labAtT_label]
  | inr r => rfl

/-- **The test of a free leg in the form of the program is the test of the leg**, the node tables given as
programs. -/
theorem startEndAtT_eq {b : ℕ} (P : NodeTablePrograms NT b) (hb : 1 ≤ b) (p : MacroState) (cp : ℕ × ℕ × ℕ)
    (s : CEnd) : startEndAtT NT b (sCtxOf p) (windowsOf b p.1.1) p.1.1 cp s = startEndAt NT p cp s := by
  have hocc : occPair NT b (windowsOf b p.1.1) cp.1 cp.2.1 cp.2.2 =
      NT.occOf cp.1 (p.1.1.word cp.2.1) (p.1.1.word cp.2.2) := by
    unfold occPair
    rw [portBW_eq, portBW_eq]
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
    exact occOf_bounded P _ _ _
  cases s with
  | term v k i => rfl
  | own x bo =>
      unfold startEndAtT startEndAt
      rw [wordLenT_sCtxOf, wordLenT_sCtxOf, hocc]
      cases NT.occOf cp.1 (p.1.1.word cp.2.1) (p.1.1.word cp.2.2) with
      | none => rfl
      | some k => simp only [decLegW_eq hb]

/-- **The labels the owners start in the form of the program** are those of the free legs. -/
theorem legLabelsT_eq {b : ℕ} (P : NodeTablePrograms NT b) (hb : 1 ≤ b) (p : MacroState)
    (legsR : List (CEnd × StartRep)) :
    legLabelsT NT b (sCtxOf p) (windowsOf b p.1.1) p.1.1 p.1.2.2 legsR = legStartLabels NT p legsR := by
  unfold legLabelsT legStartLabels
  refine List.flatMap_congr fun v _ => ?_
  cases v.1 with
  | inl l => rfl
  | inr r =>
      simp only [couponsT_eq]
      refine List.flatMap_congr fun cp _ => List.filterMap_congr rfl fun sr _ => ?_
      unfold legLabelT legLabelAt
      cases sr.2 with
      | port e j =>
          rw [startEndAtT_eq NT P hb]
          show _ = (if startEndAt NT p cp sr.1 then some (repStart p (.port e j)) else none)
          rw [← placeLabelT_label]
          rfl
      | virt y => rfl

end Forms

/-! ## The programs -/

section Programs

variable {n : ℕ} {S : CouponSignature n} {NT : NodeTables S} {b : ℕ}

/-- The bit encoding of the input of the position program. -/
abbrev posInB : BitEncoding ((ℕ × Bool) × (ℕ × (ℕ × TableState))) :=
  prodBitEncoding PB (prodBitEncoding NB (prodBitEncoding NB TSB))

/-- **The label at a position of a port**, input `(q, (i, (m, ts)))`: one descent of the replayed program of the
starts. -/
def labAtProgram : Program ((ℕ × Bool) × (ℕ × (ℕ × TableState))) (Option StrandStart) posInB
    (optionBitEncoding sSB) :=
  let I := posInB
  let e : Program _ ℕ I NB := (projectFirst NB BB).comp (projectFirst _ _)
  let bq : Program _ Bool I BB := (projectSecond NB BB).comp (projectFirst _ _)
  let i : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let m : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let ts : Program _ TableState I TSB := (projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ _))
  let j : Program _ ℕ I NB := ifProgram bq (subtract.comp ((subtract.comp (m.fanout (constant I NB 1))).fanout i)) i
  let a : Program _ ℕ I NB := tableAddrProgram.comp (e.fanout ((projectSecond _ _).comp ts))
  let lt : Program _ (Option (Letter × (ℕ × ℕ))) I (optionBitEncoding LabB) :=
    decoLetterAtProgram.comp (((projectFirst _ _).comp ts).fanout (a.fanout j))
  optCase lt ((0, false), (0, 0)) ((optionSome sSB).comp ((projectSecond PB sSB).comp (projectFirst LabB I)))
    (constant I _ none)

/-- Running the program `labAtProgram` on `(q, (i, (m, ts)))` returns `labAtT ts q i m`. -/
theorem labAtProgram_run (q : ℕ × Bool) (i m : ℕ) (ts : TableState) :
    labAtProgram.run (q, (i, (m, ts))) = labAtT ts q i m := by
  simp only [labAtProgram]
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, decoLetterAtProgram_run,
    tableAddrProgram_run, ifProgram_run, subtract_run, constant_run]
  unfold labAtT
  have key : ∀ o : Option (Letter × (ℕ × ℕ)), (match o with
      | some a => (optionSome sSB).run a.2
      | none => none) = o.map Prod.snd := fun o => by cases o <;> rfl
  cases q.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> rename_i h <;> rw [h] <;> rfl

/-- The bit encoding of the input of the place label program. -/
abbrev pLInB : BitEncoding (((ℕ × Bool) × ℕ) × SCtx) := prodBitEncoding (prodBitEncoding PB NB) sCtxB

/-- **The labels at the leaving positions of a port** below the bound `B`, input `((q, m), ctx)`. -/
def portLabelsProgram (B : ℕ) : Program (((ℕ × Bool) × ℕ) × SCtx) (List StrandStart) pLInB (listBitEncoding sSB) :=
  let I := pLInB
  let q : Program _ (ℕ × Bool) I PB := (projectFirst PB NB).comp (projectFirst _ _)
  let m : Program _ ℕ I NB := (projectSecond PB NB).comp (projectFirst _ _)
  let ts : Program _ TableState I TSB := (projectFirst _ _).comp (projectSecond _ _)
  let pos0 : Program _ (List ℕ) I (listBitEncoding NB) := constant I _ (List.range B)
  let pos1 : Program _ (List ℕ) I (listBitEncoding NB) := filterWithProgram pos0 (ltP (entProgram NB) (inProgram m))
  let pos2 : Program _ (List ℕ) I (listBitEncoding NB) :=
    filterWithProgram pos1 (portDirProgram.comp ((inProgram q).fanout ((entProgram NB).fanout ((inProgram m).fanout (inProgram ts)))))
  (compactOptionFramedList sSB (0, 0)).comp
    (mapWithProgram pos2 (labAtProgram.comp ((inProgram q).fanout ((entProgram NB).fanout ((inProgram m).fanout (inProgram ts))))))

/-- Running the program `portLabelsProgram B` on `((q, m), c)` returns `portLabelsT B c q m`. -/
theorem portLabelsProgram_run (B : ℕ) (q : ℕ × Bool) (m : ℕ) (c : SCtx) :
    (portLabelsProgram B).run ((q, m), c) = portLabelsT B c q m := by
  obtain ⟨ts, sts, ⟨lens, tbl⟩, L⟩ := c
  simp only [portLabelsProgram, Program.comp_run, compactOptionFramedList_run, mapWithProgram_run, filterWithProgram_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, constant_run, ltP_run, entProgram_run, inProgram_run,
    portDirProgram_run, labAtProgram_run, portLabelsT]
  rw [List.filterMap_map]
  rfl

/-- **The labels the coupon nodes off list `1` start**, input `(vertices, ctx)`. -/
def couponLabelsProgram (P : NodeTablePrograms NT b) (B : ℕ) :
    Program (List MacroVertex × SCtx) (List StrandStart) (prodBitEncoding (listBitEncoding vertB) sCtxB)
      (listBitEncoding sSB) :=
  let I := prodBitEncoding (listBitEncoding vertB) sCtxB
  let vs : Program _ (List MacroVertex) I (listBitEncoding vertB) := projectFirst _ _
  let c : Program _ SCtx I sCtxB := projectSecond _ _
  let J := prodBitEncoding vertB I
  let vtx : Program (MacroVertex × _) MacroVertex J vertB := entProgram vertB
  let kinds : Program _ (Option ℕ × Option SymPlGH.Record.Direct.Expr) J _ :=
    kindProgram.comp ((projectFirst _ RB).comp vtx)
  let K := prodBitEncoding NB J
  let l : Program (ℕ × _) ℕ K NB := projectFirst NB J
  let ports : Program (ℕ × _) (List (ℕ × Bool)) K RB := (projectSecond _ RB).comp (vtx.comp (projectSecond NB J))
  let cK : Program (ℕ × _) SCtx K sCtxB := (inProgram c).comp (projectSecond NB J)
  let lt : Program (ℕ × _) (List ℕ × List (ℕ × ℕ)) K (prodBitEncoding LNB tableB) :=
    (projectFirst _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cK))
  let port : Program ((ℕ × Bool) × _) (List StrandStart) (prodBitEncoding PB K) (listBitEncoding sSB) :=
    (portLabelsProgram B).comp (((entProgram PB).fanout (portLenProgram.comp ((entProgram PB).fanout (inProgram lt)))).fanout
      (inProgram cK))
  flatMapWithProgram vs (optCase ((projectFirst _ _).comp kinds) 0
    (ifProgram (P.listOne.comp l) (constant K _ []) (flatMapWithProgram ports port)) (constant J _ []))

/-- Running the program `couponLabelsProgram P B` on `(vs, c)` returns `couponLabelsT NT B c vs`. -/
theorem couponLabelsProgram_run (P : NodeTablePrograms NT b) (B : ℕ) (vs : List MacroVertex) (c : SCtx) :
    (couponLabelsProgram P B).run (vs, c) = couponLabelsT NT B c vs := by
  obtain ⟨ts, sts, ⟨lens, tbl⟩, L⟩ := c
  unfold couponLabelsT
  simp only [couponLabelsProgram, flatMapWithProgram_run, projectFirst_run]
  refine List.flatMap_congr fun vtx _ => ?_
  obtain ⟨kind, row⟩ := vtx
  rw [optCase_run]
  cases kind with
  | inl l =>
      simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inl, Program.fanout_run,
        optionSome_run, constant_run, ifProgram_run, P.listOne_run, entProgram_run]
      split_ifs
      · rfl
      · simp only [flatMapWithProgram_run, Program.comp_run, Program.fanout_run, entProgram_run, inProgram_run, projectFirst_run,
          projectSecond_run, portLenProgram_run, portLabelsProgram_run]
        rfl
  | inr r =>
      simp [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inr, Program.fanout_run,
        constant_run, entProgram_run]

/-- The context of the legs: the context of the starts, the windows of the word program and the word program. -/
abbrev LgCtx := SCtx × (List WInfo × WordProgram)

/-- The bit encoding of the leg context. -/
abbrev lgCtxB : BitEncoding LgCtx := prodBitEncoding sCtxB (prodBitEncoding wIsB WPB)

/-- The bit encoding of a coupon triple. -/
abbrev CpB : BitEncoding (ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB NB)

/-- The bit encoding of the input of the flag program. -/
abbrev flagAtB : BitEncoding (ℕ × ((ℕ × ℕ) × ℕ)) := prodBitEncoding NB (prodBitEncoding (prodBitEncoding NB NB) NB)

/-- The bit encoding of the input of the start end program. -/
abbrev tInB : BitEncoding (CEnd × ((ℕ × ℕ × ℕ) × LgCtx)) := prodBitEncoding cEndBits (prodBitEncoding CpB lgCtxB)

/-- **The test of a free leg at a coupon**, input `(s, (c, ctx))`, the flags of the tables at an index given as
programs. -/
def startEndAtProgram (P : NodeTablePrograms NT b) (freshAtP inAtP : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB) :
    Program (CEnd × ((ℕ × ℕ × ℕ) × LgCtx)) Bool tInB BB :=
  let I := tInB
  let cd : Program _ (ℕ × ℕ × ℕ × ℕ) I cEndCodeBits := cEndCodeProgram.comp (projectFirst _ _)
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp cd
  let x1 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp cd)
  let x2 : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp cd))
  let bo : Program _ Bool I BB :=
    eqP ((projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp cd))) (constant I NB 1)
  let cp : Program _ (ℕ × ℕ × ℕ) I CpB := (projectFirst CpB _).comp (projectSecond _ _)
  let l : Program _ ℕ I NB := (projectFirst NB _).comp cp
  let sA : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp cp)
  let tA : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp cp)
  let ctx : Program _ LgCtx I lgCtxB := (projectSecond CpB _).comp (projectSecond _ _)
  let c : Program _ SCtx I sCtxB := (projectFirst _ _).comp ctx
  let ww : Program _ (List WInfo × WordProgram) I (prodBitEncoding wIsB WPB) := (projectSecond _ _).comp ctx
  let lens : Program _ (List ℕ) I LNB :=
    (projectFirst LNB tableB).comp ((projectFirst _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c)))
  let L : Program _ ℕ I NB := (projectSecond _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c))
  let ns : Program _ ℕ I NB := (selectFramedListGetD NB 0).comp ((minNatural.comp (sA.fanout L)).fanout lens)
  let nt : Program _ ℕ I NB := (selectFramedListGetD NB 0).comp ((minNatural.comp (tA.fanout L)).fanout lens)
  let fr : Program _ Bool I BB := freshAtP.comp (l.fanout ((ns.fanout nt).fanout x2))
  let ri : Program _ Bool I BB := inAtP.comp (l.fanout ((ns.fanout nt).fanout x2))
  let tbl : Program _ Bool I BB :=
    ifProgram (andP (notP bo) (andP (eqP x1 tA) fr)) (constant I BB true) (andP bo (andP (eqP x1 sA) ri))
  let occ : Program _ (Option ℕ) I (optionBitEncoding NB) := (occOptProgram P).comp ((l.fanout (sA.fanout tA)).fanout
      ww)
  let J := prodBitEncoding NB I
  let leg : Program (ℕ × _) (Option ℕ) J (optionBitEncoding NB) :=
    (decLegProgram P).comp ((projectFirst NB I).fanout (((inProgram l).fanout ((inProgram sA).fanout (inProgram tA))).fanout (inProgram ww)))
  let notLeg : Program (ℕ × _) Bool J BB :=
    notP (andP ((optionIsSome NB).comp leg) (eqP (successor.comp (inProgram x2)) (inProgram nt)))
  let ocb : Program _ Bool I BB := andP (notP bo) (andP (eqP x1 tA) (optCase occ 0 notLeg (constant I BB false)))
  andP (eqP tag (constant I NB 0)) (ifProgram (P.listOne.comp l) tbl ocb)

/-- Running the start end program decides whether a coupon end starts a label. -/
theorem startEndAtProgram_run (P : NodeTablePrograms NT b) (freshAtP inAtP : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB
    BB)
    (hfr : ∀ l m m' j, freshAtP.run (l, ((m, m'), j)) = (NT.freshFlags l m m').getD j false)
    (hin : ∀ l m m' j, inAtP.run (l, ((m, m'), j)) = (NT.inFlags l m m').getD j false)
    (s : CEnd) (cp : ℕ × ℕ × ℕ) (c : SCtx) (wins : List WInfo) (ws : WordProgram) :
    (startEndAtProgram P freshAtP inAtP).run (s, (cp, (c, (wins, ws)))) = startEndAtT NT b c wins ws cp s := by
  obtain ⟨ts, sts, ⟨lens, tbl⟩, L⟩ := c
  obtain ⟨l, s', t⟩ := cp
  cases s with
  | term v k i =>
      simp [startEndAtProgram, startEndAtT, andP_run, eqP_run, Program.comp_run, projectFirst_run, cEndCodeProgram_run,
        CEnd.code, constant_run]
  | own x bo =>
      simp only [startEndAtProgram, andP_run, eqP_run, ifProgram_run, notP_run, Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, cEndCodeProgram_run, CEnd.code, constant_run, P.listOne_run, hfr, hin,
        selectFramedListGetD_run, minNatural_run, startEndAtT, wordLenT]
      rw [optCase_run]
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, occOptProgram_run]
      cases bo <;> cases NT.listOne l <;> cases occPair NT b wins l s' t <;>
        simp [decLegProgram_run, optionIsSome_run, successor_run, inProgram_run, List.getD_eq_getElem?_getD,
          CEnd.code] <;>
        rfl

/-- The bit encoding of the input of the leg label program. -/
abbrev lLInB : BitEncoding ((CEnd × StartRep) × ((ℕ × ℕ × ℕ) × LgCtx)) := prodBitEncoding cERB (prodBitEncoding CpB
    lgCtxB)

/-- **The label of a free leg at a coupon**, input `(sr, (c, ctx))`. -/
def legLabelProgram (P : NodeTablePrograms NT b) (freshAtP inAtP : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB) :
    Program ((CEnd × StartRep) × ((ℕ × ℕ × ℕ) × LgCtx)) (Option StrandStart) lLInB (optionBitEncoding sSB) :=
  let I := lLInB
  let s : Program _ CEnd I cEndBits := (projectFirst cEndBits startRepBits).comp (projectFirst _ _)
  let rep : Program _ StartRep I startRepBits := (projectSecond cEndBits startRepBits).comp (projectFirst _ _)
  let place : Program _ (Option (ℕ × ℕ)) I (optionBitEncoding (prodBitEncoding NB NB)) :=
    (twoWaySumProgram (optionSome (prodBitEncoding NB NB)) (constant _ _ none)).comp (startRepSumProgram.comp rep)
  let test : Program _ Bool I BB := (startEndAtProgram P freshAtP inAtP).comp (s.fanout (projectSecond _ _))
  let ts : Program _ TableState I TSB :=
    (projectFirst TSB _).comp ((projectFirst sCtxB _).comp ((projectSecond CpB _).comp (projectSecond _ _)))
  let J := prodBitEncoding (prodBitEncoding NB NB) I
  let e : Program _ ℕ J NB := (projectFirst NB NB).comp (projectFirst _ I)
  let j : Program _ ℕ J NB := (projectSecond NB NB).comp (projectFirst _ I)
  let lab : Program _ StrandStart J sSB :=
    (projectSecond PB _).comp ((optionGetD LabB ((0, false), (0, 0))).comp (decoLetterAtProgram.comp
      (((projectFirst _ _).comp (inProgram ts)).fanout ((tableAddrProgram.comp (e.fanout ((projectSecond _ _).comp
        (inProgram ts)))).fanout j))))
  optCase place (0, 0) (ifProgram (inProgram test) ((optionSome sSB).comp lab) (constant J _ none)) (constant I _ none)

/-- Running the leg label program returns the label started at a leg. -/
theorem legLabelProgram_run (P : NodeTablePrograms NT b) (freshAtP inAtP : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB)
    (hfr : ∀ l m m' j, freshAtP.run (l, ((m, m'), j)) = (NT.freshFlags l m m').getD j false)
    (hin : ∀ l m m' j, inAtP.run (l, ((m, m'), j)) = (NT.inFlags l m m').getD j false)
    (sr : CEnd × StartRep) (cp : ℕ × ℕ × ℕ) (c : SCtx) (wins : List WInfo) (ws : WordProgram) :
    (legLabelProgram P freshAtP inAtP).run (sr, (cp, (c, (wins, ws)))) = legLabelT NT b c wins ws cp sr := by
  obtain ⟨s, r⟩ := sr
  simp only [legLabelProgram]
  rw [optCase_run]
  cases r with
  | port e j =>
      simp only [Program.comp_run, startRepSumProgram_run, StartRep.toSum, twoWaySumProgram_run_inl, optionSome_run,
        projectFirst_run, projectSecond_run, ifProgram_run, inProgram_run, Program.fanout_run,
        startEndAtProgram_run P freshAtP inAtP hfr hin, legLabelT, placeLabelT, optionGetD_run,
        decoLetterAtProgram_run, tableAddrProgram_run, constant_run]
  | virt y =>
      simp [Program.comp_run, startRepSumProgram_run, StartRep.toSum, twoWaySumProgram_run_inr, constant_run, legLabelT]

/-- The coupons of a recipe as a program, from its postfix tokens. -/
def couponsProgram {I : Type} {eI : BitEncoding I} (r : Program I SymPlGH.Record.Direct.Expr eI exprBits) :
    Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding CpB) :=
  let toks : Program I (List Token) eI (listBitEncoding tokenBits) := exprTokensProgram.comp r
  let K := prodBitEncoding tokenBits eI
  let tk : Program (Token × I) Token K tokenBits := entProgram tokenBits
  mapWithProgram (filterWithProgram toks (eqP ((projectFirst NB _).comp tk) (constant K NB 0))) ((projectSecond NB _).comp tk)

/-- Running the program `couponsProgram r` on `i` returns `couponsT (r.run i)`. -/
theorem couponsProgram_run {I : Type} {eI : BitEncoding I} (r : Program I SymPlGH.Record.Direct.Expr eI exprBits)
    (i : I) : (couponsProgram r).run i = couponsT (r.run i) := by
  simp only [couponsProgram, mapWithProgram_run, filterWithProgram_run, Program.comp_run, exprTokensProgram_run, eqP_run,
    projectFirst_run, projectSecond_run, entProgram_run, constant_run, couponsT]
  rfl

/-- The bit encoding of the input of the leg labels program. -/
abbrev lsInB : BitEncoding ((List MacroVertex × List (CEnd × StartRep)) × LgCtx) :=
  prodBitEncoding (prodBitEncoding (listBitEncoding vertB) cERLB) lgCtxB

/-- **The labels the owners start, from the free legs**, input `((vertices, legs), ctx)`. -/
def legLabelsProgram (P : NodeTablePrograms NT b) (freshAtP inAtP : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB) :
    Program ((List MacroVertex × List (CEnd × StartRep)) × LgCtx) (List StrandStart) lsInB (listBitEncoding sSB) :=
  let I := lsInB
  let vs : Program _ (List MacroVertex) I (listBitEncoding vertB) := (projectFirst _ _).comp (projectFirst _ _)
  let legs : Program _ (List (CEnd × StartRep)) I cERLB := (projectSecond _ _).comp (projectFirst _ _)
  let ctx : Program _ LgCtx I lgCtxB := projectSecond _ _
  let J := prodBitEncoding vertB I
  let kinds : Program (MacroVertex × _) (Option ℕ × Option SymPlGH.Record.Direct.Expr) J _ :=
    kindProgram.comp ((projectFirst _ RB).comp (entProgram vertB))
  let K := prodBitEncoding exprBits J
  let r : Program (SymPlGH.Record.Direct.Expr × _) SymPlGH.Record.Direct.Expr K exprBits := projectFirst _ _
  let M := prodBitEncoding CpB K
  let N := prodBitEncoding cERB M
  let lab : Program ((CEnd × StartRep) × _) (Option StrandStart) N (optionBitEncoding sSB) :=
    (legLabelProgram P freshAtP inAtP).comp ((entProgram cERB).fanout ((inProgram (entProgram CpB)).fanout
      (inProgram (inProgram (inProgram (inProgram ctx))))))
  let perCoupon : Program ((ℕ × ℕ × ℕ) × _) (List StrandStart) M (listBitEncoding sSB) :=
    (compactOptionFramedList sSB (0, 0)).comp (mapWithProgram (inProgram (inProgram (inProgram legs))) lab)
  flatMapWithProgram vs (optCase ((projectSecond _ _).comp kinds) (.identity 0) (flatMapWithProgram (couponsProgram r) perCoupon)
    (constant J _ []))

/-- Running the leg labels program returns the labels started at the legs. -/
theorem legLabelsProgram_run (P : NodeTablePrograms NT b)
    (freshAtP inAtP : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB)
    (hfr : ∀ l m m' j, freshAtP.run (l, ((m, m'), j)) = (NT.freshFlags l m m').getD j false)
    (hin : ∀ l m m' j, inAtP.run (l, ((m, m'), j)) = (NT.inFlags l m m').getD j false)
    (vs : List MacroVertex) (legsR : List (CEnd × StartRep)) (c : SCtx) (wins : List WInfo) (ws : WordProgram) :
    (legLabelsProgram P freshAtP inAtP).run ((vs, legsR), (c, (wins, ws))) = legLabelsT NT b c wins ws vs legsR := by
  unfold legLabelsT
  simp only [legLabelsProgram, flatMapWithProgram_run, projectFirst_run, Program.comp_run]
  refine List.flatMap_congr fun vtx _ => ?_
  obtain ⟨kind, row⟩ := vtx
  rw [optCase_run]
  cases kind with
  | inl l =>
      simp [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inl, Program.fanout_run,
        constant_run, entProgram_run]
  | inr r =>
      simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inr, Program.fanout_run,
        optionSome_run, constant_run, entProgram_run, flatMapWithProgram_run, couponsProgram_run, projectSecond_run]
      refine List.flatMap_congr fun cp _ => ?_
      simp only [Program.comp_run, compactOptionFramedList_run, mapWithProgram_run, inProgram_run, projectSecond_run,
        Program.fanout_run, entProgram_run, legLabelProgram_run P freshAtP inAtP hfr hin]
      rw [List.filterMap_map]
      rfl

/-- **The labels the nodes start, from the state and the free legs** (Lemma 14.34), input
`(state, legs)`: the labels at the coupon nodes and the labels from the legs. -/
def nodeStartedProgram (P : NodeTablePrograms NT b) (freshAtP inAtP : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB)
    (B : ℕ) : Program (MacroState × List (CEnd × StartRep)) (List StrandStart) (prodBitEncoding macroStateBits cERLB)
      (listBitEncoding sSB) :=
  let I := prodBitEncoding macroStateBits cERLB
  let p : Program _ MacroState I macroStateBits := projectFirst _ _
  let legs : Program _ (List (CEnd × StartRep)) I cERLB := projectSecond _ _
  let c : Program _ SCtx I sCtxB := sCtxProgram.comp p
  let vs : Program _ (List MacroVertex) I (listBitEncoding vertB) :=
    (projectSecond tableB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp p))
  let ws : Program _ WordProgram I WPB := (projectFirst _ _).comp ((projectFirst _ _).comp p)
  let wins : Program _ (List WInfo) I wIsB := (windowsProgram b).comp ws
  appP ((couponLabelsProgram P B).comp (vs.fanout c))
    ((legLabelsProgram P freshAtP inAtP).comp ((vs.fanout legs).fanout (c.fanout (wins.fanout ws))))

/-- **The program of the labels the nodes start computes them** (Lemma 14.34), when the ports of the coupon nodes have
length at most `B`, the windows hold a letter and the flags of the tables at an index are given as programs. -/
theorem nodeStartedProgram_run (P : NodeTablePrograms NT b) (hb : 1 ≤ b)
    (freshAtP inAtP : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB)
    (hfr : ∀ l m m' j, freshAtP.run (l, ((m, m'), j)) = (NT.freshFlags l m m').getD j false)
    (hin : ∀ l m m' j, inAtP.run (l, ((m, m'), j)) = (NT.inFlags l m m').getD j false) {B : ℕ} {p : MacroState}
    (hB : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ∀ q ∈ v.2, portLen p q ≤ B) (legsR : List (CEnd × StartRep)) :
    (nodeStartedProgram P freshAtP inAtP B).run (p, legsR) = nodeStartedLabels NT p legsR := by
  simp only [nodeStartedProgram, appP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    sCtxProgram_run, windowsProgram_run, couponLabelsProgram_run, legLabelsProgram_run P freshAtP inAtP hfr hin]
  rw [couponLabelsT_sCtxOf NT p hB, legLabelsT_eq NT P hb p legsR]
  rfl

/-- **The reset starts from the state and the free legs** (Lemma 14.34), input `(state, legs)`: the
representative starts whose labels the program of the labels the nodes start does not list. -/
def resetStartsProgram (P : NodeTablePrograms NT b) (freshAtP inAtP : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB)
    (B : ℕ) : Program (MacroState × List (CEnd × StartRep)) (List StrandStart) (prodBitEncoding macroStateBits cERLB)
      (listBitEncoding sSB) :=
  let I := prodBitEncoding macroStateBits cERLB
  let p : Program _ MacroState I macroStateBits := projectFirst _ _
  let ts : Program _ TableState I TSB := (projectFirst _ _).comp (sCtxProgram.comp p)
  let ns : Program _ (List StrandStart) I (listBitEncoding sSB) := nodeStartedProgram P freshAtP inAtP B
  let J := prodBitEncoding sSB I
  let s : Program (StrandStart × _) StrandStart J sSB := entProgram sSB
  let lt : Program (StrandStart × _) (Option (Letter × (ℕ × ℕ))) J (optionBitEncoding LabB) :=
    decoLetterAtProgram.comp (((projectFirst _ _).comp (inProgram ts)).fanout ((tableAddrProgram.comp
      (((projectFirst NB NB).comp s).fanout ((projectSecond _ _).comp (inProgram ts)))).fanout ((projectSecond NB NB).comp
          s)))
  let K := prodBitEncoding LabB J
  let lab : Program _ StrandStart K sSB := (projectSecond PB sSB).comp (projectFirst LabB J)
  let nsK : Program _ (List StrandStart) K (listBitEncoding sSB) := (inProgram ns).comp (projectSecond LabB J)
  let test : Program (StrandStart × _) Bool J BB := optCase lt ((0, false), (0, 0))
    (notP (ltP ((firstIndexFramedList sSB).comp (lab.fanout nsK)) ((lengthFramedList sSB).comp nsK)))
    (constant J BB true)
  filterWithProgram (labelStartsProgram.comp p) test

/-- **The program of the reset starts computes them.** -/
theorem resetStartsProgram_run (P : NodeTablePrograms NT b) (hb : 1 ≤ b)
    (freshAtP inAtP : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB)
    (hfr : ∀ l m m' j, freshAtP.run (l, ((m, m'), j)) = (NT.freshFlags l m m').getD j false)
    (hin : ∀ l m m' j, inAtP.run (l, ((m, m'), j)) = (NT.inFlags l m m').getD j false) {B : ℕ} {p : MacroState}
    (hB : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ∀ q ∈ v.2, portLen p q ≤ B) (legsR : List (CEnd × StartRep)) :
    (resetStartsProgram P freshAtP inAtP B).run (p, legsR) = resetStartsOf (nodeStartedLabels NT p legsR) p := by
  unfold resetStartsOf
  simp only [resetStartsProgram, filterWithProgram_run, Program.comp_run, projectFirst_run, labelStartsProgram_run]
  refine List.filter_congr fun s _ => ?_
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run,
    sCtxProgram_run, decoLetterAtProgram_run, tableAddrProgram_run]
  rw [positionLabel_table]
  have ht : tableAddr (labelTable p).2 s.1 = tableAddr' (labelTable p).2 s.1 := rfl
  simp only [sCtxOf, ht]
  cases ((labelTable p).1.word (tableAddr' (labelTable p).2 s.1))[s.2]? <;>
    simp [notP_run, ltP_run, firstIndexFramedList_run, lengthFramedList_run, List.idxOf_lt_length_iff, constant_run,
      nodeStartedProgram_run P hb freshAtP inAtP hfr hin hB, DecoLetter.erase]

end Programs

end SymPlGH.Record.Direct.CutGraph
