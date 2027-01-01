module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryDetKeys
public import SymPlGH.Paper.Section14PlusWrapKeysCrossing
public import SymPlGH.Paper.Section14PlusWrapSplitTables
public import SymPlGH.Paper.Section14PlusWrapGaps
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLocal
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-!
# The keys of the disc of a detached tree, as a program (Lemma 14.36)

One step on the stack of subtrees (`Record.dStep`) is a program (`dStepP`): the subtree on top is read from its tokens
(`eqFirstP`, `eqRestP`, `crossChildP`), the lengths of the strings of the nodes from the table of the cuts
(`cutDBP`), the keys at a crossing from the blocks of its string (`crossWrapsKeysP`), the counters and the leaves of
the maps of the subtrees from programs `cntP`, `lcP`. The keys of the disc of a detached tree are the capped fold of
the step over `(|ws| + 3) |code|` copies of the context (`detKeysP`, `detKeysP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run natProgram natProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram
  lengthProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run subP subP_run isNatProgram
  isNatProgram_run singleProgram singleProgram_run notP notP_run boundedFold boundedFold_run)

/-! ## Encodings -/

/-- The data of a subtree. -/
abbrev dattrB : BitEncoding DAttr := prodBitEncoding stepsBits (prodBitEncoding NB (prodBitEncoding LNB NB))

/-- A subtree with its data. -/
abbrev ditemB : BitEncoding DItem := prodBitEncoding rtreeBits dattrB

/-- The states: the stack and the keys written. -/
abbrev dstB : BitEncoding (List DItem × KeyList) := prodBitEncoding (listBitEncoding ditemB) geomKeysBits

theorem geomGetD_zero (l : List ℕ) (d : ℕ) : l.getD 0 d = l.headD d := by cases l <;> rfl

/-- The default subtree. -/
def dItem₀ : DItem := (.corner 0, ([], 0, [], 0))

variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs)
  {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits) (lens : Program Y (List ℕ) eY LNB)
  (cntP lcP : Program (Y × (RTree × ℕ)) ℕ (prodBitEncoding eY (prodBitEncoding rtreeBits NB)) NB)

/-! ## The readout after one absorbed crossing -/

/-- The listed readout with one absorbed crossing fewer, on the node `z`. -/
def readNext (t : RTree) (z : ℕ) : RTree := .readout (t.code.getD 1 0) (t.code.getD 2 0) z (t.code.getD 4 0 - 1)

section Step

/-- The step input. -/
abbrev DJ (Y : Type) : Type := (List DItem × KeyList) × Y

/-- The stack. -/
abbrev dStkP : Program (DJ Y) (List DItem) (prodBitEncoding dstB eY) (listBitEncoding ditemB) :=
  (projectFirst _ _).comp (projectFirst dstB eY)

/-- The keys written. -/
abbrev dOutP : Program (DJ Y) KeyList (prodBitEncoding dstB eY) geomKeysBits :=
  (projectSecond _ _).comp (projectFirst dstB eY)

/-- The context. -/
abbrev dCtxP : Program (DJ Y) Y (prodBitEncoding dstB eY) eY := projectSecond dstB eY

/-- The subtree on top. -/
abbrev dTopP : Program (DJ Y) DItem (prodBitEncoding dstB eY) ditemB := getDP (natProgram 0) dStkP dItem₀

abbrev dStkTreeP : Program (DJ Y) RTree (prodBitEncoding dstB eY) rtreeBits := (projectFirst _ _).comp dTopP
abbrev dAttrP : Program (DJ Y) DAttr (prodBitEncoding dstB eY) dattrB := (projectSecond _ _).comp dTopP
abbrev dPreP : Program (DJ Y) (List Step) (prodBitEncoding dstB eY) stepsBits := (projectFirst _ _).comp dAttrP
abbrev dOP : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp dAttrP)
abbrev dGP : Program (DJ Y) (List ℕ) (prodBitEncoding dstB eY) LNB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp dAttrP))
abbrev dJP : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp dAttrP))

/-- A token of the code of the subtree on top. -/
abbrev dStkTokP (k d : ℕ) : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB := getDP (natProgram k) (rtreeCodeP dStkTreeP) d

/-- A subtree with its data, from programs. -/
abbrev mkItemP (t : Program (DJ Y) RTree (prodBitEncoding dstB eY) rtreeBits)
    (pre : Program (DJ Y) (List Step) (prodBitEncoding dstB eY) stepsBits) (o : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB)
    (G : Program (DJ Y) (List ℕ) (prodBitEncoding dstB eY) LNB) (j : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB) :
    Program (DJ Y) DItem (prodBitEncoding dstB eY) ditemB :=
  t.fanout (pre.fanout (o.fanout (G.fanout j)))

/-- The context programs on the step input. -/
abbrev wsJ : Program (DJ Y) WordProgram (prodBitEncoding dstB eY) programBits := ws.comp dCtxP
abbrev lensJ : Program (DJ Y) (List ℕ) (prodBitEncoding dstB eY) LNB := lens.comp dCtxP

/-- The length of the string of a node of the program, from the table of the cuts. -/
def dFlatLenP (q : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB) : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB :=
  getDP q ((projectSecond LNB LNB).comp ((projectSecond _ _).comp
    ((cutDBP Cat CP).comp ((wsJ ws).fanout (lensJ lens))))) 0

/-- The length of the string of the dual items of a subtree. -/
abbrev dDilP (t : Program (DJ Y) RTree (prodBitEncoding dstB eY) rtreeBits) :
    Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB :=
  treeDilP t Cat CP (wsJ ws) (lensJ lens)

/-- The counter the map of a subtree leaves, on the step input. -/
abbrev dCntJ (t : Program (DJ Y) RTree (prodBitEncoding dstB eY) rtreeBits) (c : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB) :
    Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB :=
  cntP.comp (dCtxP.fanout (t.fanout c))

abbrev dLcJ (t : Program (DJ Y) RTree (prodBitEncoding dstB eY) rtreeBits) (c : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB) :
    Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB :=
  lcP.comp (dCtxP.fanout (t.fanout c))

/-- The output of one subtree at an equality tensor. -/
def dEqOutP : Program (DJ Y) (KeyList × List DItem) (prodBitEncoding dstB eY)
    (prodBitEncoding geomKeysBits (listBitEncoding ditemB)) :=
  let F := eqFirstP dStkTreeP
  let R := eqRestP dStkTreeP
  let c := dCntJ cntP F (addP dJP (natProgram 1))
  let two := (singleProgram (mkItemP R (appP dPreP (constant _ stepsBits [Step.compR, Step.tens_l])) (addP dOP (natProgram 6)) dGP c)).fanout
    (singleProgram (mkItemP F (appP dPreP (constant _ stepsBits [Step.compR, Step.tens_r, Step.tens_l]))
      (addP (addP dOP (natProgram 6)) (dLcJ lcP R c)) (innerGapsP (dDilP Cat CP ws lens R) dGP)
      (addP dJP (natProgram 1))))
  (constant _ geomKeysBits []).fanout
    (ifProgram (isNatProgram (dStkTokP 1 0) 0) (constant _ (listBitEncoding ditemB) [])
      (ifProgram (isNatProgram (dStkTokP 1 0) 1) (singleProgram (mkItemP F dPreP dOP dGP dJP))
        (appP ((projectFirst _ _).comp two) ((projectSecond _ _).comp two))))

/-- The output of one subtree at a crossing. -/
def dCrossOutP : Program (DJ Y) (KeyList × List DItem) (prodBitEncoding dstB eY)
    (prodBitEncoding geomKeysBits (listBitEncoding ditemB)) :=
  let p := dStkTokP 2 0
  let b := notP (isNatProgram (dStkTokP 3 0) 1)
  let ch := crossChildP dStkTreeP
  let m := dFlatLenP Cat CP ws lens p
  let cuts := wrapCutsP m (dDilP Cat CP ws lens ch) dGP
  (prefKeysP dPreP (crossWrapsKeysP CP (wsJ ws) (lensJ lens) (addP dOP (natProgram 1)) p b cuts)).fanout
    (singleProgram (mkItemP ch (appP dPreP (p36WrapStepsP (refsCutP CP (wsJ ws) (lensJ lens) p b cuts)))
      (addP dOP (natProgram 16)) (innerGapsP m dGP) dJP))

/-- The split of the node of a listed readout. -/
abbrev dSplitP : Program (DJ Y) (Option (ℕ × ℕ)) (prodBitEncoding dstB eY) (optionBitEncoding (prodBitEncoding NB NB)) :=
  splitRP (wsJ ws) (dStkTokP 3 0)

/-- The code of the readout after one absorbed crossing. -/
def readNextCodeP : Program (DJ Y) (List ℕ) (prodBitEncoding dstB eY) LNB :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP (natProgram 2)
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (dStkTokP 1 0)
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (dStkTokP 2 0)
        (SymPlGH.Evaluation.Odd.Record.EvenProg.consP
          ((projectSecond NB NB).comp ((optionGetD _ (0, 0)).comp (dSplitP ws)))
          (singleProgram (subP (dStkTokP 4 0) (natProgram 1))))))

theorem readNextCodeP_run (x : DJ Y) : (readNextCodeP ws).run x =
    (readNext (x.1.1.getD 0 dItem₀).1 (((readoutSplit (ws.run x.2) ((x.1.1.getD 0 dItem₀).1.code.getD 3 0)).getD (0, 0)).2)).code := by
  simp only [readNextCodeP, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, natProgram_run, getDP_run,
    rtreeCodeP_run, Program.comp_run, projectSecond_run, optionGetD_run, singleProgram_run, subP_run, dSplitP,
    splitRP_run, wsJ, readNext, RTree.code, dCtxP, dStkTreeP, dTopP, dStkP, projectFirst_run]

/-- The readout after one absorbed crossing, as a program. -/
def readNextP : Program (DJ Y) RTree (prodBitEncoding dstB eY) rtreeBits :=
  rtreeP (readNextCodeP ws)
    (fun x => readNext (x.1.1.getD 0 dItem₀).1 (((readoutSplit (ws.run x.2) ((x.1.1.getD 0 dItem₀).1.code.getD 3 0)).getD (0, 0)).2))
    (readNextCodeP_run ws)

/-- The output of one subtree at a listed readout. -/
def dReadOutP : Program (DJ Y) (KeyList × List DItem) (prodBitEncoding dstB eY)
    (prodBitEncoding geomKeysBits (listBitEncoding ditemB)) :=
  let xz := (optionGetD _ (0, 0)).comp (dSplitP ws)
  let x1 := (projectFirst NB NB).comp xz
  let x2 := (projectSecond NB NB).comp xz
  let m := dFlatLenP Cat CP ws lens x1
  let cuts := wrapCutsP m (dFlatLenP Cat CP ws lens x2) dGP
  let tt := constant _ BB true
  let out := (prefKeysP dPreP (crossWrapsKeysP CP (wsJ ws) (lensJ lens) (addP dOP (natProgram 1)) x1 tt cuts)).fanout
    (singleProgram (mkItemP (readNextP ws) (appP dPreP (p36WrapStepsP (refsCutP CP (wsJ ws) (lensJ lens) x1 tt cuts)))
      (addP dOP (natProgram 16)) (innerGapsP m dGP) dJP))
  ifProgram (isNatProgram (dStkTokP 4 0) 0) (constant _ _ ([], []))
    (ifProgram ((optionIsSome _).comp (dSplitP ws)) out (constant _ _ ([], [])))

/-- **The output of the subtree on top**: the keys at its root and its subtrees. -/
def dItemOutP : Program (DJ Y) (KeyList × List DItem) (prodBitEncoding dstB eY)
    (prodBitEncoding geomKeysBits (listBitEncoding ditemB)) :=
  ifProgram (isNatProgram (dStkTokP 0 4) 0) (dEqOutP Cat CP ws lens cntP lcP)
    (ifProgram (isNatProgram (dStkTokP 0 4) 1) (dCrossOutP Cat CP ws lens)
      (ifProgram (isNatProgram (dStkTokP 0 4) 2) (dReadOutP Cat CP ws lens) (constant _ _ ([], []))))

/-- **One step on the stack**, as a program. -/
def dStepP : Program (DJ Y) (List DItem × KeyList) (prodBitEncoding dstB eY) dstB :=
  let o := dItemOutP Cat CP ws lens cntP lcP
  ifProgram (isNatProgram (lengthProgram dStkP) 0) (projectFirst dstB eY)
    ((appP ((projectSecond _ _).comp o) (dropP (natProgram 1) dStkP)).fanout (appP dOutP ((projectFirst _ _).comp o)))

end Step

/-! ## The step is right -/

variable (K : RecordKit) (r : Record) (i : ℕ) (s : Bool) (y : Y)
  (hw : ws.run y = r.program) (hl : lens.run y = wordLens (Cat.plusProgram r.program))
  (hcnt : ∀ t c, cntP.run (y, (t, c)) = Record.dCnt Cat K r i s t c)
  (hlc : ∀ t c, lcP.run (y, (t, c)) = Record.dLc Cat K r i s t c)

include hw hl in
theorem dFlatLenP_run (q : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB) (st : List DItem × KeyList) (b : Bool) :
    (dFlatLenP Cat CP ws lens q).run (st, y) = (oflat Cat r.program (q.run (st, y)) b).length := by
  simp only [dFlatLenP, getDP_run, Program.comp_run, Program.fanout_run, projectSecond_run, wsJ, lensJ, hw, hl]
  rw [cutDBP_run, cutDB_width]

section Branches

variable (t : RTree) (a : DAttr) (stk : List DItem) (out : KeyList)

theorem dTop_run : (dTopP (Y := Y) (eY := eY)).run ((((t, a) :: stk), out), y) = (t, a) := by
  simp [dTopP, dStkP, getDP_run, natProgram_run]

theorem dStkAcc_run :
    (dStkTreeP (Y := Y) (eY := eY)).run ((((t, a) :: stk), out), y) = t ∧
    (dPreP (Y := Y) (eY := eY)).run ((((t, a) :: stk), out), y) = a.1 ∧
    (dOP (Y := Y) (eY := eY)).run ((((t, a) :: stk), out), y) = a.2.1 ∧
    (dGP (Y := Y) (eY := eY)).run ((((t, a) :: stk), out), y) = a.2.2.1 ∧
    (dJP (Y := Y) (eY := eY)).run ((((t, a) :: stk), out), y) = a.2.2.2 ∧
    (dCtxP (Y := Y) (eY := eY)).run ((((t, a) :: stk), out), y) = y := by
  simp [dStkTreeP, dTopP, dStkP, dPreP, dAttrP, dOP, dGP, dJP, dCtxP, getDP_run, natProgram_run]

theorem dTok_run (k d : ℕ) :
    (dStkTokP (Y := Y) (eY := eY) k d).run ((((t, a) :: stk), out), y) = t.code.getD k d := by
  simp [dStkTokP, getDP_run, natProgram_run, (dStkAcc_run y t a stk out).1]

include hw hl in
theorem dStkLens_run :
    (lensJ lens).run ((((t, a) :: stk), out), y) = wordLens (Cat.plusProgram ((wsJ ws).run ((((t, a) :: stk), out), y))) ∧
    (wsJ ws).run ((((t, a) :: stk), out), y) = r.program := by
  simp [wsJ, lensJ, (dStkAcc_run y t a stk out).2.2.2.2.2, hw, hl]

include hw hl hcnt hlc in
theorem dEqOutP_run :
    (dEqOutP Cat CP ws lens cntP lcP).run ((((t, a) :: stk), out), y) =
      if t.code.getD 1 0 = 0 then ([], [])
      else if t.code.getD 1 0 = 1 then ([], [(eqFirst t, a)])
      else
        ([], [(eqRest t, (a.1 ++ [Step.compR, Step.tens_l], a.2.1 + 6, a.2.2.1,
            Record.dCnt Cat K r i s (eqFirst t) (a.2.2.2 + 1))),
          (eqFirst t, (a.1 ++ [Step.compR, Step.tens_r, Step.tens_l],
            a.2.1 + 6 + Record.dLc Cat K r i s (eqRest t) (Record.dCnt Cat K r i s (eqFirst t) (a.2.2.2 + 1)),
            innerGaps (dualItemsLen Cat r.program (eqRest t).items) a.2.2.1, a.2.2.2 + 1))]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dStkAcc_run (eY := eY) y t a stk out
  obtain ⟨hL, hW⟩ := dStkLens_run Cat ws lens r y hw hl t a stk out
  have hD := treeDilP_run (eqRestP dStkTreeP) Cat CP (wsJ ws) (lensJ lens) ((((t, a) :: stk), out), y) hL
  simp only [dEqOutP, Program.fanout_run, constant_run, ifProgram_run, isNatProgram_run, dTok_run, beq_iff_eq,
    singleProgram_run, appP_run, Program.comp_run, projectFirst_run, projectSecond_run, eqFirstP_run, eqRestP_run,
    addP_run, natProgram_run, h1, h2, h3, h4, h5, h6, hcnt, hlc, innerGapsP_run, hD, hW, dCntJ, dLcJ, dDilP, mkItemP,
    dStkTreeP, dPreP, dOP, dGP, dJP, dAttrP, dTop_run, dCtxP]
  split_ifs <;> simp_all

include hw hl in
theorem dCrossOutP_run :
    (dCrossOutP Cat CP ws lens).run ((((t, a) :: stk), out), y) =
      (let p := t.code.getD 2 0
       let b := !decide (t.code.getD 3 0 = 1)
       let cuts := wrapCuts (oflat Cat r.program p b).length (dualItemsLen Cat r.program (crossChild t).items) a.2.2.1
       (prefK a.1 (geomKeys (crossWrapsE Cat r (a.2.1 + 1) p b cuts)),
        [(crossChild t, (a.1 ++ p36WrapSteps (refsCut Cat r.program (p + 1) p b cuts).length, a.2.1 + 16,
          innerGaps (oflat Cat r.program p b).length a.2.2.1, a.2.2.2))])) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dStkAcc_run (eY := eY) y t a stk out
  obtain ⟨hL, hW⟩ := dStkLens_run Cat ws lens r y hw hl t a stk out
  have hD := treeDilP_run (crossChildP dStkTreeP) Cat CP (wsJ ws) (lensJ lens) ((((t, a) :: stk), out), y) hL
  have hF := fun (q : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB) =>
    dFlatLenP_run Cat CP ws lens r y hw hl q ((t, a) :: stk, out) (!decide (t.code.getD 3 0 = 1))
  simp only [dCrossOutP, Program.fanout_run, singleProgram_run, appP_run, Program.comp_run, addP_run,
    natProgram_run, h1, h2, h3, h4, h5, h6, innerGapsP_run, wrapCutsP_run, hD, hW, hF, dDilP, mkItemP,
    crossChildP_run, notP_run, isNatProgram_run, dTok_run, beq_iff_eq]
  rw [prefKeysP_run_geom _ _ _ _ (crossWrapsKeysP_run CP (wsJ ws) (lensJ lens) _ _ _ _ _ r hW (by rw [hL, hW])),
    p36WrapStepsP_run, refsCutP_run CP (wsJ ws) (lensJ lens) _ _ _ _ hL]
  simp only [Program.fanout_run, singleProgram_run, appP_run, addP_run, natProgram_run, h1, h2, h3, h4, h5, h6,
    innerGapsP_run, wrapCutsP_run, hD, hW, hF, crossChildP_run, notP_run, isNatProgram_run, dTok_run, beq_iff_eq,
    prefK, geomKeys]
  simp only [dStkTreeP, dPreP, dOP, dGP, dJP, dAttrP, dTop_run, dCtxP, Program.comp_run, projectFirst_run, projectSecond_run]
  simp [prefK, geomKeys, prefE]

include hw hl in
theorem dReadOutP_run :
    (dReadOutP Cat CP ws lens).run ((((t, a) :: stk), out), y) =
      if t.code.getD 4 0 = 0 then ([], [])
      else
        match readoutSplit r.program (t.code.getD 3 0) with
        | some xz =>
            let cuts := wrapCuts (oflat Cat r.program xz.1 true).length (oflat Cat r.program xz.2 true).length a.2.2.1
            (prefK a.1 (geomKeys (crossWrapsE Cat r (a.2.1 + 1) xz.1 true cuts)),
              [(.readout (t.code.getD 1 0) (t.code.getD 2 0) xz.2 (t.code.getD 4 0 - 1),
                (a.1 ++ p36WrapSteps (refsCut Cat r.program (xz.1 + 1) xz.1 true cuts).length, a.2.1 + 16,
                  innerGaps (oflat Cat r.program xz.1 true).length a.2.2.1, a.2.2.2))])
        | none => ([], []) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dStkAcc_run (eY := eY) y t a stk out
  obtain ⟨hL, hW⟩ := dStkLens_run Cat ws lens r y hw hl t a stk out
  have hF := fun (q : Program (DJ Y) ℕ (prodBitEncoding dstB eY) NB) =>
    dFlatLenP_run Cat CP ws lens r y hw hl q ((t, a) :: stk, out) true
  have hS : (dSplitP ws).run ((((t, a) :: stk), out), y) = readoutSplit r.program (t.code.getD 3 0) := by
    simp only [dSplitP, splitRP_run, hW, dTok_run]
  simp only [dReadOutP, ifProgram_run, isNatProgram_run, dTok_run, beq_iff_eq, Program.comp_run, optionIsSome_run,
    hS, constant_run, decide_eq_true_eq]
  by_cases hd : t.code.getD 4 0 = 0
  · simp only [hd, ite_true]
  · simp only [hd, ite_false]
    cases hsp : readoutSplit r.program (t.code.getD 3 0) with
    | none => simp
    | some xz =>
        have hsp' : readoutSplit (ws.run y) (t.code[3]?.getD 0) = some xz := by
          rw [hw, ← List.getD_eq_getElem?_getD]; exact hsp
        simp only [Option.isSome_some, ite_true]
        rw [Program.fanout_run, prefKeysP_run_geom _ _ _ _ (crossWrapsKeysP_run CP (wsJ ws) (lensJ lens) _ _ _ _ _ r
          hW (by rw [hL, hW]))]
        simp only [singleProgram_run, Program.fanout_run, appP_run, p36WrapStepsP_run,
          refsCutP_run CP (wsJ ws) (lensJ lens) _ _ _ _ hL, addP_run, natProgram_run, h1, h2, h3, h4, h5, h6,
          innerGapsP_run, wrapCutsP_run, hW, hF, Program.comp_run, projectFirst_run, projectSecond_run,
          optionGetD_run, hS, hsp, Option.getD_some, constant_run, mkItemP]
        simp only [readNextP, rtreeP_run, readNext, hW, dStkTreeP, dPreP, dOP, dGP, dJP, dAttrP, dTop_run, dCtxP, Program.comp_run, projectFirst_run, projectSecond_run] at *
        simp [hsp, hsp', prefK, geomKeys, prefE, hW, dTop_run]

end Branches

include hw hl hcnt hlc in
/-- **The program of one step is the step.** -/
theorem dStepP_run (st : List DItem × KeyList) :
    (dStepP Cat CP ws lens cntP lcP).run (st, y) = Record.dStep Cat K r i s st := by
  obtain ⟨stk, out⟩ := st
  rcases stk with _ | ⟨⟨t, a⟩, stk⟩
  · simp [dStepP, Record.dStep, ifProgram_run]
  have hout : (dItemOutP Cat CP ws lens cntP lcP).run ((((t, a) :: stk), out), y) =
      Record.dStepItem Cat K r i s t a := by
    unfold dItemOutP Record.dStepItem
    simp only [ifProgram_run, isNatProgram_run, beq_iff_eq, dTok_run, decide_eq_true_eq,
      geomGetD_zero]
    rw [dEqOutP_run Cat CP ws lens cntP lcP K r i s y hw hl hcnt hlc, dCrossOutP_run Cat CP ws lens r y hw hl,
      dReadOutP_run Cat CP ws lens r y hw hl]
    split_ifs <;> rfl
  simp only [dStepP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, Program.fanout_run, appP_run, dropP_run, natProgram_run, hout, Record.dStep, dStkP, dOutP]
  simp

/-! ## The capped fold -/

include hw hl hcnt hlc in
theorem foldl_dStepP (st : List DItem × KeyList) : ∀ k : ℕ,
    (List.replicate k y).foldl (fun s x => (dStepP Cat CP ws lens cntP lcP).run (s, x)) st =
      (Record.dStep Cat K r i s)^[k] st
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ', List.foldl_append, foldl_dStepP st k, List.foldl_cons, List.foldl_nil,
        dStepP_run Cat CP ws lens cntP lcP K r i s y hw hl hcnt hlc, Function.iterate_succ_apply']

variable {Z : Type} {eZ : BitEncoding Z} (yZ : Program Z Y eZ eY) (tZ : Program Z RTree eZ rtreeBits)
  (aZ : Program Z DAttr eZ dattrB)

/-- The steps: `|ws| + 3` for every token of the tree. -/
def detTicksP : Program Z (List (WordNode ℕ ℕ)) eZ programBits :=
  flatMapWithProgram (rtreeCodeP tZ) (appP (inProgram (ws.comp yZ)) (constant _ programBits [.empty, .empty, .empty]))

theorem detTicksP_length (z : Z) :
    ((detTicksP ws yZ tZ).run z).length = (tZ.run z).code.length * ((ws.run (yZ.run z)).length + 3) := by
  simp only [detTicksP, flatMapWithProgram_run, appP_run, inProgram_run, Program.comp_run, constant_run,
    List.length_flatMap, List.length_append, List.length_cons, List.length_nil]
  simp [List.sum_replicate, List.map_const']

/-- The entries of the fold: the context, once for every step. -/
def detEntriesP : Program Z (List Y) eZ (listBitEncoding eY) :=
  mapWithProgram (detTicksP ws yZ tZ) (inProgram yZ)

/-- The first state: the tree on the stack, no keys. -/
def detInitP : Program Z (List DItem × KeyList) eZ dstB :=
  (singleProgram (tZ.fanout aZ)).fanout (constant _ geomKeysBits [])

/-- **The keys of the disc of a detached tree**, as a capped fold of the steps on the stack. -/
def detKeysP (C e : ℕ) : Program Z KeyList eZ geomKeysBits :=
  (projectSecond _ _).comp ((boundedFold dstB eY (dStepP Cat CP ws lens cntP lcP) ([], []) C e).comp
    ((detInitP tZ aZ).fanout (detEntriesP ws yZ tZ)))

include hw hl hcnt hlc in
/-- **Where every state fits the cap, the program gives the keys of the disc of a detached tree.** -/
theorem detKeysP_run (hb : Backward r.program) (C e : ℕ) (z : Z) (hy : yZ.run z = y)
    (hbound : ∀ k ≤ (tZ.run z).code.length * (r.program.length + 3),
      dstB.size ((Record.dStep Cat K r i s)^[k] ([(tZ.run z, aZ.run z)], [])) ≤
        C * ((prodBitEncoding dstB (listBitEncoding eY)).size
          ((detInitP tZ aZ).run z, (detEntriesP ws yZ tZ).run z) + 1) ^ e) :
    (detKeysP Cat CP ws lens cntP lcP yZ tZ aZ C e).run z = Record.dItemKeys Cat K r i s (tZ.run z, aZ.run z) := by
  have hent : (detEntriesP ws yZ tZ).run z = List.replicate ((tZ.run z).code.length * (r.program.length + 3)) y := by
    simp only [detEntriesP, mapWithProgram_run, inProgram_run, hy]
    rw [List.map_const', detTicksP_length, hy, hw]
  have hinit : (detInitP tZ aZ).run z = ([(tZ.run z, aZ.run z)], []) := by
    simp [detInitP, constant_run]
  simp only [detKeysP, Program.comp_run, Program.fanout_run, projectSecond_run]
  rw [boundedFold_run]
  · rw [hent, hinit, foldl_dStepP Cat CP ws lens cntP lcP K r i s y hw hl hcnt hlc _]
    exact Record.detKeys_iterate Cat K r i s hb _ _ _ (by rw [Nat.mul_comm])
  · intro consumed remaining hsplit
    rw [hent] at hsplit
    have hk : consumed = List.replicate consumed.length y := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun b hb' => ?_⟩
      have : b ∈ List.replicate ((tZ.run z).code.length * (r.program.length + 3)) y := by
        rw [hsplit]; exact List.mem_append_left _ hb'
      exact (List.mem_replicate.mp this).2
    have hle : consumed.length ≤ (tZ.run z).code.length * (r.program.length + 3) := by
      have := congrArg List.length hsplit
      simp only [List.length_replicate, List.length_append] at this
      omega
    rw [SymPlGH.Complexity.TM2ThreadedListFold.stateAfter, hk, hinit,
      foldl_dStepP Cat CP ws lens cntP lcP K r i s y hw hl hcnt hlc _]
    have := hbound _ hle
    rw [hinit] at this
    exact this

end SymPlGH.Paper.Section14Composite
