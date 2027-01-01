module

public import SymPlGH.Even.Direct.StrandDirProgram

/-!
# The direction of a letter of an owner recipe by a program

See Lemma 14.34. The direction of a letter of an owner recipe under the labelling of the owner is
computed by one program
(`ownerDirProgram`): the first marked end of the target on the strand of the letter gives the place of the target
on it and its end, the first and the last marked ends without a partner the other end of the strand; on a strand
meeting the target the direction is read with these two ends crossed, against the direction of the place of the target;
on a strand meeting no place of the target with the preferred one of its two ends crossed with the other, or on a
circle from its first letter (`ownerDirProgram_run_search`, `ownerDirProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB WPB sysB SlB vertB tableB RB ifProgram ifProgram_run eqP ltP leP andP optCase
  optCase_run markOneProgram markOneProgram_run crossTwoProgram crossTwoProgram_run firstMarkedProgram
  firstMarkedProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natMulProgram
  natMulProgram_run filterWithProgram filterWithProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Record.Direct.JoinProg (jCtxB cNret cNret_run cRbProgram cRbProgram_run cLenProgram cLenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run singleProgram singleProgram_run)

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
  (listBitEncoding JoinProg.PieceB)) (listOneP : Program ℕ Bool NB BB) (argP : Program ℕ Bool NB BB)

/-- The words of the target of the recipe with their lengths. -/
def tgtWordsProgram : Program KIn (List ((ℕ × Bool) × ℕ)) KInB (listBitEncoding CutGraph.wordLenB) :=
  mapWithProgram (CutGraph.tgtBlocksProgram.comp recipeProgram)
    ((entProgram PB).fanout (cLenProgram (inProgram ctxP) ((projectFirst NB BB).comp (entProgram PB))))

/-- The first marked end of the target on the strand of the letter. -/
def hitProgram : Program KIn (Option ℕ) KInB (optionBitEncoding NB) :=
  firstMarkedProgram.comp ((marksProgram piecesP listOneP).fanout tcbProgram)

/-- The first marked end without a partner on the strand of the letter. -/
def h1P : Program KIn (Option ℕ) KInB (optionBitEncoding NB) :=
  firstMarkedProgram.comp ((marksProgram piecesP listOneP).fanout (markedBlocksProgram.comp (bandsP piecesP listOneP)))

/-- The last marked end without a partner on the strand of the letter. -/
def h2Program : Program KIn (Option ℕ) KInB (optionBitEncoding NB) :=
  firstMarkedProgram.comp ((marksProgram piecesP listOneP).fanout (revBlocksProgram (markedBlocksProgram.comp (bandsP piecesP listOneP))))

/-- The bit encoding of a key input with a number. -/
abbrev JB : BitEncoding (ℕ × KIn) := prodBitEncoding NB KInB

/-- The place of the target at the number of its end, input `(c, (p, x))`. -/
def kP : Program (ℕ × KIn) ℕ JB NB := blockIdxProgram.comp ((entProgram NB).fanout (inProgram tcbProgram))

/-- The end of the target at the place, input `(c, (p, x))`. -/
def tgtEndProgram : Program (ℕ × KIn) ((ℕ × ℕ) × Bool) JB CutGraph.EndB :=
  (optionGetD CutGraph.EndB ((0, 0), false)).comp (CutGraph.tgtEndWalkProgram.comp (kP.fanout (inProgram tgtWordsProgram)))

/-- The other end without a partner of the strand, input `(c, (p, x))`. -/
def otherEndProgram : Program (ℕ × KIn) ((ℕ × ℕ) × Bool) JB CutGraph.EndB :=
  let h1d : Program (ℕ × KIn) ℕ JB NB := (optionGetD NB 0).comp (inProgram (h1P piecesP listOneP))
  let h2d : Program (ℕ × KIn) ℕ JB NB := (optionGetD NB 0).comp (inProgram (h2Program piecesP listOneP))
  endAtP (inProgram ctxP) (ifProgram (eqP h1d (endCoordProgram (inProgram ctxP) tgtEndProgram false)) h2d h1d)

/-- **The direction on a strand meeting the target**, input `(c, (p, x))`. -/
def portDirBr : Program (ℕ × KIn) Bool JB BB :=
  let d := crossDirProgram (inProgram (bandsP piecesP listOneP)) (inProgram ctxP) tgtEndProgram (otherEndProgram piecesP listOneP)
    (inProgram (projectSecond _ _))
  let pd := pdP (inProgram sctxProgram) (inProgram ((projectSecond _ RB).comp vertProgram)) kP
  ifProgram d (CompileProg.notP pd) pd

/-- The end at a number, input `(c, (p, x))`. -/
def endAtHereProgram : Program (ℕ × KIn) ((ℕ × ℕ) × Bool) JB CutGraph.EndB := endAtP (inProgram ctxP) (entProgram NB)

/-- The end at the last marked end without a partner, input `(c, (p, x))`. -/
def endAtLastProgram : Program (ℕ × KIn) ((ℕ × ℕ) × Bool) JB CutGraph.EndB :=
  endAtP (inProgram ctxP) ((optionGetD NB 0).comp (inProgram (h2Program piecesP listOneP)))

/-- **The direction test on a strand meeting no place of the target** at the letter `z`, input `(c, (p, x))` with `c`
the first marked end without a partner: the preferred one of the two ends crossed with the other. -/
def pathCrossBr (z : Program (ℕ × KIn) (ℕ × ℕ) JB (prodBitEncoding NB NB)) : Program (ℕ × KIn) Bool JB BB :=
  let pr := prefProgram argP (inProgram (triplesP recipeProgram)) (inProgram ctxP) endAtHereProgram (endAtLastProgram piecesP listOneP)
  crossDirProgram (inProgram (bandsP piecesP listOneP)) (inProgram ctxP) (ifProgram pr endAtHereProgram (endAtLastProgram piecesP listOneP))
    (ifProgram pr (endAtLastProgram piecesP listOneP) endAtHereProgram) z

/-- **The direction on a strand meeting no place of the target**, input `(c, (p, x))` with `c` the first marked end
without a partner. -/
def pathDirBr : Program (ℕ × KIn) Bool JB BB := pathCrossBr piecesP listOneP argP (inProgram (projectSecond _ _))

/-- **The direction on a circle.** -/
def circDirBr : Program KIn Bool KInB BB :=
  circDirProgram (bandsP piecesP listOneP) ctxP (strandRepProgram piecesP listOneP) (projectSecond _ _)

/-- **The direction of a letter of an owner recipe**, as a program. -/
def ownerDirProgram : Program KIn Bool KInB BB :=
  optCase (hitProgram piecesP listOneP) 0 (portDirBr piecesP listOneP)
    (optCase (h1P piecesP listOneP) 0 (pathDirBr piecesP listOneP argP) (circDirBr piecesP listOneP))

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)

/-- The free numbers lie below twice the number of letters. -/
theorem lt_of_mem_freeCoords {ws : WordProgram} {r : Expr} (hr : r.CircleTyped ws listOne tsrc) {c : ℕ}
    (hc : c ∈ Expr.freeCoords ws TP r) : c < 2 * (Expr.positions ws r).length := by
  obtain ⟨e, he, -, rfl⟩ := (Expr.mem_freeCoords TP hr).mp hc
  rw [Expr.stateCoord_false]
  have := Expr.endCoord_lt (ws := ws) (rail := fun _ => false) (r := r) (e := e)
    (by rw [Expr.retained_noRail]; exact he)
  rwa [Expr.retained_noRail] at this

section Runs

variable (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) (hL : ∀ l, listOneP.run l = listOne l)
  {p : MacroState} {x : ℕ × ℕ} (hr : (addrRecipe p x.1).CircleTyped p.1.1 listOne tsrc)
  (hx : x ∈ Expr.positions p.1.1 (addrRecipe p x.1))

include hP hL hr hx

/-- Running the hit program returns the first hit of the target blocks. -/
theorem hitProgram_run : (hitProgram piecesP listOneP).run (p, x) = (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
    (blockCoords (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1))) := by
  simp only [hitProgram, Program.comp_run, Program.fanout_run, tcbProgram_run]
  rw [marksProgram_run piecesP listOneP TP hP hL hx, firstMarkedProgram_run (strandMarks_wf TP hr hx)]
  rfl

/-- Running the first free program returns the first free hit. -/
theorem h1Program_run : (h1P piecesP listOneP).run (p, x) =
    (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)) := by
  simp only [h1P, Program.comp_run, Program.fanout_run, markedBlocksProgram_run]
  rw [marksProgram_run piecesP listOneP TP hP hL hx, bandsP_run piecesP listOneP TP hP hL,
    firstMarkedProgram_run (strandMarks_wf TP hr hx)]
  rfl

/-- Running the second free program returns the second free hit. -/
theorem h2Program_run : (h2Program piecesP listOneP).run (p, x) =
    (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
      (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse := by
  simp only [h2Program, Program.comp_run, Program.fanout_run, revBlocksProgram_run, markedBlocksProgram_run]
  rw [marksProgram_run piecesP listOneP TP hP hL hx, bandsP_run piecesP listOneP TP hP hL,
    firstMarkedProgram_run (strandMarks_wf TP hr hx), blockCoords_revBlocks]
  rfl

omit hP hL hr hx in
/-- Running the program `kP` on `(c, (p, x))` returns `blockIdx (Expr.tgtCoordBlocks p.1.1
(addrRecipe p x.1)) c`. -/
@[simp] theorem kP_run (c : ℕ) (p : MacroState) (x : ℕ × ℕ) :
    kP.run (c, (p, x)) = blockIdx (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1)) c := by
  simp [kP, blockIdxProgram_run]

omit hP hL hr hx in
/-- Running the target end program returns the target end at the block index. -/
theorem tgtEndProgram_run (c : ℕ) (p : MacroState) (x : ℕ × ℕ) :
    tgtEndProgram.run (c, (p, x)) = (Expr.tgtEnds p.1.1 (addrRecipe p x.1)).getD
      (blockIdx (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1)) c) ((0, 0), false) := by
  have hw : tgtWordsProgram.run (p, x) = (CutGraph.tgtBlocks (addrRecipe p x.1)).map
      fun wb => (wb, (fun w => (p.1.1.word w).length) wb.1) := by
    simp only [tgtWordsProgram, mapWithProgram_run, Program.comp_run, recipeProgram_run, CutGraph.tgtBlocksProgram_run,
      Program.fanout_run, entProgram_run, cLenProgram_run, inProgram_run, ctxP_run, projectFirst_run, ctx_len]
  simp only [tgtEndProgram, Program.comp_run, Program.fanout_run, kP_run, inProgram_run, optionGetD_run]
  rw [hw, CutGraph.tgtEndWalkProgram_run (fun w => (p.1.1.word w).length) (CutGraph.tgtBlocks (addrRecipe p x.1)),
    CutGraph.tgtEndWalk_eq, List.getD_eq_getElem?_getD]

/-- Running the program `endAtLastProgram piecesP listOneP` on `(c, (p, x))` returns the value of
`Expr.endAt` given in the statement. -/
theorem endAtLastProgram_run (c : ℕ) :
    (endAtLastProgram piecesP listOneP).run (c, (p, x)) = Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1)
      (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
        (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0) := by
  have hn : 0 < (Expr.positions p.1.1 (addrRecipe p x.1)).length := List.length_pos_of_mem hx
  have hlt : ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
      (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0 <
        2 * (Expr.positions p.1.1 (addrRecipe p x.1)).length := by
    cases h : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
        (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse
    · simp only [Option.getD_none]; omega
    · exact lt_of_mem_freeCoords TP hr (List.mem_reverse.mp (List.mem_of_find?_eq_some h))
  unfold endAtLastProgram
  rw [endAtP_run (inProgram ctxP) _ (c, (p, x)) (ws := p.1.1) (r := addrRecipe p x.1) (by simp) (by
    simp only [Program.comp_run, inProgram_run, optionGetD_run]
    rw [h2Program_run piecesP listOneP TP hP hL hr hx]
    exact hlt)]
  simp only [Program.comp_run, inProgram_run, optionGetD_run]
  rw [h2Program_run piecesP listOneP TP hP hL hr hx]

/-- Running the other end program returns the end at the other coordinate. -/
theorem otherEndProgram_run (c : ℕ)
    (hT : (tgtEndProgram.run (c, (p, x))).1 ∈ Expr.positions p.1.1 (addrRecipe p x.1)) :
    (otherEndProgram piecesP listOneP).run (c, (p, x)) = Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1)
      (if ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
            (Expr.freeCoords p.1.1 TP (addrRecipe p x.1))).getD 0 =
          Expr.stateCoord p.1.1 (fun _ => false) (addrRecipe p x.1) (tgtEndProgram.run (c, (p, x)), false)
        then ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0
        else ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (Expr.freeCoords p.1.1 TP (addrRecipe p x.1))).getD 0) := by
  have hn : 0 < (Expr.positions p.1.1 (addrRecipe p x.1)).length := List.length_pos_of_mem hx
  have hget1 : ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
      (Expr.freeCoords p.1.1 TP (addrRecipe p x.1))).getD 0 < 2 * (Expr.positions p.1.1 (addrRecipe p x.1)).length := by
    cases h : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1))
    · simp only [Option.getD_none]; omega
    · exact lt_of_mem_freeCoords TP hr (List.mem_of_find?_eq_some h)
  have hget2 : ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
      (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0 <
        2 * (Expr.positions p.1.1 (addrRecipe p x.1)).length := by
    cases h : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
        (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse
    · simp only [Option.getD_none]; omega
    · exact lt_of_mem_freeCoords TP hr (List.mem_reverse.mp (List.mem_of_find?_eq_some h))
  have hcoord := endCoordProgram_run (inProgram ctxP) tgtEndProgram false (c, (p, x)) (by simp) hT
  have hsel : (ifProgram (eqP ((optionGetD NB 0).comp (inProgram (h1P piecesP listOneP))) (endCoordProgram (inProgram ctxP) tgtEndProgram false))
      ((optionGetD NB 0).comp (inProgram (h2Program piecesP listOneP))) ((optionGetD NB 0).comp (inProgram (h1P piecesP listOneP)))).run
        (c, (p, x)) =
      if ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
            (Expr.freeCoords p.1.1 TP (addrRecipe p x.1))).getD 0 =
          Expr.stateCoord p.1.1 (fun _ => false) (addrRecipe p x.1) (tgtEndProgram.run (c, (p, x)), false)
        then ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0
        else ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (Expr.freeCoords p.1.1 TP (addrRecipe p x.1))).getD 0 := by
    simp only [ifProgram_run, eqP, Program.comp_run, Program.fanout_run, equal_run, inProgram_run, optionGetD_run, hcoord,
      decide_eq_true_eq]
    rw [h1Program_run piecesP listOneP TP hP hL hr hx, h2Program_run piecesP listOneP TP hP hL hr hx]
  unfold otherEndProgram
  simp only
  rw [endAtP_run (inProgram ctxP) _ (c, (p, x)) (ws := p.1.1) (r := addrRecipe p x.1) (by simp)
    (by rw [hsel]; split_ifs; exacts [hget2, hget1]), hsel]

omit hP hL in
/-- **The place of the target found by the search** is the first place of the target on the strand. -/
theorem hit_portIndex (c : ℕ) (hk : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
      (blockCoords (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1))) = some c) :
    portIndex listOne tsrc p.1.1 (addrRecipe p x.1) x =
      some (blockIdx (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1)) c) := by
  rw [← Expr.portIndex_eq_blocks TP hr hx, hk, Option.map_some]

omit hP hL in
/-- The place of the target found by the search is a place of the ports of the node. -/
theorem hit_lt (c : ℕ) (hsum : (Expr.tgtEnds p.1.1 (addrRecipe p x.1)).length =
      ((addrVertex p x.1).2.map (CutGraph.portLen p)).sum)
    (hk : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
      (blockCoords (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1))) = some c) :
    blockIdx (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1)) c <
      ((addrVertex p x.1).2.map (CutGraph.portLen p)).sum := by
  rw [← hsum]
  obtain ⟨y, b, hyb, -⟩ := portIndex_some (listOne := listOne) (tsrc := tsrc) (hit_portIndex TP hr hx c hk)
  have := (List.getElem?_eq_some_iff.mp hyb).1
  simpa [Expr.tgtEnds] using this

/-- Running the port direction branch returns the port direction. -/
theorem portDirBr_run (c : ℕ) (hsum : (Expr.tgtEnds p.1.1 (addrRecipe p x.1)).length =
      ((addrVertex p x.1).2.map (CutGraph.portLen p)).sum)
    (hk : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
      (blockCoords (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1))) = some c) :
    (portDirBr piecesP listOneP).run (c, (p, x)) =
      (Expr.crossDir TP p.1.1 (addrRecipe p x.1) (tgtEndProgram.run (c, (p, x)))
        (Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1)
          (if ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
                (Expr.freeCoords p.1.1 TP (addrRecipe p x.1))).getD 0 =
              Expr.stateCoord p.1.1 (fun _ => false) (addrRecipe p x.1) (tgtEndProgram.run (c, (p, x)), false)
            then ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
              (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0
            else ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
              (Expr.freeCoords p.1.1 TP (addrRecipe p x.1))).getD 0)) x !=
        pdOf p (addrVertex p x.1) (blockIdx (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1)) c)) := by
  have hpi := hit_portIndex TP hr hx c hk
  obtain ⟨hTpos, -, -, hfpos, -, hTf⟩ := Expr.port_ends TP hr hr.labels.choose_spec hx hpi
  have hT := tgtEndProgram_run c p x
  rw [← hT] at hTpos hfpos hTf
  have hf := otherEndProgram_run piecesP listOneP TP hP hL hr hx c hTpos
  have hklt := hit_lt TP hr hx c hsum hk
  unfold portDirBr
  simp only [ifProgram_run, CompileProg.notP_run]
  rw [crossDirProgram_run TP (inProgram (bandsP piecesP listOneP)) (inProgram ctxP) tgtEndProgram (otherEndProgram piecesP listOneP)
      (inProgram (projectSecond _ _)) (c, (p, x)) hr (by simp only [inProgram_run]; exact bandsP_run piecesP listOneP TP hP hL p x)
      (by simp) hTpos (by rw [hf]; exact hfpos) (by rw [hf]; exact hTf) (by simpa using hx),
    pdP_run (inProgram sctxProgram) (inProgram ((projectSecond _ RB).comp vertProgram)) kP (c, (p, x)) (p := p) (v := addrVertex p x.1)
      (by simp) (by simp) (by simpa using hklt)]
  rw [hf]
  simp only [inProgram_run, projectSecond_run, kP_run]
  cases Expr.crossDir TP p.1.1 (addrRecipe p x.1) _ _ x <;> simp

/-- Running the path crossing branch returns the path crossing direction. -/
theorem pathCrossBr_run (z : Program (ℕ × KIn) (ℕ × ℕ) JB (prodBitEncoding NB NB)) (h1 : ℕ)
    (hh : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)) =
      some h1) (hz : z.run (h1, (p, x)) ∈ Expr.positions p.1.1 (addrRecipe p x.1)) :
    (pathCrossBr piecesP listOneP argP z).run (h1, (p, x)) =
      Expr.crossDir TP p.1.1 (addrRecipe p x.1)
        (if Expr.prefB p.1.1 argP.run (addrRecipe p x.1) (Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) h1)
            (Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1)
              x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0))
          then Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) h1
          else Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1)
              x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0))
        (if Expr.prefB p.1.1 argP.run (addrRecipe p x.1) (Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) h1)
            (Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1)
              x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0))
          then Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1)
              x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0)
          else Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) h1) (z.run (h1, (p, x))) := by
  obtain ⟨a, b0, ha, hb0, hapos, hb0pos, -, -, -, -, hne⟩ := Expr.path_ends TP hr hr.labels.choose_spec hx hh
  have hh1 : h1 < 2 * (Expr.positions p.1.1 (addrRecipe p x.1)).length :=
    lt_of_mem_freeCoords TP hr (List.mem_of_find?_eq_some hh)
  have he1 : endAtHereProgram.run (h1, (p, x)) = a := by
    unfold endAtHereProgram
    rw [endAtP_run (inProgram ctxP) (entProgram NB) (h1, (p, x)) (ws := p.1.1) (r := addrRecipe p x.1) (by simp)
      (by simpa using hh1)]
    simpa using ha
  have he2 : (endAtLastProgram piecesP listOneP).run (h1, (p, x)) = b0 := by
    rw [endAtLastProgram_run piecesP listOneP TP hP hL hr hx]
    exact hb0
  rw [ha, hb0]
  unfold pathCrossBr
  simp only
  have hpr := prefProgram_run argP (inProgram (triplesP recipeProgram)) (inProgram ctxP) endAtHereProgram (endAtLastProgram piecesP listOneP) (h1, (p, x))
    (ws := p.1.1) (r := addrRecipe p x.1) (by simp) (by simp) (by rw [he1]; exact hapos) (by rw [he2]; exact hb0pos)
  rw [he1, he2] at hpr
  by_cases hp : Expr.prefB p.1.1 argP.run (addrRecipe p x.1) a b0 = true
  · have hT : (ifProgram (prefProgram argP (inProgram (triplesP recipeProgram)) (inProgram ctxP) endAtHereProgram (endAtLastProgram piecesP listOneP))
        endAtHereProgram (endAtLastProgram piecesP listOneP)).run (h1, (p, x)) = a := by
      rw [ifProgram_run, hpr, ite_eq_left hp, he1]
    have hf : (ifProgram (prefProgram argP (inProgram (triplesP recipeProgram)) (inProgram ctxP) endAtHereProgram (endAtLastProgram piecesP listOneP))
        (endAtLastProgram piecesP listOneP) endAtHereProgram).run (h1, (p, x)) = b0 := by
      rw [ifProgram_run, hpr, ite_eq_left hp, he2]
    rw [crossDirProgram_run TP _ (inProgram ctxP) _ _ z (h1, (p, x)) hr
      (by simp only [inProgram_run]; exact bandsP_run piecesP listOneP TP hP hL p x) (by simp)
      (by rw [hT]; exact hapos) (by rw [hf]; exact hb0pos) (by rw [hT, hf]; exact hne) hz, hT, hf,
      ite_eq_left hp, ite_eq_left hp]
  · have hT : (ifProgram (prefProgram argP (inProgram (triplesP recipeProgram)) (inProgram ctxP) endAtHereProgram (endAtLastProgram piecesP listOneP))
        endAtHereProgram (endAtLastProgram piecesP listOneP)).run (h1, (p, x)) = b0 := by
      rw [ifProgram_run, hpr, ite_eq_right hp, he2]
    have hf : (ifProgram (prefProgram argP (inProgram (triplesP recipeProgram)) (inProgram ctxP) endAtHereProgram (endAtLastProgram piecesP listOneP))
        (endAtLastProgram piecesP listOneP) endAtHereProgram).run (h1, (p, x)) = a := by
      rw [ifProgram_run, hpr, ite_eq_right hp, he1]
    rw [crossDirProgram_run TP _ (inProgram ctxP) _ _ z (h1, (p, x)) hr
      (by simp only [inProgram_run]; exact bandsP_run piecesP listOneP TP hP hL p x) (by simp)
      (by rw [hT]; exact hb0pos) (by rw [hf]; exact hapos) (by rw [hT, hf]; exact fun e => hne e.symm) hz,
      hT, hf, ite_eq_right hp, ite_eq_right hp]

/-- Running the path direction branch returns the path direction. -/
theorem pathDirBr_run (h1 : ℕ)
    (hh : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)) =
      some h1) :
    (pathDirBr piecesP listOneP argP).run (h1, (p, x)) =
      Expr.crossDir TP p.1.1 (addrRecipe p x.1)
        (if Expr.prefB p.1.1 argP.run (addrRecipe p x.1) (Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) h1)
            (Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1)
              x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0))
          then Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) h1
          else Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1)
              x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0))
        (if Expr.prefB p.1.1 argP.run (addrRecipe p x.1) (Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) h1)
            (Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1)
              x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0))
          then Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1)
              x).firstHit (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)).reverse).getD 0)
          else Expr.endAt p.1.1 (fun _ => false) (addrRecipe p x.1) h1) x := by
  have h := pathCrossBr_run piecesP listOneP argP TP hP hL hr hx (inProgram (projectSecond _ _)) h1 hh (by simpa using hx)
  rw [inProgram_run, projectSecond_run] at h
  exact h

omit hP hL in
/-- **The first letter of the strand found by the searches** is a letter of the recipe. -/
theorem rep_mem : ((optMin ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (List.range' 0 (Expr.positions p.1.1 (addrRecipe p x.1)).length))
        (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (List.range' (2 * (Expr.positions p.1.1 (addrRecipe p x.1)).length)
            (Expr.positions p.1.1 (addrRecipe p x.1)).length)).map
              (· - 2 * (Expr.positions p.1.1 (addrRecipe p x.1)).length))).map
        (Expr.retainedAt p.1.1 (fun _ => false) (addrRecipe p x.1))).getD x ∈
      Expr.positions p.1.1 (addrRecipe p x.1) := by
  rw [Expr.strandRep_eq_blocks TP hr hx]
  exact (strandRep_spec (listOne := listOne) (tsrc := tsrc) (ws := p.1.1) hx).1

/-- Running the program `circDirBr piecesP listOneP` on `(p, x)` returns the value of `Expr.circDir`
given in the statement. -/
theorem circDirBr_run :
    (circDirBr piecesP listOneP).run (p, x) = Expr.circDir TP p.1.1 (addrRecipe p x.1)
      (((optMin ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (List.range' 0 (Expr.positions p.1.1 (addrRecipe p x.1)).length))
        (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (List.range' (2 * (Expr.positions p.1.1 (addrRecipe p x.1)).length)
            (Expr.positions p.1.1 (addrRecipe p x.1)).length)).map
              (· - 2 * (Expr.positions p.1.1 (addrRecipe p x.1)).length))).map
        (Expr.retainedAt p.1.1 (fun _ => false) (addrRecipe p x.1))).getD x) x := by
  have hypos := rep_mem TP hr hx
  unfold circDirBr
  rw [circDirProgram_run TP (bandsP piecesP listOneP) ctxP (strandRepProgram piecesP listOneP) (projectSecond _ _) (p, x)
    hr (bandsP_run piecesP listOneP TP hP hL p x) (ctxP_run p x)
    (by rw [strandRepProgram_run_find piecesP listOneP TP hP hL hr hx]; exact hypos) (by simpa using hx),
    strandRepProgram_run_find piecesP listOneP TP hP hL hr hx]
  rfl

/-- **The direction of a letter by the program is the direction of the key by the searches.** -/
theorem ownerDirProgram_run_search (hsum : (Expr.tgtEnds p.1.1 (addrRecipe p x.1)).length =
      ((addrVertex p x.1).2.map (CutGraph.portLen p)).sum) (node : ℕ → ℕ) (occ : ℕ × ℕ → ℕ × Bool) :
    (ownerDirProgram piecesP listOneP argP).run (p, x) =
      (Expr.searchKey TP p.1.1 (addrRecipe p x.1) (pdOf p (addrVertex p x.1)) node occ
        (Expr.prefB p.1.1 argP.run (addrRecipe p x.1)) x).2.2 := by
  unfold ownerDirProgram Expr.searchKey
  rw [optCase_run, hitProgram_run piecesP listOneP TP hP hL hr hx]
  cases hk : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
      (blockCoords (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1))) with
  | some c =>
      simp only [Option.map_some]
      rw [portDirBr_run piecesP listOneP TP hP hL hr hx c hsum hk, tgtEndProgram_run]
  | none =>
      simp only [Option.map_none]
      rw [optCase_run, h1Program_run piecesP listOneP TP hP hL hr hx]
      cases hh : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)) with
      | none =>
          simp only
          rw [circDirBr_run piecesP listOneP TP hP hL hr hx]
      | some h1 =>
          simp only
          rw [pathDirBr_run piecesP listOneP argP TP hP hL hr hx h1 hh]

end Runs

end StrandProg

end SymPlGH.Record.Direct
