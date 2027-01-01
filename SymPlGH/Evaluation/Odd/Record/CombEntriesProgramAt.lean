module

public import SymPlGH.Evaluation.Odd.Record.CombEntriesAt
public import SymPlGH.Evaluation.Odd.Record.CombEntriesProgram
public import SymPlGH.Evaluation.Odd.Record.KeyProgramsAt

/-!
# The postorder entries of the comb of a word at the members of a family as a program

Lemma 15.24 (the comb of a word: its leaves are fixed tables of
the letters at the members, its joins the schemes of the keys, the test codes of the class codes and the vector schemes
of the labels), Lemma 15.17.

From the pairs `(piece, class code)` of a word and its labels, the program `combEntriesPAt` prints the postorder entries
of the comb of the static data `combStaticAt` read at the member `i₀` (`combEntriesPAt_run`, with `combEntriesAtOf_eq`):
the value of the first letter from a table of the letters with the vector table of the rows of the labels over a table
of coefficients (`fvalPAt`), the values of the letters as right children from a table read at the member code reached
along the word before them (`memFoldProgram`), the schemes of the keys (`schP`), the vector schemes from the templates
of the letters and the rows of the labels (`applyRowsProgram`), and the test codes of the class codes (`testsProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg KeyProg
open CombExt (pfx clsPfx length_pfx)
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseFamily

open CombProg

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)
  {M : ℕ} (eι : F.ι ≃ Fin M) (i₀ : F.ι)

/-- **The value of the first letter as a program**, from the pairs of the word and the labels (`fvalLabsAt`). -/
def fvalPAt : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) (CVal L) IB (CVB L) :=
  let I := IB
  let prs : Program _ (List (ℕ × ℕ)) I PL := projectFirst PL labelsBits
  let labs : Program _ (List (List (ℕ × ℕ))) I labelsBits := projectSecond PL labelsBits
  let a0 : Program _ ℕ I NB := (projectFirst NB NB).comp ((getAt PB (0, 0)).comp ((kConst 0).fanout prs))
  let N : Program _ ℕ I NB := (lengthFramedList PB).comp prs
  let fv : Program _ (CVal L) I (CVB L) := (getAt (CVB L) cdflt).comp
    (a0.fanout (constant I (listBitEncoding (CVB L)) (fvalTabAt Wa F Xs Pi i₀)))
  let rows : Program _ (List (List (recPres L).K)) I (LeafProg.KLL L) :=
    (rowsP L (Fintype.card R.Reg) V.rowTab).comp (labs.fanout ((kConst 0).fanout a0))
  let T : Program _ (List (List (List (List (List (recPres L).K))))) I (LeafProg.K5 L) :=
    kIf (LeafProg.K5 L) (kEq N (kConst 1))
      ((getAt (LeafProg.K5 L) []).comp (a0.fanout (constant I (listBitEncoding (LeafProg.K5 L)) (vt1TabAt F i₀))))
      ((getAt (LeafProg.K5 L) []).comp (a0.fanout (constant I (listBitEncoding (LeafProg.K5 L)) (vtnTabAt F i₀))))
  let vt := (LeafProg.vtabProgram L).comp (rows.fanout T)
  let nv : Program _ (NodeVal (recPres L).K) I (nodeValBits (recPres L)) :=
    (projectFirst (nodeValBits (recPres L)) (CombExt.combEBits (recPres L))).comp fv
  let tab := (projectFirst (LeafProg.K5 L) (prodBitEncoding (LeafProg.K4 L) labelsBits)).comp nv
  let lbl := (projectSecond (LeafProg.K4 L) labelsBits).comp
    ((projectSecond (LeafProg.K5 L) (prodBitEncoding (LeafProg.K4 L) labelsBits)).comp nv)
  let rc := (projectSecond (nodeValBits (recPres L)) (CombExt.combEBits (recPres L))).comp fv
  (tab.fanout (vt.fanout lbl)).fanout rc

/-- The value program at a family of members computes the values. -/
theorem fvalPAt_run (prs : List (ℕ × ℕ)) (labs : List (List (ℕ × ℕ))) :
    (fvalPAt Wa F Xs Pi i₀).run (prs, labs) = fvalLabsAt Wa F Xs Pi i₀ (prs.getD 0 (0, 0)).1 labs prs.length := by
  simp only [fvalPAt, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    selectFramedListGetD_run, kIf_run, kEq_run, lengthFramedList_run, rowsP_run, ← List.getD_eq_getElem?_getD]
  unfold fvalLabsAt
  by_cases h : prs.length = 1
  · simp only [h, Nat.beq_refl, ite_true, VerShared.rowOf_eq_run]
  · have h' : Nat.beq prs.length 1 = false := Bool.eq_false_iff.2 fun hb => h (by rwa [Nat.beq_eq] at hb)
    simp only [h, h', Bool.false_eq_true, ite_false, VerShared.rowOf_eq_run]

/-- **The two entries of a further letter as a program**: from `(j, (pairs, labels))`, the value of the letter `j + 1`
as a right child at the member code reached along the word before it, and the static data of its join. -/
def pairPAt : Program (ℕ × (List (ℕ × ℕ) × List (List (ℕ × ℕ)))) (List (CEntry L)) (prodBitEncoding NB IB)
    (listBitEncoding (CEB L)) :=
  let JB := prodBitEncoding NB IB
  let j : Program _ ℕ JB NB := projectFirst NB IB
  let prs : Program _ (List (ℕ × ℕ)) JB PL := (projectFirst PL labelsBits).comp (projectSecond NB IB)
  let labs : Program _ (List (List (ℕ × ℕ))) JB labelsBits := (projectSecond PL labelsBits).comp (projectSecond NB IB)
  let N : Program _ ℕ JB NB := (lengthFramedList PB).comp prs
  let j1 : Program _ ℕ JB NB := kAdd j (kConst 1)
  let j2 : Program _ ℕ JB NB := kAdd j (kConst 2)
  let b : Program _ ℕ JB NB := (projectFirst NB NB).comp ((getAt PB (0, 0)).comp (j1.fanout prs))
  let pre1 : Program _ (List (ℕ × ℕ)) JB PL := (takeFramedList PB).comp (j1.fanout prs)
  let pre2 : Program _ (List (ℕ × ℕ)) JB PL := (takeFramedList PB).comp (j2.fanout prs)
  let m : Program _ ℕ JB NB := (F.memFoldProgram eι (eι i₀).val).comp ((mapFramedList (projectFirst NB NB)).comp pre1)
  let rv : Program _ (CVal L) JB (CVB L) := (getAt (CVB L) cdflt).comp (b.fanout
    ((getAt (listBitEncoding (CVB L)) []).comp
    (m.fanout (constant JB (listBitEncoding (listBitEncoding (CVB L))) (rvalTabAt Wa F Xs Pi eι i₀)))))
  let leafR : Program _ (CEntry L) JB (CEB L) :=
    ((constant JB BB true).fanout rv).fanout (constant JB (joinDataBits (recPres L)) ([], ([], ([], 0))))
  let sch := (A.schP).comp (pre1.fanout (constant JB PL [(0, 0)]))
  let rows := (rowsP L (Fintype.card R.Reg) V.rowTab).comp (labs.fanout (j1.fanout b))
  let tmpl : Program _ (List (List (Term × ℕ))) JB TQL :=
    (getAt TQL []).comp (b.fanout (constant JB (listBitEncoding TQL) V.vschTab))
  let tsel : Program _ (List (List (Term × ℕ))) JB TQL :=
    kIf TQL (kEq j2 N) ((takeFramedList (listBitEncoding TQ)).comp ((kConst 1).fanout tmpl)) tmpl
  let vs := (applyRowsProgram L).comp (rows.fanout tsel)
  let tests := (V.testsProgram).comp (pre2.fanout (constant JB PL []))
  let nodeJ : Program _ (CEntry L) JB (CEB L) :=
    ((constant JB BB false).fanout (constant JB (CVB L) cdflt)).fanout
      (sch.fanout (vs.fanout (tests.fanout (constant JB NB 0))))
  (consFramedList (CEB L)).comp (leafR.fanout ((singletonFramedList (CEB L)).comp nodeJ))

/-- **The postorder entries of the comb of a word as a program**, from its pairs `(piece, class code)` and its labels:
the first letter, then the two entries of every further letter. -/
def combEntriesPAt : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) (List (CEntry L)) IB (listBitEncoding (CEB L)) :=
  let prs : Program _ (List (ℕ × ℕ)) IB PL := projectFirst PL labelsBits
  let idx : Program _ (List ℕ) IB NL := (rangeLen PB).comp ((dropVariableFramedList PB).comp ((kConst 1).fanout prs))
  let leafF : Program _ (CEntry L) IB (CEB L) :=
    ((constant IB BB true).fanout (fvalPAt Wa F Xs Pi i₀)).fanout
      (constant IB (joinDataBits (recPres L)) ([], ([], ([], 0))))
  (consFramedList (CEB L)).comp (leafF.fanout ((flattenFramedList (CEB L)).comp
    (mapOver idx (pairPAt Wa F Xs Pi eι i₀))))

/-- **The program prints the entries of the comb read from the tables.** -/
theorem combEntriesPAt_run (prs : List (ℕ × ℕ)) (labs : List (List (ℕ × ℕ))) :
    (combEntriesPAt Wa F Xs Pi eι i₀).run (prs, labs) = combEntriesAtOf Wa F Xs Pi eι i₀ prs labs := by
  simp only [combEntriesPAt, Program.comp_run, Program.fanout_run, consFramedList_run, constant_run, projectFirst_run,
    flattenFramedList_run, mapOver_run, rangeLen_run, dropVariableFramedList_run, kConst, fvalPAt_run]
  unfold combEntriesAtOf
  rw [List.length_drop, List.flatMap_def]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have hj' : j + 1 < prs.length := by
    have := List.mem_range.1 hj
    omega
  simp only [pairPAt, Program.comp_run, Program.fanout_run, consFramedList_run, singletonFramedList_run, constant_run,
    projectFirst_run, projectSecond_run, kAdd_run, kConst, kIf_run, kEq_run, lengthFramedList_run,
    selectFramedListGetD_run, takeFramedList_run, mapFramedList_run, F.memFoldProgram_run eι (eι i₀).isLt.le,
    PhaseAction.schP_run, VerShared.testsProgram_run, rowsP_run, ← List.getD_eq_getElem?_getD,
    ← VerShared.rowOf_eq_run, List.length_take, List.append_nil, List.length_singleton]
  have hpf : (projectFirst natBitEncoding natBitEncoding).run = Prod.fst :=
    funext fun x => projectFirst_run natBitEncoding natBitEncoding x
  rw [min_eq_left hj'.le, hpf, applyRowsProgram_run]
  by_cases h : j + 2 = prs.length
  · simp only [h, Nat.beq_refl, ite_true]
  · have h' : Nat.beq (j + 2) prs.length = false := Bool.eq_false_iff.2 fun hb => h (by rwa [Nat.beq_eq] at hb)
    simp only [h, h', Bool.false_eq_true, ite_false]

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
