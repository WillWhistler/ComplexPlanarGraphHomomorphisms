module

public import SymPlGH.Evaluation.Odd.Record.CombEntries

/-!
# The postorder entries of the comb of a word as a program

Lemma 15.24 (the comb of a word: its leaves are fixed tables of
the letters, its joins the schemes of all members, the test keys of the member and the vector schemes of the labels).

From the pairs `(piece, class code)` of a word and its labels, the program `combEntriesProgram` prints the postorder entries
of the comb of the static data `combStatic` (`combEntriesP_run`, with `combEntriesOf_eq`): the value of the first letter
from a table of the letters with the vector table of the rows of the labels over a table of coefficients (`vtabProgram`), the
values of the letters as right children from a table read at the member code reached along the word before them
(`memFoldProgram`), the schemes of all members (`allSchProgram`), the vector schemes from the templates of the letters and the
rows of the labels (`applyRowsProgram`), and the test keys of the member (`testsAtProgram`).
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

namespace CombProg

variable (L : ExactFieldPresentation)

/-- Pairs of naturals. -/
abbrev PB : BitEncoding (ℕ × ℕ) := prodBitEncoding NB NB
/-- Lists of pairs. -/
abbrev PL : BitEncoding (List (ℕ × ℕ)) := listBitEncoding PB
/-- Terms. -/
abbrev TB : BitEncoding Term := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))
/-- The entries of a template. -/
abbrev TQ : BitEncoding (Term × ℕ) := prodBitEncoding TB NB
/-- The blocks of a template. -/
abbrev TQL : BitEncoding (List (List (Term × ℕ))) := listBitEncoding (listBitEncoding TQ)
/-- Vector terms. -/
abbrev VB : BitEncoding (VTerm (recPres L).K) := prodBitEncoding TB (recPres L).bitEncoding
/-- The values of the nodes of the combs. -/
abbrev CVB : BitEncoding (CVal L) := prodBitEncoding (nodeValBits (recPres L)) (CombExt.combEBits (recPres L))
/-- The entries of the combs. -/
abbrev CEB : BitEncoding (CEntry L) := prodBitEncoding (prodBitEncoding BB (CVB L)) (joinDataBits (recPres L))
/-- The input: the pairs of a word and its labels. -/
abbrev IB : BitEncoding (List (ℕ × ℕ) × List (List (ℕ × ℕ))) := prodBitEncoding PL labelsBits

/-! ## The rows of the labels and the vector schemes -/

/-- **The row of a label as a program**: `(ℓ, (n, b)) ↦` the row of the table `T` at the letter `b`, read at the entry
`n` of `ℓ` (the register `r₀` when the label is shorter). -/
def rowOfProgram (r₀ : ℕ) (T : List (List (List (List (recPres L).K)))) :
    Program (List (ℕ × ℕ) × (ℕ × ℕ)) (List (recPres L).K) (prodBitEncoding PL PB) (LeafProg.KL L) :=
  let X := prodBitEncoding PL PB
  let ℓ : Program _ (List (ℕ × ℕ)) X PL := projectFirst PL PB
  let n : Program _ ℕ X NB := (projectFirst NB NB).comp (projectSecond PL PB)
  let b : Program _ ℕ X NB := (projectSecond NB NB).comp (projectSecond PL PB)
  let e : Program _ (ℕ × ℕ) X PB := (getAt PB (r₀, 0)).comp (n.fanout ℓ)
  let tb := (getAt (LeafProg.K3 L) []).comp (b.fanout (constant X (LeafProg.K4 L) T))
  let tr := (getAt (LeafProg.KLL L) []).comp (((projectFirst NB NB).comp e).fanout tb)
  (getAt (LeafProg.KL L) []).comp (((projectSecond NB NB).comp e).fanout tr)

/-- The row program computes a row. -/
theorem rowOfProgram_run (r₀ : ℕ) (T : List (List (List (List (recPres L).K)))) (ℓ : List (ℕ × ℕ)) (n b : ℕ) :
    (rowOfProgram L r₀ T).run (ℓ, (n, b)) =
      ((T.getD b []).getD (ℓ.getD n (r₀, 0)).1 []).getD (ℓ.getD n (r₀, 0)).2 [] := by
  simp only [rowOfProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- **The rows of the labels as a program**: `(labs, (n, b)) ↦ labs.map (ℓ ↦ row of ℓ)`. -/
def rowsP (r₀ : ℕ) (T : List (List (List (List (recPres L).K)))) :
    Program (List (List (ℕ × ℕ)) × (ℕ × ℕ)) (List (List (recPres L).K)) (prodBitEncoding labelsBits PB)
      (LeafProg.KLL L) :=
  let X := prodBitEncoding labelsBits PB
  mapOver (projectFirst labelsBits PB) ((rowOfProgram L r₀ T).comp ((projectFirst PL X).fanout
    ((projectSecond labelsBits PB).comp (projectSecond PL X))))

/-- The rows program computes the rows. -/
theorem rowsP_run (r₀ : ℕ) (T : List (List (List (List (recPres L).K)))) (labs : List (List (ℕ × ℕ))) (n b : ℕ) :
    (rowsP L r₀ T).run (labs, (n, b)) = labs.map fun ℓ => (rowOfProgram L r₀ T).run (ℓ, (n, b)) := by
  simp only [rowsP, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]

/-- **The vector schemes from rows and a template as a program** (`applyRows`). -/
def applyRowsProgram : Program (List (List (recPres L).K) × List (List (Term × ℕ))) (List (List (VTerm (recPres L).K)))
    (prodBitEncoding (LeafProg.KLL L) TQL) (listBitEncoding (listBitEncoding (VB L))) :=
  let X := prodBitEncoding (LeafProg.KLL L) TQL
  let X₁ := prodBitEncoding (listBitEncoding TQ) X
  let X₂ := prodBitEncoding (LeafProg.KL L) X₁
  let X₃ := prodBitEncoding TQ X₂
  let e : Program _ (Term × ℕ) X₃ TQ := projectFirst TQ X₂
  let row : Program _ (List (recPres L).K) X₃ (LeafProg.KL L) := (projectFirst (LeafProg.KL L) X₁).comp
    (projectSecond TQ X₂)
  let term : Program _ (VTerm (recPres L).K) X₃ (VB L) :=
    ((projectFirst TB NB).comp e).fanout ((getAt (recPres L).bitEncoding 0).comp
      (((projectSecond TB NB).comp e).fanout row))
  let perRow : Program _ (List (VTerm (recPres L).K)) X₂ (listBitEncoding (VB L)) :=
    mapOver ((projectFirst (listBitEncoding TQ) X).comp (projectSecond (LeafProg.KL L) X₁)) term
  let perBlock : Program _ (List (List (VTerm (recPres L).K))) X₁ (listBitEncoding (listBitEncoding (VB L))) :=
    mapOver ((projectFirst (LeafProg.KLL L) TQL).comp (projectSecond (listBitEncoding TQ) X)) perRow
  (flattenFramedList (listBitEncoding (VB L))).comp (mapOver (projectSecond (LeafProg.KLL L) TQL) perBlock)

/-- The apply-rows program applies the rows. -/
theorem applyRowsProgram_run (rows : List (List (recPres L).K)) (T : List (List (Term × ℕ))) :
    (applyRowsProgram L).run (rows, T) = VerificationData.applyRows rows T := by
  simp only [applyRowsProgram, VerificationData.applyRows, Program.comp_run, mapOver_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, flattenFramedList_run, selectFramedListGetD_run, List.flatMap_def,
    List.getD_eq_getElem?_getD]

end CombProg

namespace VerShared

open CombProg
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws) {d : ℕ} {M : ℕ}

/-- The row of a label is printed by `rowOfProgram` from the table of rows. -/
theorem rowOf_eq_run (b : ℕ) (ℓ : List (ℕ × ℕ)) (n : ℕ) :
    V.rowOf b ℓ n = (rowOfProgram L (Fintype.card R.Reg) V.rowTab).run (ℓ, (n, b)) := by
  rw [rowOfProgram_run]
  rfl

end VerShared

namespace VerificationData
open VerShared (rowOf_eq_run)

open CombProg
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws) {d : ℕ}
  (xs : (b : Fin V.pieces) → ℕ → V.St laws [b]) (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (i₀ : Fam.ι)

/-- **The value of the first letter as a program**, from the pairs of the word and the labels (`fvalLabs`). -/
def fvalProgram : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) (CVal L) (IB) (CVB L) :=
  let I := IB
  let prs : Program _ (List (ℕ × ℕ)) I PL := projectFirst PL labelsBits
  let labs : Program _ (List (List (ℕ × ℕ))) I labelsBits := projectSecond PL labelsBits
  let a0 : Program _ ℕ I NB := (projectFirst NB NB).comp ((getAt PB (0, 0)).comp ((kConst 0).fanout prs))
  let N : Program _ ℕ I NB := (lengthFramedList PB).comp prs
  let fv : Program _ (CVal L) I (CVB L) := (getAt (CVB L) cdflt).comp
    (a0.fanout (constant I (listBitEncoding (CVB L)) (V.fvalTab xs Fam eι i₀ (d := d))))
  let rows : Program _ (List (List (recPres L).K)) I (LeafProg.KLL L) :=
    (rowsP L (Fintype.card R.Reg) V.rowTab).comp (labs.fanout ((kConst 0).fanout a0))
  let T : Program _ (List (List (List (List (List (recPres L).K))))) I (LeafProg.K5 L) :=
    kIf (LeafProg.K5 L) (kEq N (kConst 1))
      ((getAt (LeafProg.K5 L) []).comp (a0.fanout (constant I (listBitEncoding (LeafProg.K5 L)) (V.vt1Tab Fam i₀))))
      ((getAt (LeafProg.K5 L) []).comp (a0.fanout (constant I (listBitEncoding (LeafProg.K5 L)) (V.vtnTab Fam i₀))))
  let vt := (LeafProg.vtabProgram L).comp (rows.fanout T)
  let nv : Program _ (NodeVal (recPres L).K) I (nodeValBits (recPres L)) :=
    (projectFirst (nodeValBits (recPres L)) (CombExt.combEBits (recPres L))).comp fv
  let tab := (projectFirst (LeafProg.K5 L) (prodBitEncoding (LeafProg.K4 L) labelsBits)).comp nv
  let lbl := (projectSecond (LeafProg.K4 L) labelsBits).comp
    ((projectSecond (LeafProg.K5 L) (prodBitEncoding (LeafProg.K4 L) labelsBits)).comp nv)
  let rc := (projectSecond (nodeValBits (recPres L)) (CombExt.combEBits (recPres L))).comp fv
  (tab.fanout (vt.fanout lbl)).fanout rc

/-- **The two entries of a further letter as a program**: from `(j, (pairs, labels))`, the value of the letter `j + 1`
as a right child at the member code reached along the word before it, and the static data of its join. -/
def pairP : Program (ℕ × (List (ℕ × ℕ) × List (List (ℕ × ℕ)))) (List (CEntry L)) (prodBitEncoding NB IB)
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
  let m : Program _ ℕ JB NB := (memFoldProgram Fam eι (eι i₀).val).comp ((mapFramedList (projectFirst NB NB)).comp pre1)
  let rv : Program _ (CVal L) JB (CVB L) := (getAt (CVB L) cdflt).comp (b.fanout ((getAt (listBitEncoding (CVB L)) []).comp
    (m.fanout (constant JB (listBitEncoding (listBitEncoding (CVB L))) (V.rvalTab xs Fam eι (d := d))))))
  let leafR : Program _ (CEntry L) JB (CEB L) :=
    ((constant JB BB true).fanout rv).fanout (constant JB (joinDataBits (recPres L)) ([], ([], ([], 0))))
  let sch := (V.allSchProgram M).comp (((constant JB NB 0).fanout pre1).fanout
    ((constant JB NB 0).fanout (constant JB PL [(0, 0)])))
  let rows := (rowsP L (Fintype.card R.Reg) V.rowTab).comp (labs.fanout (j1.fanout b))
  let tmpl : Program _ (List (List (Term × ℕ))) JB TQL :=
    (getAt TQL []).comp (b.fanout (constant JB (listBitEncoding TQL) V.vschTab))
  let tsel : Program _ (List (List (Term × ℕ))) JB TQL :=
    kIf TQL (kEq j2 N) ((takeFramedList (listBitEncoding TQ)).comp ((kConst 1).fanout tmpl)) tmpl
  let vs := (applyRowsProgram L).comp (rows.fanout tsel)
  let tests := (V.testsAtProgram).comp (((constant JB NB (eι i₀).val).fanout pre2).fanout
    ((constant JB NB 0).fanout (constant JB PL [])))
  let nodeJ : Program _ (CEntry L) JB (CEB L) :=
    ((constant JB BB false).fanout (constant JB (CVB L) cdflt)).fanout
      (sch.fanout (vs.fanout (tests.fanout (constant JB NB 0))))
  (consFramedList (CEB L)).comp (leafR.fanout ((singletonFramedList (CEB L)).comp nodeJ))

/-- **The postorder entries of the comb of a word as a program**, from its pairs `(piece, class code)` and its labels:
the first letter, then the two entries of every further letter. -/
def combEntriesProgram : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) (List (CEntry L)) IB (listBitEncoding (CEB L)) :=
  let prs : Program _ (List (ℕ × ℕ)) IB PL := projectFirst PL labelsBits
  let idx : Program _ (List ℕ) IB NL := (rangeLen PB).comp ((dropVariableFramedList PB).comp ((kConst 1).fanout prs))
  let leafF : Program _ (CEntry L) IB (CEB L) :=
    ((constant IB BB true).fanout (V.fvalProgram xs Fam eι i₀ (d := d))).fanout
      (constant IB (joinDataBits (recPres L)) ([], ([], ([], 0))))
  (consFramedList (CEB L)).comp (leafF.fanout ((flattenFramedList (CEB L)).comp
    (mapOver idx (V.pairP xs Fam eι i₀ (d := d)))))

end VerificationData

end SymPlGH.Evaluation.Odd.Record
