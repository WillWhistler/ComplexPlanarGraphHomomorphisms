module

public import SymPlGH.Evaluation.Odd.Record.NeutralEntriesAt
public import SymPlGH.Evaluation.Odd.Record.CombEntriesProgram
public import SymPlGH.Evaluation.Odd.Record.CombFoldProgram
public import SymPlGH.Evaluation.Odd.Record.KeyProgramsAt

/-!
# The neutral combs at a member as programs

Lemma 15.24 (the comb of a word: its leaves are fixed
tables of the letters, its joins the schemes of the keys and the test codes of the class codes).

From the pairs `(piece, class code)` of a word, the program `combEntriesPN` prints the postorder entries of the neutral
comb of the static data `combStaticN` (`combEntriesPN_run`, with `combEntriesNOf_eq`): the values of the letters from
tables of the letters, the schemes of the two blocks of keys (`schP`, the second block shifted by the numbers of codes
of the halves, `PhaseAction.kCodeCount`) and the test codes of the two blocks (`testsProgram`). The program
`combFoldPN` computes the cap `2 (n (K (n + 1)^K + 1) + 1)` from the number `n` of entries and runs the capped fold of
the comb on the entries; when the values of the comb have size at most `K (N + 1)^K` for the length `N` of the word,
it returns the value of the root (`combFoldPN_run`).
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

namespace PhaseAction

section CodeCount

variable {V : VerShared R laws} (A : PhaseAction V) {I : Type} {IE : BitEncoding I}

/-- **The number of codes of a node at every member** as a program of its number of positions. -/
def kCodeCount (n : Program I ℕ IE NB) : Program I ℕ IE NB :=
  let q := kAdd n (kConst 1)
  let q3 := kMul q (kMul q q)
  kAdd (kAdd (kAdd (kAdd (kConst 1) (kConst (Fintype.card R.Reg * Fintype.card R.Reg)))
    (kMul q3 (kConst (2 * V.pieces)))) (kMul q3 (kConst (4 * (2 * (V.pieces * A.winBound))))))
    (kMul q3 (kConst ((1 + Fintype.card R.Reg * Fintype.card R.Reg) * (2 * (4 * (4 * (V.pieces *
      (A.winBound * A.winBound))))))))

/-- Running the code-count program after `n` gives the code count of the output of `n`. -/
theorem kCodeCount_run (n : Program I ℕ IE NB) (v : I) : (A.kCodeCount n).run v = A.codeCount (n.run v) := by
  simp only [kCodeCount, kAdd_run, kMul_run, constant_run]
  simp only [codeCount, VerificationData.lineR, VerShared.testR, tlR, rmR, List.prod_cons, List.prod_nil]
  ring

end CodeCount

end PhaseAction

namespace PhaseComp

open CombProg

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} (N NR : C.NeutralWire) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × WordIdx R.letterDim (A.nw [b])) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.nw W)) (R.Reg × WordIdx R.letterDim (A.nw W)) L.K)

/-- **The two entries of a further letter as a program**: from `(j, pairs)`, the value of the letter `j + 1` as a right
child of the neutral comb and the static data of its join: the schemes of the two blocks, the second shifted by the
numbers of codes of the halves, and the test codes of the two blocks, the second shifted by the number of codes of the
join. -/
def pairPN : Program (ℕ × List (ℕ × ℕ)) (List (CEntry L)) (prodBitEncoding NB PL) (listBitEncoding (CEB L)) :=
  let JB := prodBitEncoding NB PL
  let j : Program _ ℕ JB NB := projectFirst NB PL
  let prs : Program _ (List (ℕ × ℕ)) JB PL := projectSecond NB PL
  let j1 : Program _ ℕ JB NB := kAdd j (kConst 1)
  let j2 : Program _ ℕ JB NB := kAdd j (kConst 2)
  let b : Program _ ℕ JB NB := (projectFirst NB NB).comp ((getAt PB (0, 0)).comp (j1.fanout prs))
  let pre1 : Program _ (List (ℕ × ℕ)) JB PL := (takeFramedList PB).comp (j1.fanout prs)
  let pre2 : Program _ (List (ℕ × ℕ)) JB PL := (takeFramedList PB).comp (j2.fanout prs)
  let rv : Program _ (CVal L) JB (CVB L) :=
    (getAt (CVB L) cdflt).comp (b.fanout (constant JB (listBitEncoding (CVB L)) (rvalTabN N NR Xs Pi)))
  let leafR : Program _ (CEntry L) JB (CEB L) :=
    ((constant JB BB true).fanout rv).fanout (constant JB (joinDataBits (recPres L)) ([], ([], ([], 0))))
  let TB := VerificationData.termBits
  let TLL := listBitEncoding TB
  let sch₀ : Program _ (List (List Term)) JB (listBitEncoding TLL) :=
    (A.schP).comp (pre1.fanout (constant JB PL [(0, 0)]))
  let SB := prodBitEncoding TLL JB
  let EB := prodBitEncoding TB SB
  let e3 : Program _ Term EB TB := projectFirst TB SB
  let x3 : Program _ (ℕ × List (ℕ × ℕ)) EB JB := (projectSecond TLL JB).comp (projectSecond TB SB)
  let shiftP : Program _ Term EB TB :=
    (kAdd (A.kCodeCount (j1.comp x3)) ((projectFirst NB _).comp e3)).fanout
      (((projectFirst NB _).comp ((projectSecond NB _).comp e3)).fanout
        (((projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp e3))).fanout
          (kAdd (kConst (A.codeCount 1))
            ((projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp e3))))))
  let sch := (appendFramedList TLL).comp (sch₀.fanout (mapOver sch₀ (mapOver (projectFirst TLL JB) shiftP)))
  let tests₀ : Program _ (List ℕ) JB NL := (V.testsProgram).comp (pre2.fanout (constant JB PL []))
  let tests := (appendFramedList NB).comp
    (tests₀.fanout (mapOver tests₀ (kAdd (projectFirst NB JB) (A.kCodeCount (j2.comp (projectSecond NB JB))))))
  let nodeJ : Program _ (CEntry L) JB (CEB L) :=
    ((constant JB BB false).fanout (constant JB (CVB L) cdflt)).fanout
      (sch.fanout ((constant JB (listBitEncoding (listBitEncoding (VB L))) []).fanout
        (tests.fanout (constant JB NB 0))))
  (consFramedList (CEB L)).comp (leafR.fanout ((singletonFramedList (CEB L)).comp nodeJ))

/-- **The postorder entries of the neutral comb of a word as a program**, from its pairs `(piece, class code)`: the
first letter, then the two entries of every further letter. -/
def combEntriesPN : Program (List (ℕ × ℕ)) (List (CEntry L)) PL (listBitEncoding (CEB L)) :=
  let prs : Program _ (List (ℕ × ℕ)) PL PL := Program.identity PL
  let idx : Program _ (List ℕ) PL NL := (rangeLen PB).comp ((dropVariableFramedList PB).comp ((kConst 1).fanout prs))
  let a0 : Program _ ℕ PL NB := (projectFirst NB NB).comp ((getAt PB (0, 0)).comp ((kConst 0).fanout prs))
  let fv : Program _ (CVal L) PL (CVB L) :=
    (getAt (CVB L) cdflt).comp (a0.fanout (constant PL (listBitEncoding (CVB L)) (fvalTabN N NR Xs Pi)))
  let leafF : Program _ (CEntry L) PL (CEB L) :=
    ((constant PL BB true).fanout fv).fanout (constant PL (joinDataBits (recPres L)) ([], ([], ([], 0))))
  (consFramedList (CEB L)).comp (leafF.fanout ((flattenFramedList (CEB L)).comp (mapOver idx (pairPN N NR Xs Pi))))

/-- **The program prints the entries of the neutral comb read from the tables.** -/
theorem combEntriesPN_run (prs : List (ℕ × ℕ)) :
    (combEntriesPN N NR Xs Pi).run prs = combEntriesNOf N NR Xs Pi prs := by
  simp only [combEntriesPN, Program.comp_run, Program.fanout_run, consFramedList_run, constant_run, projectFirst_run,
    flattenFramedList_run, mapOver_run, rangeLen_run, dropVariableFramedList_run, kConst, Program.identity_run,
    selectFramedListGetD_run, ← List.getD_eq_getElem?_getD]
  unfold combEntriesNOf
  rw [List.length_drop, List.flatMap_def]
  refine congrArg₂ List.cons rfl (congrArg List.flatten (List.map_congr_left fun j hj => ?_))
  have hj' : j + 1 < prs.length := by
    have := List.mem_range.1 hj
    omega
  simp only [pairPN, Program.comp_run, Program.fanout_run, consFramedList_run, singletonFramedList_run, constant_run,
    projectFirst_run, projectSecond_run, kAdd_run, kConst, selectFramedListGetD_run, takeFramedList_run,
    PhaseAction.schP_run, VerShared.testsProgram_run, ← List.getD_eq_getElem?_getD, List.length_take,
    List.append_nil, List.length_singleton, mapOver_run, appendFramedList_run, PhaseAction.kCodeCount_run]
  rw [min_eq_left hj'.le]
  rfl

/-- The input of the fold of the neutral comb: the cap from the number of entries, the empty stack, the entries. -/
def combFoldInPN (K : ℕ) : Program (List (ℕ × ℕ)) ((ℕ × List (CVal L)) × List (CEntry L)) PL
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding (listBitEncoding (CVB L))) (CEB L)) :=
  (((combCapProgram L K).fanout (constant (listBitEncoding (CEB L)) (listBitEncoding (CVB L)) [])).fanout
    (Program.identity (listBitEncoding (CEB L)))).comp (combEntriesPN N NR Xs Pi)

/-- Running the comb fold input program gives the cap, the empty accumulator and the comb entries.
-/
theorem combFoldInPN_run (K : ℕ) (x : List (ℕ × ℕ)) :
    (combFoldInPN N NR Xs Pi K).run x =
      (((combCapProgram L K).run ((combEntriesPN N NR Xs Pi).run x), []), (combEntriesPN N NR Xs Pi).run x) :=
  rfl

/-- The capped fold of the neutral comb on its input: the cap and the stack after the entries. -/
def combFoldCorePN (K : ℕ) : Program (List (ℕ × ℕ)) (ℕ × List (CVal L)) PL
    (prodBitEncoding unaryNatBitEncoding (listBitEncoding (CVB L))) :=
  (cappedThreadFold (listBitEncoding (CVB L)) (CEB L) (V.combJoinStepProgram (d := d)) []).comp (combFoldInPN N NR Xs Pi K)

/-- Running the comb fold core program is the capped thread fold of the comb join step over the comb
entries. -/
theorem combFoldCorePN_run (K : ℕ) (x : List (ℕ × ℕ)) :
    (combFoldCorePN N NR Xs Pi K).run x =
      (cappedThreadFold (listBitEncoding (CVB L)) (CEB L) (V.combJoinStepProgram (d := d)) []).run
        ((combFoldInPN N NR Xs Pi K).run x) :=
  Program.comp_run _ _ _

/-- **The fold of the neutral comb as a program**: the entries of the comb, the cap from their number, the capped
fold, the stack. -/
def combFoldPN (K : ℕ) : Program (List (ℕ × ℕ)) (List (CVal L)) PL (listBitEncoding (CVB L)) :=
  (projectSecond unaryNatBitEncoding (listBitEncoding (CVB L))).comp (combFoldCorePN N NR Xs Pi K)

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The program returns the value of the root of the neutral comb** (Section 15), when the values of the comb
over the word of `k + 1` letters have size at most `K (k + 2)^K`. -/
theorem combFoldPN_run (hA : A.Laws) (hN : N.Laws) (hNR : NR.LawsR) (hρ : (neutralRep C).Laws C fun _ => True)
    (hnw : ∀ b, A.nw [b] ≠ []) (code : Cl → ℕ) (hcode : Function.Injective code) (a : ℕ → Fin V.pieces)
    (cl : ℕ → Cl) (k K : ℕ)
    (hB : ∀ x ∈ (combTreeKR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl (k + 1)).evals R.conj
        (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces),
      (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size x ≤
        K * (k + 2) ^ K) :
    (combFoldPN N NR Xs Pi K).run ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) =
      [(combTreeKR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
        (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)] := by
  have hE := combEntriesNOf_eq N NR Xs Pi hA hN hNR hρ hnw code hcode a cl k
  have hsize := size_combTreeKR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl k
  have hB' : ∀ x ∈ (combTreeKR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl (k + 1)).evals R.conj
      (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces),
      (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size x ≤
        K * ((combTreeKR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl (k + 1)).size + 1) ^ K :=
    fun x hx => (hB x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hrun := treeFoldX_run R.conj (Fintype.card R.Reg)
    (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)
    (combTreeKR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl (k + 1)) _ hB'
  have hE' := (combEntriesPN_run N NR Xs Pi ((List.range (k + 1)).map fun i => ((a i).val, code (cl i)))).trans hE
  have hlen := JVTreeX.length_entriesX (cdflt (L := L))
    (combTreeKR (combStaticN N NR Xs Pi hA hN hNR hρ hnw code hcode) a cl (k + 1))
  unfold combFoldPN
  rw [Program.comp_run, projectSecond_run, combFoldCorePN_run, combFoldInPN_run, hE', combCapProgram_run, hlen]
  exact congrArg Prod.snd hrun

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
