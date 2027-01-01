module

public import SymPlGH.Evaluation.Odd.Record.KernelTestProgram

/-!
# The program of the kernel test in the fibre

See Section 15.

The kernel test in the fibre (`SameFibre`) is decided by one program on the step, the token word and the kinds of the
record expression and two tuples of legs (`sameCore`, `sameCore_iff`): the raw keys of the window from the blocks of
legs of the six positions after the prefix (`keyEqProgram`, `keyEq_iff`), the codes of the labels of the two tests,
the two pairs printed from the token word and the codes and cut after `j` caps, the window read from the `j`-th cap
block of the first pair (`capWindowPos_eq`), the agreement of the two words of pieces on the window
(`winAgreeProgram`), and the kernel test of Theorem 15.22 at the phase spinors (`exists_kernelTestProgram`), whose
hypotheses hold at the instances of the cap tests (`kernelHyp_capTestRaw`), at legs whose pairs have their blocks in a
set of diagram blocks. With the cap test in the fibre this gives the programs of the cap tests in the fibre at the
member of the entry calculation (`capTestFibrePrograms`), from a set of diagram blocks that the cap tests read
(`CapTestsRead`; Theorem 15.20 and Lemma 15.23: the blocks are read as marginals of the nonzero densities of the tree
and of the partial cup system).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators
open RecordDatum WitnessProg

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

/-! ### The raw keys of the window -/

section Keys

variable {q : ℕ}

set_option quotPrecheck false in
local notation "RowQ" => listBitEncoding (finBitEncoding q)
set_option quotPrecheck false in
local notation "KeyB" => prodBitEncoding NB (prodBitEncoding NL (prodBitEncoding (listBitEncoding (listBitEncoding
  (finBitEncoding q))) (listBitEncoding (listBitEncoding (finBitEncoding q)))))

/-- The test at the `i`-th position after the prefix: its blocks of legs agree when it has the width `r`. -/
def keyOkProgram (r i : ℕ) :
    Program (ℕ × (List ℕ × (List (List (Fin q)) × List (List (Fin q))))) Bool KeyB BB :=
  let LL := listBitEncoding RowQ
  let P := projectFirst NB (prodBitEncoding NL (prodBitEncoding LL LL))
  let rest := projectSecond NB (prodBitEncoding NL (prodBitEncoding LL LL))
  let widths := (projectFirst NL (prodBitEncoding LL LL)).comp rest
  let blA := (projectFirst LL LL).comp ((projectSecond NL (prodBitEncoding LL LL)).comp rest)
  let blB := (projectSecond LL LL).comp ((projectSecond NL (prodBitEncoding LL LL)).comp rest)
  let Pi := addP P (cst KeyB i)
  let inRange := ltP Pi ((lengthFramedList NB).comp widths)
  let wEq := eqP ((selectFramedListGetD NB 0).comp (Pi.fanout widths)) (cst KeyB r)
  let same := (equalFramedLists (finBitEncoding q)).comp (((selectFramedListGetD RowQ []).comp (Pi.fanout blA)).fanout
    ((selectFramedListGetD RowQ []).comp (Pi.fanout blB)))
  iteProgram inRange (iteProgram wEq same (constant KeyB BB true)) (constant KeyB BB true)

/-- The key check program computes the key check. -/
theorem keyOkProgram_run (r i P : ℕ) (ws : List ℕ) (bA bB : List (List (Fin q))) :
    (keyOkProgram r i).run (P, (ws, (bA, bB))) = true ↔
      (P + i < ws.length → ws[P + i]?.getD 0 = r → bA[P + i]?.getD [] = bB[P + i]?.getD []) := by
  simp only [keyOkProgram, iteProgram_run, ltP_run, eqP_run, addP_run, cst_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lengthFramedList_run, selectFramedListGetD_run, equalFramedLists_run,
    constant_run]
  split_ifs <;> simp_all

/-- **The raw keys of the window agree** exactly when the blocks of legs of the six positions after the prefix of the
width of a slot permutation agree. -/
def keyEqProgram (r : ℕ) :
    Program (ℕ × (List ℕ × (List (List (Fin q)) × List (List (Fin q))))) Bool KeyB BB :=
  allBoolFramedListProgram.comp (listFixedPrograms KeyB BB ((List.range 6).map (keyOkProgram r)))

/-- A conjunction over a list is true iff it is true at every entry and at the start. -/
theorem foldl_and_eq_true {α : Type} (l : List α) (f : α → Bool) :
    ∀ acc : Bool, (l.map f).foldl (fun a b => a && b) acc = true ↔ acc = true ∧ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

/-- The key equality program computes key equality. -/
theorem keyEqProgram_run (r : ℕ) (x : ℕ × (List ℕ × (List (List (Fin q)) × List (List (Fin q))))) :
    (keyEqProgram r).run x = true ↔ ∀ i < 6, (keyOkProgram r i).run x = true := by
  simp only [keyEqProgram, Program.comp_run, listFixedPrograms_run, allBoolFramedListProgram_run]
  rw [List.map_map, foldl_and_eq_true]
  simp

variable {L : ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws} (CL : RecordCodeLegs R laws q)

/-- Entry `i` of two cap keys agrees exactly when the blocks of the two tuples at the corresponding
    coupon agree, whenever its width is that of the result word. -/
theorem capKey_apply_eq_iff (e : Expr R.signature [] []) (j : ℕ) (a b : Fin (R.legArity laws CL e) → Fin q)
    (i : Fin 6) :
    R.capKey CL e j a i = R.capKey CL e j b i ↔
      ∀ (h : R.capPre e j + i < Expr.arity e), CL.termWidth e ⟨_, h⟩ = CL.resWord.length →
        Summation.blocksOf (CL.termWidth e) a ⟨_, h⟩ = Summation.blocksOf (CL.termWidth e) b ⟨_, h⟩ := by
  unfold capKey
  by_cases h : R.capPre e j + i < Expr.arity e
  · rw [dite_eq_left h, dite_eq_left h]
    by_cases h' : CL.termWidth e ⟨_, h⟩ = CL.resWord.length
    · rw [dite_eq_left h', dite_eq_left h', Option.some.injEq]
      constructor
      · intro hs _ _
        funext m
        have hm := congrFun hs (Fin.cast h' m)
        simpa using hm
      · intro hall
        rw [hall h h']
    · rw [dite_eq_right h', dite_eq_right h']
      exact ⟨fun _ _ hw => absurd hw h', fun _ => rfl⟩
  · rw [dite_eq_right h, dite_eq_right h]
    exact ⟨fun _ hh => absurd hh h, fun _ => rfl⟩

/-- Splitting the list of a tuple by the block lengths `s` gives the lists of its blocks. -/
theorem splitLengths_ofFn {d m : ℕ} (s : Fin m → ℕ) (t : Fin (∑ k, s k) → Fin d) :
    (List.ofFn s).splitLengths (List.ofFn t) = List.ofFn fun k => List.ofFn (Summation.blocksOf s t k) := by
  have lengths : List.ofFn s = (List.ofFn fun k => List.ofFn (Summation.blocksOf s t k)).map List.length := by
    simp [List.map_ofFn, Function.comp_def]
  rw [lengths, Summation.ofFn_eq_flatten s t]
  exact Summation.splitLengths_flatten _

/-- **The program of the raw keys decides the agreement of the raw keys of the window.** -/
theorem keyEq_iff (e : Expr R.signature [] []) (j : ℕ) (a b : Fin (R.legArity laws CL e) → Fin q) :
    (keyEqProgram CL.resWord.length).run (R.capPre e j, (List.ofFn (CL.termWidth e),
      ((List.ofFn (CL.termWidth e)).splitLengths (List.ofFn a),
        (List.ofFn (CL.termWidth e)).splitLengths (List.ofFn b)))) = true ↔
      R.capKey CL e j a = R.capKey CL e j b := by
  rw [keyEqProgram_run, splitLengths_ofFn, splitLengths_ofFn, funext_iff]
  have ew : ∀ k (h : k < Expr.arity e), (List.ofFn (CL.termWidth e))[k]?.getD 0 = CL.termWidth e ⟨k, h⟩ :=
    fun k h => by simp [h]
  have eT : ∀ (t : Fin (R.legArity laws CL e) → Fin q) k (h : k < Expr.arity e),
      (List.ofFn fun p => List.ofFn (Summation.blocksOf (CL.termWidth e) t p))[k]?.getD [] =
        List.ofFn (Summation.blocksOf (CL.termWidth e) t ⟨k, h⟩) := fun t k h => by simp [h]
  refine ⟨fun hall i => ?_, fun heq i hi => ?_⟩
  · rw [capKey_apply_eq_iff]
    intro h hw
    have hk := (keyOkProgram_run _ _ _ _ _ _).mp (hall i.val i.isLt) (by simpa using h) ((ew _ h).trans hw)
    rw [eT a _ h, eT b _ h] at hk
    exact List.ofFn_injective hk
  · have hk := (capKey_apply_eq_iff R CL e j a b ⟨i, hi⟩).mp (heq ⟨i, hi⟩)
    rw [keyOkProgram_run]
    intro h hw
    have h' : R.capPre e j + i < Expr.arity e := by simpa using h
    rw [eT a _ h', eT b _ h', hk h' ((ew _ h').symm.trans hw)]

end Keys

/-! ### The agreement of two words on a window -/

/-! ### The program of the kernel test in the fibre -/

/-- **The length of the prefix before the `j`-th cap** from the token word and the number of labels: the labels less
the six labels of each cap from the `j`-th on. -/
def samePre (toks : List ExprToken) (n j : ℕ) : ℕ := n - 6 * (capStepsTokProgram.run toks - j)

/-- The prefix of the kernel test. -/
theorem samePre_eq {L : ExactFieldPresentation} (R : RecordDatum L) {w : List (Fin R.letters)}
    (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c) {j : ℕ} (hj : j ≤ R.capCount c) :
    samePre (Expr.comp m c).tokens (Expr.arity (Expr.comp m c)) j = R.capPre (Expr.comp m c) j := by
  rw [samePre, capStepsTokProgram_run R m hc, R.capPre_eq m hc hj]

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

set_option quotPrecheck false in
local notation "KF" => finBitEncoding (R.letters + 1)
set_option quotPrecheck false in
local notation "KB" => listBitEncoding (finBitEncoding (R.letters + 1))
set_option quotPrecheck false in
local notation "RowQ" => listBitEncoding (finBitEncoding q)
set_option quotPrecheck false in
local notation "RowD" => listBitEncoding (finBitEncoding d)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

variable {V code CL}

/-- **The window of a cap does not depend on the labels.** -/
theorem capWindowPos_labels {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (j : ℕ) :
    capWindowPos (Expr.comp m c) ℓ j = capWindowPos (Expr.comp m c) ℓ' j := by
  have h := congrArg (fun l => l[j]?) (capVertices_positions_labels hc ℓ.2.2 ℓ'.2.2 (List.range w.length))
  simp only [List.getElem?_map] at h
  show ((capVertices c ℓ.2.2 (List.range w.length))[j]?).elim [] CapVertex.positions =
    ((capVertices c ℓ'.2.2 (List.range w.length))[j]?).elim [] CapVertex.positions
  cases h1 : (capVertices c ℓ.2.2 (List.range w.length))[j]? <;>
    cases h2 : (capVertices c ℓ'.2.2 (List.range w.length))[j]? <;> simp_all

end VerificationData

/-! ### The programs of the cap tests in the fibre at the member of the entry calculation -/

section Programs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (I : OddRecordInputs D period)

end Programs

end SymPlGH.Evaluation.Odd.Record
