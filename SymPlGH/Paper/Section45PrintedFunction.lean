module

public import SymPlGH.Paper.Section45CandidateCases
public import SymPlGH.Paper.Section44ShapesFull
public import SymPlGH.Paper.OddMomentShapesPrinted

/-!
# Theorem 45.2 for the function as printed

The function of Theorem 45.2, defined by its five cases with the lists the paper names:

* (0) `true`;
* (1) some valid shape of a certificate of Section 43, of size at most the bound of Theorem 43.9, has, completed, a
  true sentence: the shapes are those of Theorem 43.9 at the period `2 n_tor(b)` of the procedure (`codePeriod`), with
  the size bound `pairNormAtIdx paperIdx (paperPrm c)` of `OddMomentSharp.theorem_43_9` (`caseOneCode`);
* (2) some matrix of the list of Lemma 45.1(c) passes its check and the function is `true` at its code;
* (3) some candidate of Lemma 45.1(b) passes its check and either its reduced matrix has order `n = 1`, or some shape
  of the list of Theorem 42.2 that is valid with this candidate as its candidate data has a true sentence
  (`caseThreeAt`);
* (4) some candidate passes its check and either its reduced matrix has order `n = 1`, or some shape of the list of
  Theorem 44.4 for this candidate (`printedListAny c w`, the valid shapes within the bounds formed at the candidate)
  has, completed, a true sentence formed with the replica of this candidate (`caseFourList`).

`theorem_45_2_printed_full`: the clauses hold by definition, the function is computable, and at the code of every sheet
its value is `true` if and only if the sheet has finite type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision SymPlGH.Assembly
open SymPlGH.Assembly.OuterJoin SymPlGH.Decision.Bounded SymPlGH.Decision.Run
  SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert SymPlGH.Algorithm.Language
open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddCol
open SymPlGH.Paper.PlainLengths SymPlGH.Paper.OddMomentSharp SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Bound
open SymPlGH.Paper.FiniteDisjunctionPrinted SymPlGH.Paper.AtCandidate SymPlGH.Paper.PrintedRows

namespace PrintedCases

/-- **The certificates of the case (1)**: the shapes of Theorem 43.9 at the period `2 n_tor(b)` of the procedure,
with the size bound of `OddMomentSharp.theorem_43_9`. -/
def oddMomentSpecCode : BoundedSpec :=
  ofBranchSpec (rowsSpec (ordData ordMore ordMore_computable)) (fun c => pairNormAtIdx paperIdx (paperPrm c))
    OddMomentSharp.theorem_43_9_core.1

theorem oddMomentSpecCode_size (c : SheetCode) : oddMomentSpecCode.size c = pairNormAtIdx paperIdx (paperPrm c) :=
  rfl

/-- Soundness of the certificates of the case (1): a valid shape with a true sentence gives finite type. -/
theorem oddMomentSpecCode_soundB : BranchSoundB (fun _ => oddMomentSpecCode) .ordinaryOdd :=
  branchSoundB_of rfl (OrdPal.ordOdd_branchSound_moreAt codePeriod
    (fun _ => rowsSpec (ordData ordMore ordMore_computable)) rfl)

/-- Completeness of the certificates of the case (1) at the bound of Theorem 43.9. -/
theorem oddMomentSpecCode_completeB : BranchCompleteB (fun _ => oddMomentSpecCode) .ordinaryOdd :=
  ordinaryOdd_branchCompleteB_paperPrmAt codePeriod (sps := fun _ => rowsSpec (ordData ordMore ordMore_computable))
    rfl rfl

/-- **The case (1)**: some valid shape of size at most the bound of Theorem 43.9 has, completed, a true sentence. -/
def caseOneCode (c : SheetCode) : Bool := certsOK oddMomentSpecCode c

/-- **The shapes of the case (4) at a candidate `w`**: some shape of the list of Theorem 44.4 for `w` has, completed,
a true sentence formed with `w`. -/
def caseFourList (c : SheetCode) (w : PrimCert) : Bool :=
  (printedListAny c w).any fun y => okB oddSpecP c (oddSpecP.fill (y.1, y.2, w))

/-- The function at a case other than (2). -/
def restCaseFull : Branch → SheetCode → Bool
  | .orderOne => fun _ => true
  | .ordinaryOdd => caseOneCode
  | .ordinaryEven => fun _ => false
  | .sortedOdd => fun c => sortedCaseAt c (caseFourList c)
  | .sortedEven => fun c => sortedCaseAt c (caseThreeAt c)

end PrintedCases

open SymPlGH.Paper.PrintedCases in
/-- **The function of Theorem 45.2**, defined by the case of the matrix: (0) `true`; (1) some valid shape of size at
most the bound of Theorem 43.9 (at the period `2 n_tor(b)`) has, completed, a true sentence; (2) some matrix of the
list of Lemma 45.1(c) passes its check and the function is `true` at its code; (3) some candidate passes its check and
either its reduced matrix has order `n = 1` or some shape of the list of Theorem 42.2 that is valid with this
candidate as its candidate data has a true sentence; (4) some candidate passes its check and either its reduced
matrix has order `n = 1` or some shape of the list of Theorem 44.4 for this candidate has, completed, a true
sentence. -/
def printedDisjunctionFull (c : SheetCode) : Bool :=
  bif isEvenB c then (relCands c).any (fun p => relB c p.1 p.2 && restCaseFull (branchOf p.1) p.1)
  else restCaseFull (branchOf c) c

open SymPlGH.Paper.PrintedCases

theorem printedDisjunctionFull_of_ne_even {c : SheetCode} (h : branchOf c ≠ .ordinaryEven) :
    printedDisjunctionFull c = restCaseFull (branchOf c) c := by
  have he : isEvenB c = false := by simpa [isEvenB] using h
  simp only [printedDisjunctionFull, he, Bool.cond_false]

/-- **The case (0).** -/
theorem printedDisjunctionFull_orderOne {c : SheetCode} (h : branchOf c = .orderOne) :
    printedDisjunctionFull c = true := by
  rw [printedDisjunctionFull_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (1)**: some valid shape of size at most the bound `pairNormAtIdx paperIdx (paperPrm c)` of
Theorem 43.9 has, completed, a true sentence. -/
theorem printedDisjunctionFull_ordinaryOdd {c : SheetCode} (h : branchOf c = .ordinaryOdd) :
    printedDisjunctionFull c = (tyEnum oddMomentSpecCode.cert (pairNormAtIdx paperIdx (paperPrm c))).any
      fun x => okB oddMomentSpecCode c (oddMomentSpecCode.fill x) := by
  rw [printedDisjunctionFull_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (2)**: some matrix of the list of Lemma 45.1(c) passes its check and the function is `true` at its
code. -/
theorem printedDisjunctionFull_ordinaryEven {c : SheetCode} (h : branchOf c = .ordinaryEven) :
    printedDisjunctionFull c = (relCands c).any fun p => relB c p.1 p.2 && printedDisjunctionFull p.1 := by
  have he : isEvenB c = true := by simpa [isEvenB] using h
  simp only [printedDisjunctionFull, he, Bool.cond_true]
  congr 1
  funext p
  cases hr : relB c p.1 p.2
  · rfl
  · have ho : p.1.ordinary = false := by
      simp only [relB, Bool.and_eq_true, Bool.not_eq_true'] at hr
      exact hr.1.1.1.1.1
    have hne := branchOf_ne_even_of_sorted ho
    have he' : isEvenB p.1 = false := by simpa [isEvenB] using hne
    simp only [Bool.true_and, he', Bool.cond_false]

attribute [local instance] AtCandidate.primCertDecEq

/-- **The case (3)**: some candidate passes its check and either its reduced matrix has order `n = 1`, or some shape
of the list of Theorem 42.2 that is valid with this candidate as its candidate data has a true sentence. -/
theorem printedDisjunctionFull_sortedEven {c : SheetCode} (h : branchOf c = .sortedEven) :
    printedDisjunctionFull c = (primCands c).any fun w => primaryCertFull c w &&
      (decide (w.n = 1) || (evenListPrinted c).any fun x =>
        decide (evenCand x = w) && okB (evenSpecQ 0) c ((evenSpecQ 0).fill x)) := by
  rw [printedDisjunctionFull_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (4)**: some candidate passes its check and either its reduced matrix has order `n = 1`, or some shape
of the list of Theorem 44.4 for this candidate has, completed, a true sentence formed with this candidate. -/
theorem printedDisjunctionFull_sortedOdd {c : SheetCode} (h : branchOf c = .sortedOdd) :
    printedDisjunctionFull c = (primCands c).any fun w => primaryCertFull c w &&
      (decide (w.n = 1) || (printedListAny c w).any fun y => okB oddSpecP c (oddSpecP.fill (y.1, y.2, w))) := by
  rw [printedDisjunctionFull_of_ne_even (by rw [h]; decide), h]
  rfl

/-! ### Correct -/

namespace PrintedCases

theorem caseOneCode_iff {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = .ordinaryOdd) (hd : Denotes c S)
    (hS : S.IsSheet) : caseOneCode c = true ↔ S.FRT := by
  constructor
  · intro h
    obtain ⟨L, x, hent, hv, hh⟩ := exists_of_certsOK hd h
    exact oddMomentSpecCode_soundB c S x L hb hd hS hent hv hh
  · exact fun hf => certsOK_of_complete (fun _ => oddMomentSpecCode) oddMomentSpecCode_completeB hb hd hS hf

/-- **The case (4) decides finite type.** -/
theorem caseFourList_iff {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = .sortedOdd) (hd : Denotes c S)
    (hS : S.IsSheet) : sortedCaseAt c (caseFourList c) = true ↔ S.FRT := by
  have hsort : isSortedB c = true := sorted_of_branch (.inl hb)
  constructor
  · intro h
    obtain ⟨w, -, hw⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at hw
    rcases hw.2 with hn | h4
    · obtain ⟨l, r, F, B, rfl⟩ := sorted_of_sortedB hd hsort
      obtain ⟨P, hm⟩ := primaryCertFull_matches hd hS hw.1
      exact frt_of_primaryData_order_one hS P (hm.2.2.1.trans hn)
    · obtain ⟨y, -, hyo⟩ := List.any_eq_true.1 h4
      obtain ⟨L, hent, hdec⟩ := hd.described
      simp only [okB, Bool.and_eq_true] at hyo
      exact sortedOddSpec_soundBP c S (oddSpecP.fill (y.1, y.2, w)) L hb hd hS
        (primaryCertFull_soundC c S w hd hS hsort hw.1) hent hyo.1 ((hdec _).1 hyo.2)
  · intro hf
    obtain ⟨w, hw⟩ := SymPlGH.Evaluation.Odd.Record.exists_candidateData c S hb hd hS hf
    have hm := hw.mem
    obtain ⟨L, hL, hdec⟩ := hd.described
    obtain ⟨y, hy, -, hv, hh, -⟩ := theorem_44_4Any c S L hb hd hS hf hL w hw.any
    refine List.any_eq_true.2 ⟨w, hm.1, ?_⟩
    rw [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨hm.2.1, Or.inr (List.any_eq_true.2 ⟨y, hy, ?_⟩)⟩
    rw [okB, hv, Bool.true_and]
    exact (hdec _).2 hh

theorem restCaseFull_iff {c : SheetCode} {S : EdgeProblem} (hne : branchOf c ≠ .ordinaryEven) (hd : Denotes c S)
    (hS : S.IsSheet) : restCaseFull (branchOf c) c = true ↔ S.FRT := by
  rcases hb : branchOf c with _ | _ | _ | _ | _
  · simp only [restCaseFull, true_iff]
    exact frt_of_orderOneB hd hS (branchOf_eq_orderOne.1 hb)
  · exact caseOneCode_iff hb hd hS
  · exact absurd hb hne
  · exact caseFourList_iff hb hd hS
  · change sortedCaseAt c (caseThreeAt c) = true ↔ S.FRT
    rw [sortedCaseAt_caseThreeAt]
    exact caseThree_iff hb hd hS

end PrintedCases

/-- **The function of Theorem 45.2 decides finite type**: at every code of a sheet its value is `true` exactly when
the sheet has finite type. -/
theorem printedDisjunctionFull_correct (c : SheetCode) (S : EdgeProblem) (hd : Denotes c S) (hS : S.IsSheet) :
    printedDisjunctionFull c = true ↔ S.FRT := by
  by_cases hb : branchOf c = .ordinaryEven
  · have rs := relB_relSound allEvenSortedReverse
    rw [printedDisjunctionFull_ordinaryEven hb]
    constructor
    · intro h
      obtain ⟨p, -, hp⟩ := List.any_eq_true.1 h
      rw [Bool.and_eq_true] at hp
      obtain ⟨ho, S', hd', hS', himp⟩ := rs c p.1 p.2 S hb hd hS hp.1
      have hne := branchOf_ne_even_of_sorted ho
      rw [printedDisjunctionFull_of_ne_even hne] at hp
      exact himp ((restCaseFull_iff hne hd' hS').1 hp.2)
    · intro hf
      obtain ⟨p, hp, hr, ho, S', hd', hS', hf'⟩ := relCands_complete c S hb hd hS hf
      refine List.any_eq_true.2 ⟨p, hp, ?_⟩
      have hne := branchOf_ne_even_of_sorted ho
      rw [hr, Bool.true_and, printedDisjunctionFull_of_ne_even hne]
      exact (restCaseFull_iff hne hd' hS').2 hf'
  · rw [printedDisjunctionFull_of_ne_even hb]
    exact restCaseFull_iff hb hd hS

/-! ### Computable -/

namespace PrintedCases

theorem okB_oddSpecP_fill_computable :
    Computable₂ fun (c : SheetCode) (x : Shape × GPart × PrimCert) => okB oddSpecP c (oddSpecP.fill x) := by
  have h1 := okB_computable oddSpecP
  have h2 := oddSpecP.fill_computable
  have h : @Computable (SheetCode × (Shape × GPart × PrimCert)) Bool
      (@Primcodable.prod _ _ _ gCertT.primcodable) _ fun p => okB oddSpecP p.1 (oddSpecP.fill p.2) :=
    h1.comp Computable.fst (h2.comp Computable.snd)
  rw [gCertT_primcodable] at h
  exact h

theorem caseFourList_computable : Computable₂ caseFourList := by
  have hp : Computable₂ fun (p : SheetCode × PrimCert) (y : Shape × GPart) =>
      okB oddSpecP p.1 (oddSpecP.fill (y.1, y.2, p.2)) :=
    (okB_oddSpecP_fill_computable.comp (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp Computable.snd) (Computable.pair (Computable.snd.comp Computable.snd)
        (Computable.snd.comp Computable.fst)))).to₂
  exact (SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any theorem_44_4_full.1 hp).to₂

theorem restCaseFull_computable : ∀ b, Computable (restCaseFull b)
  | .orderOne => Computable.const true
  | .ordinaryOdd => certsOK_computable _
  | .ordinaryEven => Computable.const false
  | .sortedOdd => sortedCaseAt_computable caseFourList_computable
  | .sortedEven => sortedCaseAt_computable caseThreeAt_computable

theorem restBranchFull_computable : Computable fun c => restCaseFull (branchOf c) c :=
  branch_cases_computable restCaseFull restCaseFull_computable branchOf branchOf_computable

end PrintedCases

/-- **The function of Theorem 45.2 is computable.** -/
theorem printedDisjunctionFull_computable : Computable printedDisjunctionFull := by
  have ht := restBranchFull_computable
  have hany : Computable fun c => (relCands c).any
      (fun p => relB c p.1 p.2 && restCaseFull (branchOf p.1) p.1) :=
    SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any relCands_computable
      (Primrec.and.to_comp.comp (relB_computable.comp (Computable.pair Computable.fst
        (Computable.pair (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))))
        (ht.comp (Computable.fst.comp Computable.snd))).to₂
  exact Computable.cond isEvenB_computable hany ht

/-- **Theorem 45.2 (the finite disjunction), for the function as printed.** The function `printedDisjunctionFull` of
the code is defined by the case of the matrix: (0) `true`; (1) `true` iff some valid shape of a certificate of
Section 43, of size at most the bound of Theorem 43.9 (`pairNormAtIdx paperIdx (paperPrm c)`, the function of
`OddMomentSharp.theorem_43_9`, at the period `2 n_tor(b)`), has, completed, a true sentence; (2) `true` iff some
matrix of the list of Lemma 45.1(c) passes its check and the function is `true` at its code; (3) `true` iff some
candidate of Lemma 45.1(b) passes its check and either its reduced matrix has order `n = 1`, or some shape of the
list of Theorem 42.2 that is valid with this candidate as its candidate data has a true sentence; (4) `true` iff
some candidate passes its check and either its reduced matrix has order `n = 1`, or some shape of the list of
Theorem 44.4 for this candidate (`printedListAny c w`) has, completed, a true sentence formed with this candidate.
This function is computable, and at the code of every sheet its value is `true` if and only if the sheet has finite
type. -/
theorem theorem_45_2_printed_full :
    -- the cases (0) to (4)
    (∀ c, branchOf c = .orderOne → printedDisjunctionFull c = true) ∧
    (∀ c, branchOf c = .ordinaryOdd → printedDisjunctionFull c =
      (tyEnum oddMomentSpecCode.cert (pairNormAtIdx paperIdx (paperPrm c))).any
        fun x => okB oddMomentSpecCode c (oddMomentSpecCode.fill x)) ∧
    (∀ c, branchOf c = .ordinaryEven → printedDisjunctionFull c =
      (relCands c).any fun p => relB c p.1 p.2 && printedDisjunctionFull p.1) ∧
    (∀ c, branchOf c = .sortedEven → printedDisjunctionFull c = (primCands c).any fun w => primaryCertFull c w &&
      (decide (w.n = 1) || (evenListPrinted c).any fun x =>
        decide (evenCand x = w) && okB (evenSpecQ 0) c ((evenSpecQ 0).fill x))) ∧
    (∀ c, branchOf c = .sortedOdd → printedDisjunctionFull c = (primCands c).any fun w => primaryCertFull c w &&
      (decide (w.n = 1) || (printedListAny c w).any fun y => okB oddSpecP c (oddSpecP.fill (y.1, y.2, w)))) ∧
    -- computable, and `true` exactly at finite type
    Computable printedDisjunctionFull ∧
    (∀ (c : SheetCode) (S : EdgeProblem), Denotes c S → S.IsSheet → (printedDisjunctionFull c = true ↔ S.FRT)) :=
  ⟨fun _ h => printedDisjunctionFull_orderOne h, fun _ h => printedDisjunctionFull_ordinaryOdd h,
    fun _ h => printedDisjunctionFull_ordinaryEven h, fun _ h => printedDisjunctionFull_sortedEven h,
    fun _ h => printedDisjunctionFull_sortedOdd h, printedDisjunctionFull_computable, printedDisjunctionFull_correct⟩

/-- **Theorem 45.2 (the finite disjunction).** The printed statement: `theorem_45_2_printed_full`. -/
alias theorem_45_2_printed := theorem_45_2_printed_full

/-- At the code of every sheet the function as printed has the value of `printedDisjunction`. -/
theorem printedDisjunctionFull_eq (c : SheetCode) (S : EdgeProblem) (hd : Denotes c S) (hS : S.IsSheet) :
    printedDisjunctionFull c = printedDisjunction c := by
  rw [Bool.eq_iff_iff, printedDisjunctionFull_correct c S hd hS, printedDisjunction_correct c S hd hS]

end SymPlGH.Paper
