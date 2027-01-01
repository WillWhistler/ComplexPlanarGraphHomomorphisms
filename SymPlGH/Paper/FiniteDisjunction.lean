module

public import SymPlGH.Paper.Statement.SheetTest
public import SymPlGH.Decision.Even.CertCyc
public import SymPlGH.FiniteType.SortedCriterion
public import SymPlGH.Decision.Branch.PrimMatch

/-!
# The finite disjunction

Theorem 45.2. The function of the theorem is one closed definition, `finiteDisjunction`: the test
`boundedTest` at the specification, lists and checks of Sections 42 to 44 (the certificate lists of
the cases with certificates, the checks and candidates of Lemma 45.1, and the reduction of the
case (2) to the case (4)). It is defined by the case of the
matrix (`branchOf`), and its five clauses are the five cases of the theorem:

* (0) order one: `true` (`finiteDisjunction_orderOne`);
* (1) nonbipartite, an odd moment not zero: some listed shape has a true sentence
  (`finiteDisjunction_ordinaryOdd`);
* (2) nonbipartite, all odd moments zero: some listed matrix passes its check and the function is
  `true` at its code (`finiteDisjunction_ordinaryEven`);
* (3) bipartite, all odd moments zero: some candidate passes and some listed shape has a true
  sentence (`finiteDisjunction_sortedEven`);
* (4) bipartite, an odd moment not zero: the same with the lists of Section 44
  (`finiteDisjunction_sortedOdd`).

In the cases (3) and (4), at the code of a sheet, the value is also `true` exactly when some
candidate passes its check and, for it, the reduced matrix has order `n = 1` or some listed
certificate has, completed, a true sentence (`finiteDisjunction_sortedEven_order`,
`finiteDisjunction_sortedOdd_order`): a candidate with `n = 1` gives finite type
(`frt_of_primaryData_order_one`), since the neutral tables of its cyclic datum are on one label.

It is computable (`finiteDisjunction_computable`), and at every code of a sheet its value is `true`
exactly at finite type (`finiteDisjunction_correct`); `theorem_45_2` states these together.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision SymPlGH.Assembly
open SymPlGH.Assembly.OuterJoin SymPlGH.Decision.Bounded SymPlGH.Decision.Run
  SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert SymPlGH.Algorithm.Language

namespace FiniteDisjunction

/-- The list of certificates of the case (1). -/
theorem caseOneCovered : OrdinaryOddCovered := ordinaryOddCovered_of_completeB ordinaryRows_completeB

/-- The specification of the case (4), sound and complete with its list. -/
theorem caseFourSpecified : SortedOddSpecified :=
  sortedOddSpecified_of_completeB SymPlGH.Evaluation.Odd.Record.sortedOdd_soundComplete.1
    SymPlGH.Evaluation.Odd.Record.sortedOdd_soundComplete.2

/-- The list of the case (1). -/
def xo : SheetCode → List Prog.shapeT.denote := Classical.choose caseOneCovered

/-- The specification of the case (4). -/
def so : BoundedSpec := Classical.choose caseFourSpecified

/-- The list of the case (4). -/
def xso : SheetCode → List so.cert.denote := Classical.choose (Classical.choose_spec caseFourSpecified)

/-- The list of the case (3). -/
def xe : SheetCode → List (evenSpecQ 0).cert.denote :=
  Classical.choose SymPlGH.Decision.Even.Exist.sortedEvenCovered

theorem xo_computable : Computable xo := (Classical.choose_spec caseOneCovered).1

theorem xso_computable : Computable xso :=
  (Classical.choose_spec (Classical.choose_spec caseFourSpecified)).1

theorem xe_computable : Computable xe :=
  (Classical.choose_spec SymPlGH.Decision.Even.Exist.sortedEvenCovered).1

theorem lists_computable : ∀ b, Computable (joinLists so xo xso xe b) :=
  joinLists_computable xo_computable xso_computable xe_computable

/-- **The specification of the finite disjunction**: per case, the certificates with their
completion, validity and sentence, and the bound of the listed certificates. -/
def spec : Branch → BoundedSpec := resize (seedSpec so) (joinLists so xo xso xe) lists_computable

end FiniteDisjunction

open SymPlGH.Paper.FiniteDisjunction in
/-- **The function of Theorem 45.2**, defined by the case of the matrix: at order one `true`; in
the case (1) some listed certificate has, completed, a true sentence; in the case (2) some listed
matrix of the case (4) passes its check and the function is `true` at its code; in the cases (3)
and (4) some candidate passes its check and some listed certificate has, completed, a true
sentence. -/
def finiteDisjunction (c : SheetCode) : Bool :=
  boundedTest spec primaryCertFull primCands relCands c

namespace FiniteDisjunction

theorem finiteDisjunction_of_ne_even {c : SheetCode} (h : branchOf c ≠ .ordinaryEven) :
    finiteDisjunction c = restB spec primaryCertFull primCands (branchOf c) c := by
  have he : isEvenB c = false := by simpa [isEvenB] using h
  simp only [finiteDisjunction, boundedTest, he, Bool.cond_false, testRest]

end FiniteDisjunction

open SymPlGH.Paper.FiniteDisjunction

/-- **The case (0).** -/
theorem finiteDisjunction_orderOne {c : SheetCode} (h : branchOf c = .orderOne) :
    finiteDisjunction c = true := by
  rw [finiteDisjunction_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (1).** -/
theorem finiteDisjunction_ordinaryOdd {c : SheetCode} (h : branchOf c = .ordinaryOdd) :
    finiteDisjunction c = certsOK (spec .ordinaryOdd) c := by
  rw [finiteDisjunction_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (3).** -/
theorem finiteDisjunction_sortedEven {c : SheetCode} (h : branchOf c = .sortedEven) :
    finiteDisjunction c =
      ((primCands c).any (primaryCertFull c) && certsOK (spec .sortedEven) c) := by
  rw [finiteDisjunction_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (4).** -/
theorem finiteDisjunction_sortedOdd {c : SheetCode} (h : branchOf c = .sortedOdd) :
    finiteDisjunction c =
      ((primCands c).any (primaryCertFull c) && certsOK (spec .sortedOdd) c) := by
  rw [finiteDisjunction_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (2)**: some listed code passes the check of the reduction and the function is `true`
at it. The listed codes that pass are of the bipartite kind, so the recursion has depth one. -/
theorem finiteDisjunction_ordinaryEven {c : SheetCode} (h : branchOf c = .ordinaryEven) :
    finiteDisjunction c = (relCands c).any fun p => relB c p.1 p.2 && finiteDisjunction p.1 := by
  have he : isEvenB c = true := by simpa [isEvenB] using h
  simp only [finiteDisjunction, boundedTest, he, Bool.cond_true]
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

/-- **The function of Theorem 45.2 is computable.** -/
theorem finiteDisjunction_computable : Computable finiteDisjunction :=
  boundedTest_computable _ _ _ _ primaryCertFull_computable primCands_computable relCands_computable

/-- **The function of Theorem 45.2 decides finite type**: at every code of a sheet its value is
`true` exactly when the sheet has finite type. -/
theorem finiteDisjunction_correct (c : SheetCode) (S : EdgeProblem) (hd : Denotes c S)
    (hS : S.IsSheet) : finiteDisjunction c = true ↔ S.FRT := by
  have co := Classical.choose_spec caseOneCovered
  have hso := Classical.choose_spec (Classical.choose_spec caseFourSpecified)
  have ce := Classical.choose_spec SymPlGH.Decision.Even.Exist.sortedEvenCovered
  have h2 : BranchSoundB (seedSpec so) .ordinaryOdd :=
    branchSoundB_of (size := fun _ => 0) (hsize := Computable.const 0) rfl
      (ordOdd_branchSound_more (fun _ => ordinaryRows) rfl)
  have h3' : BranchSoundBP (seedSpec so) .sortedOdd := hso.2.1
  have h4 := evenSpecQ_soundBP (κ := 0) (seedSpec so) rfl
    SymPlGH.Decision.Even.Open.evenMovesAt_moreQ
  have c2 : Covered (seedSpec so) (joinLists so xo xso xe) .ordinaryOdd := co.2
  have c3' : Covered (seedSpec so) (joinLists so xo xso xe) .sortedOdd := hso.2.2
  have c4 : Covered (seedSpec so) (joinLists so xo xso xe) .sortedEven := ce.2
  exact boundedTest_correct (resize_soundB _ _ lists_computable h2)
    (resize_soundBP _ _ lists_computable h3') (resize_soundBP _ _ lists_computable h4)
    (resize_completeB _ _ lists_computable c2) (resize_completeB _ _ lists_computable c3')
    (resize_completeB _ _ lists_computable c4)
    primaryCertFull_soundC primaryCertFull_completeB (relB_relSound allEvenSortedReverse)
    relCands_complete c S hd hS

/-! ### The clause on the order `n = 1` in the cases (3) and (4) -/

/-- **A candidate whose reduced matrix has order `1` gives finite type.** If a sorted sheet carries
the data of a passing candidate with `n = 1`, every neutral table of its cyclic datum is a table on
one label and so has torsion ratios; the decision direction of the reduction gives flat exact
tables of the sheet, and the sheet has finite type. -/
theorem frt_of_primaryData_order_one {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} (hs : (EdgeProblem.sorted F B).IsSheet)
    (P : SymPlGH.Decision.Branch.PrimaryData F B) (hn : P.n = 1) :
    (EdgeProblem.sorted F B).FRT := by
  have hl : 0 < l := SymPlGH.Assembly.PeriodicLift.rows_pos (Classical.choice hs)
  refine (EdgeProblem.frt_iff_exactFlat_sheet (.sorted F B) hl hs).2 ?_
  refine SymPlGH.Decision.Even.Cert.bridge_cycAt P hn hs fun f _ => ?_
  intro i j hi _
  have hij : i = j := Subsingleton.elim i j
  subst hij
  rw [div_self hi]
  exact IsOfFinOrder.one

/-- The sorted cases: the value is `true` exactly when some candidate passes and, for it, the reduced
matrix has order `1` or the listed certificates pass. -/
theorem finiteDisjunction_sorted_order {b : Branch} (hbs : b = .sortedEven ∨ b = .sortedOdd)
    {c : SheetCode} (hb : branchOf c = b) (S : EdgeProblem) (hd : Denotes c S) (hS : S.IsSheet) :
    finiteDisjunction c = true ↔
      ∃ w ∈ primCands c, primaryCertFull c w = true ∧ (w.n = 1 ∨ certsOK (spec b) c = true) := by
  have hval : finiteDisjunction c =
      ((primCands c).any (primaryCertFull c) && certsOK (spec b) c) := by
    rcases hbs with rfl | rfl
    · exact finiteDisjunction_sortedEven hb
    · exact finiteDisjunction_sortedOdd hb
  constructor
  · intro h
    rw [hval, Bool.and_eq_true] at h
    obtain ⟨w, hw, hp⟩ := List.any_eq_true.1 h.1
    exact ⟨w, hw, hp, .inr h.2⟩
  · rintro ⟨w, hw, hp, hn | hok⟩
    · cases S with
      | ordinary Q =>
        exfalso
        have h1 := hd.1
        have h2 := ordinary_false_of_isSortedB (sorted_of_branch (hb ▸ hbs.symm))
        simp [EdgeProblem.isOrdinary] at h1
        rw [h1] at h2
        exact Bool.noConfusion h2
      | sorted F B =>
        obtain ⟨P, hm⟩ := SymPlGH.Decision.Branch.primaryCertFull_matches hd hS hp
        exact (finiteDisjunction_correct c _ hd hS).2
          (frt_of_primaryData_order_one hS P (hm.2.2.1.trans hn))
    · rw [hval, Bool.and_eq_true]
      exact ⟨List.any_eq_true.2 ⟨w, hw, hp⟩, hok⟩

/-- **The case (3) with the clause on the order**: at the code of a sheet, the value is `true`
exactly when some candidate passes its check and, for it, the reduced matrix has order `n = 1` or
some listed certificate has, completed, a true sentence. -/
theorem finiteDisjunction_sortedEven_order {c : SheetCode} (hb : branchOf c = .sortedEven)
    (S : EdgeProblem) (hd : Denotes c S) (hS : S.IsSheet) :
    finiteDisjunction c = true ↔
      ∃ w ∈ primCands c, primaryCertFull c w = true ∧
        (w.n = 1 ∨ certsOK (spec .sortedEven) c = true) :=
  finiteDisjunction_sorted_order (.inl rfl) hb S hd hS

/-- **The case (4) with the clause on the order**: the same with the lists of Section 44. -/
theorem finiteDisjunction_sortedOdd_order {c : SheetCode} (hb : branchOf c = .sortedOdd)
    (S : EdgeProblem) (hd : Denotes c S) (hS : S.IsSheet) :
    finiteDisjunction c = true ↔
      ∃ w ∈ primCands c, primaryCertFull c w = true ∧
        (w.n = 1 ∨ certsOK (spec .sortedOdd) c = true) :=
  finiteDisjunction_sorted_order (.inr rfl) hb S hd hS

/-- **Theorem 45.2: the finite disjunction.** The function defined by the cases is computable; at
the code of every sheet its value is `true` if and only if the sheet has finite type; and in the
cases (3) and (4) its value is `true` exactly when some candidate passes its check and, for it, the
reduced matrix has order `n = 1` or some listed certificate has, completed, a true sentence. -/
theorem theorem_45_2 : Computable finiteDisjunction ∧
    (∀ (c : SheetCode) (S : EdgeProblem), Denotes c S → S.IsSheet →
      (finiteDisjunction c = true ↔ S.FRT)) ∧
    (∀ (c : SheetCode) (S : EdgeProblem), branchOf c = .sortedEven → Denotes c S → S.IsSheet →
      (finiteDisjunction c = true ↔ ∃ w ∈ primCands c, primaryCertFull c w = true ∧
        (w.n = 1 ∨ certsOK (spec .sortedEven) c = true))) ∧
    (∀ (c : SheetCode) (S : EdgeProblem), branchOf c = .sortedOdd → Denotes c S → S.IsSheet →
      (finiteDisjunction c = true ↔ ∃ w ∈ primCands c, primaryCertFull c w = true ∧
        (w.n = 1 ∨ certsOK (spec .sortedOdd) c = true))) :=
  ⟨finiteDisjunction_computable, finiteDisjunction_correct,
    fun _ S hb hd hS => finiteDisjunction_sortedEven_order hb S hd hS,
    fun _ S hb hd hS => finiteDisjunction_sortedOdd_order hb S hd hS⟩

end SymPlGH.Paper
