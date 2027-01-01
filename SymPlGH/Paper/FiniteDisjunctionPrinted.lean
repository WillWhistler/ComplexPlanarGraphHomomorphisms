module

public import SymPlGH.Paper.FiniteDisjunction
public import SymPlGH.Paper.OddMomentSharp.E.Theorem
public import SymPlGH.Paper.PlainLengths.PaperTheorem
public import SymPlGH.Paper.SharpCertificate.Final
public import SymPlGH.Paper.SharpCounts.Final

/-!
# The finite disjunction with the lists of Theorems 43.9, 42.2 and 44.4

Theorem 45.2 with the function defined by its five cases at the printed lists:

* (0) `true`;
* (1) some valid shape of a certificate of Section 43, of size at most the bound `ordSizePow` of Theorem 43.9, has,
  completed, a true sentence (`caseOne`: the shapes of the ordinary rows at the least period, `oddMomentSpec`);
* (2) some matrix of the list of Lemma 45.1(c) passes its check and the function is `true` at its code;
* (3) some candidate of Lemma 45.1(b) passes its check and, for it, the reduced matrix has order `n = 1` or some
  valid shape of the list of Theorem 42.2 has a true sentence (`caseThree`: the list `evenListItemised` of
  the parts within the bound of Theorem 42.2 with its itemised bounds at the candidates, `evenListItemised_covered`);
* (4) the same with the shapes of Theorem 44.4 of size at most its bound, completed (`caseFour`: the specification
  `sortedOddSpec` of `sortedOdd_soundComplete`).

The function is `printedDisjunction`; its clauses hold by definition at every code
(`printedDisjunction_orderOne`, `_ordinaryOdd`, `_ordinaryEven`, `_sortedEven`, `_sortedOdd`). It is computable
(`printedDisjunction_computable`), and at the code of every sheet its value is `true` exactly at finite type
(`printedDisjunction_correct`); `theorem_45_2_printed` states these together.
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

namespace FiniteDisjunctionPrinted

/-! ### The lists -/

/-- Some certificate of the list `xs c`, completed, is valid for the code and has a true sentence. -/
def listOK (sp : BoundedSpec) (xs : SheetCode → List sp.cert.denote) (c : SheetCode) : Bool :=
  (xs c).any fun x => okB sp c (sp.fill x)

theorem listOK_computable (sp : BoundedSpec) {xs : SheetCode → List sp.cert.denote} (hx : Computable xs) :
    Computable (listOK sp xs) :=
  SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any hx
    (((okB_computable sp).comp Computable.fst (sp.fill_computable.comp Computable.snd)).to₂)

/-- A success of `listOK` gives a valid certificate with a true sentence at the described numbers. -/
theorem exists_of_listOK {sp : BoundedSpec} {xs : SheetCode → List sp.cert.denote} {c : SheetCode}
    {S : EdgeProblem} (hd : Denotes c S) (h : listOK sp xs c = true) :
    ∃ (L : List ℝ) (x : sp.cert.denote), Described c S L ∧ sp.valid c x = true ∧ (sp.sent c x).Holds (envOf L) := by
  obtain ⟨L, hent, hdec⟩ := hd.described
  obtain ⟨x, -, hs⟩ := List.any_eq_true.1 h
  simp only [okB, Bool.and_eq_true] at hs
  exact ⟨L, sp.fill x, hent, hs.1, (hdec _).1 hs.2⟩

/-- A listed certificate that completes to a valid one with a true sentence makes `listOK` true. -/
theorem listOK_of_covered {sp : BoundedSpec} {xs : SheetCode → List sp.cert.denote} {c : SheetCode}
    {S : EdgeProblem} (hd : Denotes c S)
    (h : ∀ L : List ℝ, Described c S L →
      ∃ x ∈ xs c, sp.valid c (sp.fill x) = true ∧ (sp.sent c (sp.fill x)).Holds (envOf L)) :
    listOK sp xs c = true := by
  obtain ⟨L, hent, hdec⟩ := hd.described
  obtain ⟨x, hx, hv, hh⟩ := h L hent
  refine List.any_eq_true.2 ⟨x, hx, ?_⟩
  rw [okB, hv, Bool.true_and]
  exact (hdec _).2 hh

/-- **The specification of Theorem 44.4**: the sorted odd branch at the integers `oddIntsP` and the size bound of the
lengths `paperLengthsP` of Steps 4 and 5 of its proof. -/
def sortedOddSpec : BoundedSpec :=
  oddGSpec oddMoreW oddMoreW_computable
    (oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
      fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c))
    (oddCSizeP_computable paperLengthsP_valid paperLengthsP_memValid
      (oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
      (reqLenP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
      (oddGBP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid))

theorem sortedOddSpec_soundBP : BranchSoundBP (fun _ => sortedOddSpec) .sortedOdd :=
  SymPlGH.Paper.PlainLengths.sortedOdd_soundComplete.1

theorem sortedOddSpec_completeB : BranchCompleteB (fun _ => sortedOddSpec) .sortedOdd :=
  SymPlGH.Paper.PlainLengths.sortedOdd_soundComplete.2

/-- **The list of Theorem 42.2**: the certificates of all parts of code at most the bound `evenBoundSharp c` of
Theorem 42.2 with the itemised bounds of Theorem 42.2, at every candidate of Lemma 45.1(b). -/
def evenListPrinted : SheetCode → List (evenSpecQ 0).cert.denote := evenListItemised

theorem evenListPrinted_computable : Computable evenListPrinted := evenListItemised_computable

/-- **Every certificate of the list of Theorem 42.2 has the itemised bounds.** -/
theorem evenListPrinted_itemised (c : SheetCode) {x : (evenSpecQ 0).cert.denote} (hx : x ∈ evenListPrinted c) :
    ∃ (D : EvenParts) (w : PrimCert), x = shapeCert c D w ∧ Itemised D w :=
  evenListItemised_itemised c hx

/-- **Theorem 42.2 for the list**: at a code of the case (3) denoting a sheet of finite type, some certificate of
the list is valid and has a true sentence. -/
theorem evenListPrinted_covered (c : SheetCode) (S : EdgeProblem) (L : List ℝ) (hb : branchOf c = .sortedEven)
    (hd : Denotes c S) (hS : S.IsSheet) (hf : S.FRT) (hl : Described c S L) :
    ∃ x ∈ evenListPrinted c, (evenSpecQ 0).valid c ((evenSpecQ 0).fill x) = true ∧
      ((evenSpecQ 0).sent c ((evenSpecQ 0).fill x)).Holds (envOf L) :=
  evenListItemised_covered c S L hb hd hS hf hl

theorem evenSpec_soundBP : BranchSoundBP (fun _ => evenSpecQ 0) .sortedEven :=
  evenSpecQ_soundBP (κ := 0) (fun _ => evenSpecQ 0) rfl SymPlGH.Decision.Even.Open.evenMovesAt_moreQ

/-! ### The cases -/

/-- **The case (1)**: some valid shape of size at most the bound of Theorem 43.9 has, completed, a true sentence. -/
def caseOne (c : SheetCode) : Bool := certsOK oddMomentSpec c

/-- **The shapes of the case (3)**: some valid shape of the list of Theorem 42.2 has a true sentence. -/
def caseThree (c : SheetCode) : Bool := listOK (evenSpecQ 0) evenListPrinted c

/-- **The shapes of the case (4)**: some valid shape of size at most the bound of Theorem 44.4 has, completed, a
true sentence. -/
def caseFour (c : SheetCode) : Bool := certsOK sortedOddSpec c

/-- **The cases (3) and (4)**: some candidate of Lemma 45.1(b) passes its check and, for it, the reduced matrix has
order `n = 1` or the shapes `ok` pass. -/
def sortedCase (c : SheetCode) (ok : Bool) : Bool :=
  (primCands c).any fun w => primaryCertFull c w && (decide (w.n = 1) || ok)

/-- The function at a case other than (2). -/
def restCase : Branch → SheetCode → Bool
  | .orderOne => fun _ => true
  | .ordinaryOdd => caseOne
  | .ordinaryEven => fun _ => false
  | .sortedOdd => fun c => sortedCase c (caseFour c)
  | .sortedEven => fun c => sortedCase c (caseThree c)

end FiniteDisjunctionPrinted

open SymPlGH.Paper.FiniteDisjunctionPrinted in
/-- **The function of Theorem 45.2**, defined by the case of the matrix: (0) `true`; (1) some valid shape of size at
most the bound of Theorem 43.9 has, completed, a true sentence; (2) some matrix of the list of Lemma 45.1(c) passes
its check and the function is `true` at its code; (3) some candidate passes its check and, for it, the reduced matrix
has order `n = 1` or some valid shape of the list of Theorem 42.2 has a true sentence; (4) the same with the shapes
of Theorem 44.4, completed. -/
def printedDisjunction (c : SheetCode) : Bool :=
  bif isEvenB c then (relCands c).any (fun p => relB c p.1 p.2 && restCase (branchOf p.1) p.1)
  else restCase (branchOf c) c

open SymPlGH.Paper.FiniteDisjunctionPrinted

theorem printedDisjunction_of_ne_even {c : SheetCode} (h : branchOf c ≠ .ordinaryEven) :
    printedDisjunction c = restCase (branchOf c) c := by
  have he : isEvenB c = false := by simpa [isEvenB] using h
  simp only [printedDisjunction, he, Bool.cond_false]

/-- **The case (0).** -/
theorem printedDisjunction_orderOne {c : SheetCode} (h : branchOf c = .orderOne) :
    printedDisjunction c = true := by
  rw [printedDisjunction_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (1)**: some valid shape of size at most the bound `ordSizePow c` of Theorem 43.9 has, completed, a
true sentence. -/
theorem printedDisjunction_ordinaryOdd {c : SheetCode} (h : branchOf c = .ordinaryOdd) :
    printedDisjunction c =
      (tyEnum oddMomentSpec.cert (ordSizePow c)).any fun x => okB oddMomentSpec c (oddMomentSpec.fill x) := by
  rw [printedDisjunction_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (2)**: some matrix of the list of Lemma 45.1(c) passes its check and the function is `true` at its
code. -/
theorem printedDisjunction_ordinaryEven {c : SheetCode} (h : branchOf c = .ordinaryEven) :
    printedDisjunction c = (relCands c).any fun p => relB c p.1 p.2 && printedDisjunction p.1 := by
  have he : isEvenB c = true := by simpa [isEvenB] using h
  simp only [printedDisjunction, he, Bool.cond_true]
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

/-- **The case (3)**: some candidate passes its check and, for it, the reduced matrix has order `n = 1` or some valid
shape of the list of Theorem 42.2 has a true sentence. -/
theorem printedDisjunction_sortedEven {c : SheetCode} (h : branchOf c = .sortedEven) :
    printedDisjunction c = (primCands c).any fun w => primaryCertFull c w &&
      (decide (w.n = 1) || (evenListItemised c).any fun x => okB (evenSpecQ 0) c ((evenSpecQ 0).fill x)) := by
  rw [printedDisjunction_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (4)**: some candidate passes its check and, for it, the reduced matrix has order `n = 1` or some valid
shape of size at most the bound of Theorem 44.4 has, completed, a true sentence. -/
theorem printedDisjunction_sortedOdd {c : SheetCode} (h : branchOf c = .sortedOdd) :
    printedDisjunction c = (primCands c).any fun w => primaryCertFull c w &&
      (decide (w.n = 1) || (tyEnum sortedOddSpec.cert (sortedOddSpec.size c)).any
        fun x => okB sortedOddSpec c (sortedOddSpec.fill x)) := by
  rw [printedDisjunction_of_ne_even (by rw [h]; decide), h]
  rfl

/-! ### Computable -/

namespace FiniteDisjunctionPrinted

theorem primCertN_primrec : Primrec PrimCert.n :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).of_eq fun _ => rfl

theorem sortedCase_computable {ok : SheetCode → Bool} (hok : Computable ok) :
    Computable fun c => sortedCase c (ok c) := by
  have hn : Computable fun w : PrimCert => decide (w.n = 1) :=
    (Primrec.eq.decide.comp primCertN_primrec (Primrec.const 1)).to_comp
  have hp : Computable₂ fun (c : SheetCode) (w : PrimCert) => primaryCertFull c w && (decide (w.n = 1) || ok c) :=
    (Primrec.and.to_comp.comp primaryCertFull_computable
      (Primrec.or.to_comp.comp (hn.comp Computable.snd) (hok.comp Computable.fst))).to₂
  exact SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any primCands_computable hp

theorem restCase_computable : ∀ b, Computable (restCase b)
  | .orderOne => Computable.const true
  | .ordinaryOdd => certsOK_computable _
  | .ordinaryEven => Computable.const false
  | .sortedOdd => sortedCase_computable (certsOK_computable _)
  | .sortedEven => sortedCase_computable (listOK_computable _ evenListPrinted_computable)

theorem restBranch_computable : Computable fun c => restCase (branchOf c) c :=
  branch_cases_computable restCase restCase_computable branchOf branchOf_computable

end FiniteDisjunctionPrinted

/-- **The function of Theorem 45.2 is computable.** -/
theorem printedDisjunction_computable : Computable printedDisjunction := by
  have ht := restBranch_computable
  have hany : Computable fun c => (relCands c).any
      (fun p => relB c p.1 p.2 && restCase (branchOf p.1) p.1) :=
    SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any relCands_computable
      (Primrec.and.to_comp.comp (relB_computable.comp (Computable.pair Computable.fst
        (Computable.pair (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))))
        (ht.comp (Computable.fst.comp Computable.snd))).to₂
  exact Computable.cond isEvenB_computable hany ht

/-! ### Correct -/

namespace FiniteDisjunctionPrinted

/-- A sorted sheet code denotes a sorted problem. -/
theorem sorted_of_sortedB {c : SheetCode} {S : EdgeProblem} (hd : Denotes c S) (hs : isSortedB c = true) :
    ∃ (l r : ℕ) (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K), S = .sorted F B := by
  cases S with
  | ordinary Q =>
    exfalso
    have h1 := hd.1
    have h2 := ordinary_false_of_isSortedB hs
    simp [EdgeProblem.isOrdinary] at h1
    rw [h1] at h2
    exact Bool.noConfusion h2
  | sorted F B => exact ⟨_, _, F, B, rfl⟩

/-- **The cases (3) and (4) decide finite type**, from soundness given candidate data and completeness of the
shapes `ok`. -/
theorem sortedCase_iff {b : Branch} (hbs : b = .sortedOdd ∨ b = .sortedEven) {ok : SheetCode → Bool}
    (hsound : ∀ (c : SheetCode) (S : EdgeProblem), branchOf c = b → Denotes c S → S.IsSheet → PrimaryDataOf S →
      ok c = true → S.FRT)
    (hcomp : ∀ (c : SheetCode) (S : EdgeProblem), branchOf c = b → Denotes c S → S.IsSheet → S.FRT → ok c = true)
    {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = b) (hd : Denotes c S) (hS : S.IsSheet) :
    sortedCase c (ok c) = true ↔ S.FRT := by
  have hsort : isSortedB c = true := sorted_of_branch (hb ▸ hbs)
  constructor
  · intro h
    obtain ⟨w, -, hw⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at hw
    rcases hw.2 with hn | hok
    · obtain ⟨l, r, F, B, rfl⟩ := sorted_of_sortedB hd hsort
      obtain ⟨P, hm⟩ := primaryCertFull_matches hd hS hw.1
      exact frt_of_primaryData_order_one hS P (hm.2.2.1.trans hn)
    · exact hsound c S hb hd hS (primaryCertFull_soundC c S w hd hS hsort hw.1) hok
  · intro hf
    obtain ⟨w, hw, hpw⟩ := primaryCertFull_completeB c S hd hS hf hsort
    refine List.any_eq_true.2 ⟨w, hw, ?_⟩
    rw [hpw, hcomp c S hb hd hS hf, Bool.or_true, Bool.and_true]

theorem caseFour_iff {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = .sortedOdd) (hd : Denotes c S)
    (hS : S.IsSheet) : sortedCase c (caseFour c) = true ↔ S.FRT :=
  sortedCase_iff (ok := caseFour) (.inl rfl)
    (fun c S hb hd hS hP h => by
      obtain ⟨L, x, hent, hv, hh⟩ := exists_of_certsOK hd h
      exact sortedOddSpec_soundBP c S x L hb hd hS hP hent hv hh)
    (fun c S hb hd hS hf => certsOK_of_complete (fun _ => sortedOddSpec) sortedOddSpec_completeB hb hd hS hf)
    hb hd hS

theorem caseThree_iff {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = .sortedEven) (hd : Denotes c S)
    (hS : S.IsSheet) : sortedCase c (caseThree c) = true ↔ S.FRT :=
  sortedCase_iff (ok := caseThree) (.inr rfl)
    (fun c S hb hd hS hP h => by
      obtain ⟨L, x, hent, hv, hh⟩ := exists_of_listOK hd h
      exact evenSpec_soundBP c S x L hb hd hS hP hent hv hh)
    (fun c S hb hd hS hf => listOK_of_covered hd fun L hl => evenListPrinted_covered c S L hb hd hS hf hl)
    hb hd hS

theorem caseOne_iff {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = .ordinaryOdd) (hd : Denotes c S)
    (hS : S.IsSheet) : caseOne c = true ↔ S.FRT := by
  constructor
  · intro h
    obtain ⟨L, x, hent, hv, hh⟩ := exists_of_certsOK hd h
    exact oddMoment_branchSoundB c S x L hb hd hS hent hv hh
  · exact fun hf => certsOK_of_complete (fun _ => oddMomentSpec) oddMoment_branchCompleteB hb hd hS hf

theorem restCase_iff {c : SheetCode} {S : EdgeProblem} (hne : branchOf c ≠ .ordinaryEven) (hd : Denotes c S)
    (hS : S.IsSheet) : restCase (branchOf c) c = true ↔ S.FRT := by
  rcases hb : branchOf c with _ | _ | _ | _ | _
  · simp only [restCase, true_iff]
    exact frt_of_orderOneB hd hS (branchOf_eq_orderOne.1 hb)
  · exact caseOne_iff hb hd hS
  · exact absurd hb hne
  · exact caseFour_iff hb hd hS
  · exact caseThree_iff hb hd hS

end FiniteDisjunctionPrinted

/-- **The function of Theorem 45.2 decides finite type**: at every code of a sheet its value is `true` exactly when
the sheet has finite type. -/
theorem printedDisjunction_correct (c : SheetCode) (S : EdgeProblem) (hd : Denotes c S) (hS : S.IsSheet) :
    printedDisjunction c = true ↔ S.FRT := by
  by_cases hb : branchOf c = .ordinaryEven
  · have rs := relB_relSound allEvenSortedReverse
    rw [printedDisjunction_ordinaryEven hb]
    constructor
    · intro h
      obtain ⟨p, -, hp⟩ := List.any_eq_true.1 h
      rw [Bool.and_eq_true] at hp
      obtain ⟨ho, S', hd', hS', himp⟩ := rs c p.1 p.2 S hb hd hS hp.1
      have hne := branchOf_ne_even_of_sorted ho
      rw [printedDisjunction_of_ne_even hne] at hp
      exact himp ((restCase_iff hne hd' hS').1 hp.2)
    · intro hf
      obtain ⟨p, hp, hr, ho, S', hd', hS', hf'⟩ := relCands_complete c S hb hd hS hf
      refine List.any_eq_true.2 ⟨p, hp, ?_⟩
      have hne := branchOf_ne_even_of_sorted ho
      rw [hr, Bool.true_and, printedDisjunction_of_ne_even hne]
      exact (restCase_iff hne hd' hS').2 hf'
  · rw [printedDisjunction_of_ne_even hb]
    exact restCase_iff hb hd hS

/-- **Theorem 45.2: the finite disjunction**, with the lists of Theorems 43.9, 42.2 and 44.4. The function defined by
the cases (0) to (4) is computable, and at the code of every sheet its value is `true` if and only if the sheet has
finite type. -/
theorem theorem_45_2_printed_core : Computable printedDisjunction ∧
    (∀ (c : SheetCode) (S : EdgeProblem), Denotes c S → S.IsSheet → (printedDisjunction c = true ↔ S.FRT)) :=
  ⟨printedDisjunction_computable, printedDisjunction_correct⟩

end SymPlGH.Paper
