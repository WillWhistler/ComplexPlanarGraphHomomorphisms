module

public import SymPlGH.Paper.FiniteDisjunctionPrinted

/-!
# Theorem 45.2 with the cases (3) and (4) read at the candidate

Theorem 45.2 prints the cases (3) and (4) as: some candidate of Lemma 45.1(b) passes its check and either its reduced
matrix has order `n = 1`, or some shape of the list of Theorem 42.2 (of Theorem 44.4) that is valid with THIS
candidate as its candidate data has (completed) a true sentence, the sentence being formed with the replica of this
candidate. A certificate of these cases contains its candidate data; so the printed reading asks that the candidate
of the shape be the candidate that passes the check.

* `caseThreeAt c w`, `caseFourAt c w`: some certificate of the list whose candidate is `w` is valid and has, completed,
  a true sentence; `sortedCaseAt c ok`: some candidate `w` passes its check and `w.n = 1` or `ok w`.
* `printedDisjunctionAt`: the function of Theorem 45.2 with these readings of (3) and (4); its clauses hold by
  definition (`printedDisjunctionAt_sortedEven`, `printedDisjunctionAt_sortedOdd`, and the cases (0) to (2)).
* The two readings have the same truth value: for (3) at every code (`sortedCaseAt_caseThreeAt`), for (4) at every
  code of a sheet (`sortedCaseAt_caseFourAt_iff`; the printed reading implies the other at every code,
  `sortedCase_of_sortedCaseAt_four`). For (4) the converse uses that at finite type the certificate of Theorem 44.4
  is formed at a candidate of the list of Lemma 45.1(b) that passes its check (`sortedOdd_complete_at_candidate`).
* `printedDisjunctionAt_eq`: at the code of every sheet the two functions agree; `theorem_45_2_at_candidate`: the
  function is computable and its value is `true` exactly at finite type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile SymPlGH.Decision.Bounded
open SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal SymPlGH.Assembly
open SymPlGH.Decision.Loops.Cut (paperLengthsP paperLengthsP_valid paperLengthsP_memValid)
open SymPlGH.Decision.Compile.Bal.OddCol (oddIntsP)

/-- **Completeness of Theorem 44.4 at a candidate**: at a code of the sorted odd branch denoting a sheet of finite
type, some candidate of the list of Lemma 45.1(b) passes its check, and some certificate whose candidate data is
this candidate, of size at most the bound, is, completed, valid and has a true sentence. -/
theorem sortedOdd_complete_at_candidate (c : SheetCode) (S : EdgeProblem) (L : List ℝ)
    (hb : branchOf c = Compile.Bal.Branch.sortedOdd) (hd : Denotes c S) (hS : S.IsSheet) (hf : S.FRT)
    (hL : Described c S L) :
    ∃ w ∈ primCands c, primaryCertFull c w = true ∧
      ∃ x : SymPlGH.Paper.FiniteDisjunctionPrinted.sortedOddSpec.cert.denote,
        (show Shape × GPart × PrimCert from x).2.2 = w ∧
        tyNorm SymPlGH.Paper.FiniteDisjunctionPrinted.sortedOddSpec.cert x ≤
          SymPlGH.Paper.FiniteDisjunctionPrinted.sortedOddSpec.size c ∧
        SymPlGH.Paper.FiniteDisjunctionPrinted.sortedOddSpec.valid c
          (SymPlGH.Paper.FiniteDisjunctionPrinted.sortedOddSpec.fill x) = true ∧
        (SymPlGH.Paper.FiniteDisjunctionPrinted.sortedOddSpec.sent c
          (SymPlGH.Paper.FiniteDisjunctionPrinted.sortedOddSpec.fill x)).Holds (envOf L) := by
  obtain ⟨w, hwc, hw1, C, _, _, _, _, _, _, d, rows, fin, Od, sums, Q, ι, _, o, _, hs, hsep, K, _, _, _, F, G, g, hg,
    hn, hk, hι, hw, hbr⟩ :=
    SymPlGH.Evaluation.Odd.Record.sortedOdd_supplyP paperLengthsP_valid paperLengthsP_memValid c S L hb hd hS hf hL
  obtain ⟨s, hnorm, hv, hsent⟩ := (oddShape_existsE_sumP paperLengthsP) pairNormST pairBndST pair_shapeDataBEsumT
    (oddIntsP paperLengthsP c) (OddCol.reqLenP paperLengthsP (oddIntsP paperLengthsP c)) d rows fin Od sums Q o hs hsep
    F G hn hk hι hw _ _ _ (tOf c w) L hbr
  simp only [Bool.and_eq_true] at hv
  refine ⟨w, hwc, hw1, ((s, g, w) : Shape × GPart × PrimCert), rfl, ?_, ?_, zetaWrap_complete _ _ L hsent⟩
  · have e : tyNorm gCertT ((s, g, w) : Shape × GPart × PrimCert) =
        tyNorm Prog.shapeT s + (tyNorm gPartT g + tyNorm SymPlGH.Decision.Even.primCertT w) := rfl
    have hp := le_primSize hwc
    have hs' : tyNorm Prog.shapeT s ≤ pairNormST (OddCol.reqLenP paperLengthsP (oddIntsP paperLengthsP c))
        (oddParamsP paperLengthsP (oddIntsP paperLengthsP c)) := hnorm
    show tyNorm gCertT ((s, g, w) : Shape × GPart × PrimCert) ≤
      pairNormST (OddCol.reqLenP paperLengthsP (oddIntsP paperLengthsP c))
        (oddParamsP paperLengthsP (oddIntsP paperLengthsP c)) +
        OddCol.oddGBP paperLengthsP (oddIntsP paperLengthsP c) + primSize c
    omega
  · simp only [SymPlGH.Paper.FiniteDisjunctionPrinted.sortedOddSpec, oddGSpec, gSpec, gValid, hw1, cycOf_complete c w,
      hv.1.1, hv.1.2, hv.2, Bool.and_self]

end SymPlGH.Decision.Compile.Bal.Graded

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision SymPlGH.Assembly
open SymPlGH.Assembly.OuterJoin SymPlGH.Decision.Bounded SymPlGH.Decision.Run
  SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert SymPlGH.Algorithm.Language
open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddCol
open SymPlGH.Paper.PlainLengths SymPlGH.Paper.OddMomentSharp SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Bound
open SymPlGH.Paper.FiniteDisjunctionPrinted

namespace AtCandidate

/-! ### The cases (3) and (4) at the candidate -/

def decEqLN : DecidableEq (List ℕ) := inferInstance
def decEqLP : DecidableEq (List (ℕ × ℕ)) := inferInstance
def decEqLLN : DecidableEq (List (List ℕ)) := inferInstance
def decEqM : DecidableEq (List (List (Option (List (Option ℕ))))) := inferInstance
def decEqB : DecidableEq (List (List (Option ℕ))) := inferInstance

/-- Equality of certificates of the candidate search is decidable, componentwise. -/
@[instance_reducible] def primCertDecEq : DecidableEq PrimCert :=
  @instDecidableEqProd _ _
    (@instDecidableEqProd _ _ instDecidableEqNat (@instDecidableEqProd _ _ decEqLN (@instDecidableEqProd _ _ decEqLN
      (@instDecidableEqProd _ _ decEqLN decEqLN))))
    (@instDecidableEqProd _ _
      (@instDecidableEqProd _ _ instDecidableEqNat (@instDecidableEqProd _ _ instDecidableEqNat
        (@instDecidableEqProd _ _ decEqLP decEqLP)))
      (@instDecidableEqProd _ _ instDecidableEqNat (@instDecidableEqProd _ _ instDecidableEqNat
        (@instDecidableEqProd _ _ instDecidableEqNat (@instDecidableEqProd _ _ instDecidableEqNat
          (@instDecidableEqProd _ _ decEqLLN (@instDecidableEqProd _ _ decEqM decEqB)))))))

attribute [local instance] primCertDecEq

/-- The candidate data of a certificate of the list of Theorem 42.2. -/
def evenCand (x : (evenSpecQ 0).cert.denote) : PrimCert := (show Shape × PrimCert from x).2

/-- The candidate data of a certificate of Theorem 44.4. -/
def oddCand (x : sortedOddSpec.cert.denote) : PrimCert := (show Shape × GPart × PrimCert from x).2.2

/-- **The shapes of the case (3) at a candidate `w`**: some shape of the list of Theorem 42.2 that is valid with `w`
as its candidate data has a true sentence. -/
def caseThreeAt (c : SheetCode) (w : PrimCert) : Bool :=
  (evenListPrinted c).any fun x => decide (evenCand x = w) && okB (evenSpecQ 0) c ((evenSpecQ 0).fill x)

/-- **The shapes of the case (4) at a candidate `w`**: some shape of size at most the bound of Theorem 44.4 that is
valid with `w` as its candidate data has, completed, a true sentence. -/
def caseFourAt (c : SheetCode) (w : PrimCert) : Bool :=
  (tyEnum sortedOddSpec.cert (sortedOddSpec.size c)).any fun x =>
    decide (oddCand x = w) && okB sortedOddSpec c (sortedOddSpec.fill x)

/-- **The cases (3) and (4) as printed**: some candidate of Lemma 45.1(b) passes its check and either its reduced
matrix has order `n = 1` or the shapes at this candidate pass. -/
def sortedCaseAt (c : SheetCode) (ok : PrimCert → Bool) : Bool :=
  (primCands c).any fun w => primaryCertFull c w && (decide (w.n = 1) || ok w)

/-- The function at a case other than (2), with (3) and (4) as printed. -/
def restCaseAt : Branch → SheetCode → Bool
  | .orderOne => fun _ => true
  | .ordinaryOdd => caseOne
  | .ordinaryEven => fun _ => false
  | .sortedOdd => fun c => sortedCaseAt c (caseFourAt c)
  | .sortedEven => fun c => sortedCaseAt c (caseThreeAt c)

end AtCandidate

attribute [local instance] AtCandidate.primCertDecEq

open SymPlGH.Paper.AtCandidate in
/-- **The function of Theorem 45.2 with the cases (3) and (4) read at the candidate**: (0) `true`; (1) some valid
shape of size at most the bound of Theorem 43.9 has, completed, a true sentence; (2) some matrix of the list of
Lemma 45.1(c) passes its check and the function is `true` at its code; (3) some candidate passes its check and either
its reduced matrix has order `n = 1` or some shape of the list of Theorem 42.2 that is valid with this candidate as
its candidate data has a true sentence; (4) the same with the shapes of Theorem 44.4, completed. -/
def printedDisjunctionAt (c : SheetCode) : Bool :=
  bif isEvenB c then (relCands c).any (fun p => relB c p.1 p.2 && restCaseAt (branchOf p.1) p.1)
  else restCaseAt (branchOf c) c

open SymPlGH.Paper.AtCandidate

theorem printedDisjunctionAt_of_ne_even {c : SheetCode} (h : branchOf c ≠ .ordinaryEven) :
    printedDisjunctionAt c = restCaseAt (branchOf c) c := by
  have he : isEvenB c = false := by simpa [isEvenB] using h
  simp only [printedDisjunctionAt, he, Bool.cond_false]

/-- **The case (0).** -/
theorem printedDisjunctionAt_orderOne {c : SheetCode} (h : branchOf c = .orderOne) :
    printedDisjunctionAt c = true := by
  rw [printedDisjunctionAt_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (1)**: some valid shape of size at most the bound `ordSizePow c` of Theorem 43.9 has, completed, a
true sentence. -/
theorem printedDisjunctionAt_ordinaryOdd {c : SheetCode} (h : branchOf c = .ordinaryOdd) :
    printedDisjunctionAt c =
      (tyEnum oddMomentSpec.cert (ordSizePow c)).any fun x => okB oddMomentSpec c (oddMomentSpec.fill x) := by
  rw [printedDisjunctionAt_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (2)**: some matrix of the list of Lemma 45.1(c) passes its check and the function is `true` at its
code. -/
theorem printedDisjunctionAt_ordinaryEven {c : SheetCode} (h : branchOf c = .ordinaryEven) :
    printedDisjunctionAt c = (relCands c).any fun p => relB c p.1 p.2 && printedDisjunctionAt p.1 := by
  have he : isEvenB c = true := by simpa [isEvenB] using h
  simp only [printedDisjunctionAt, he, Bool.cond_true]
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

/-- **The case (3), as printed**: some candidate passes its check and either its reduced matrix has order `n = 1`, or
some shape of the list of Theorem 42.2 that is valid with this candidate as its candidate data has a true sentence. -/
theorem printedDisjunctionAt_sortedEven {c : SheetCode} (h : branchOf c = .sortedEven) :
    printedDisjunctionAt c = (primCands c).any fun w => primaryCertFull c w &&
      (decide (w.n = 1) || (evenListItemised c).any fun x =>
        decide (evenCand x = w) && okB (evenSpecQ 0) c ((evenSpecQ 0).fill x)) := by
  rw [printedDisjunctionAt_of_ne_even (by rw [h]; decide), h]
  rfl

/-- **The case (4), as printed**: some candidate passes its check and either its reduced matrix has order `n = 1`, or
some shape of size at most the bound of Theorem 44.4 that is valid with this candidate as its candidate data has,
completed, a true sentence. -/
theorem printedDisjunctionAt_sortedOdd {c : SheetCode} (h : branchOf c = .sortedOdd) :
    printedDisjunctionAt c = (primCands c).any fun w => primaryCertFull c w &&
      (decide (w.n = 1) || (tyEnum sortedOddSpec.cert (sortedOddSpec.size c)).any fun x =>
        decide (oddCand x = w) && okB sortedOddSpec c (sortedOddSpec.fill x)) := by
  rw [printedDisjunctionAt_of_ne_even (by rw [h]; decide), h]
  rfl

/-! ### The two readings of (3) and (4) -/

namespace AtCandidate

/-- A certificate of the list of Theorem 42.2 is formed at a candidate of the list of Lemma 45.1(b). -/
theorem evenCand_mem_primCands {c : SheetCode} {x : (evenSpecQ 0).cert.denote} (hx : x ∈ evenListPrinted c) :
    evenCand x ∈ primCands c := by
  change x ∈ evenListItemised c at hx
  unfold evenListItemised at hx
  obtain ⟨D, -, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨w, hw, hx⟩ := List.mem_flatMap.1 hx
  cases hi : itemisedB c D w
  · rw [hi] at hx
    exact absurd hx List.not_mem_nil
  · rw [hi] at hx
    obtain rfl : x = shapeCert c D w := List.mem_singleton.1 hx
    exact hw

/-- A valid certificate of the sorted even branch has a candidate that passes its check. -/
theorem primaryCertFull_of_evenValid {c : SheetCode} {x : (evenSpecQ 0).cert.denote}
    (hv : (evenSpecQ 0).valid c ((evenSpecQ 0).fill x) = true) : primaryCertFull c (evenCand x) = true := by
  have h : (primaryCertFull c (evenCand x) &&
      evenValid moreQ c (cycOf c (evenCand x)) (show Shape × PrimCert from x).1) = true := hv
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- **The two readings of the case (3) agree at every code.** -/
theorem sortedCaseAt_caseThreeAt (c : SheetCode) : sortedCaseAt c (caseThreeAt c) = sortedCase c (caseThree c) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨w, hw, hok⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, Bool.or_eq_true] at hok
    refine List.any_eq_true.2 ⟨w, hw, ?_⟩
    rw [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨hok.1, hok.2.imp id fun h3 => ?_⟩
    obtain ⟨x, hx, hxo⟩ := List.any_eq_true.1 h3
    rw [Bool.and_eq_true] at hxo
    exact List.any_eq_true.2 ⟨x, hx, hxo.2⟩
  · intro h
    obtain ⟨w, hw, hok⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, Bool.or_eq_true] at hok
    rcases hok.2 with hn | h3
    · refine List.any_eq_true.2 ⟨w, hw, ?_⟩
      rw [Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨hok.1, Or.inl hn⟩
    · obtain ⟨x, hx, hxo⟩ := List.any_eq_true.1 h3
      have hv : (evenSpecQ 0).valid c ((evenSpecQ 0).fill x) = true := by
        simp only [okB, Bool.and_eq_true] at hxo
        exact hxo.1
      refine List.any_eq_true.2 ⟨evenCand x, evenCand_mem_primCands hx, ?_⟩
      rw [Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨primaryCertFull_of_evenValid hv, Or.inr (List.any_eq_true.2 ⟨x, hx, ?_⟩)⟩
      rw [Bool.and_eq_true, decide_eq_true_iff]
      exact ⟨rfl, hxo⟩

/-- **The printed reading of the case (4) implies the other at every code.** -/
theorem sortedCase_of_sortedCaseAt_four {c : SheetCode} (h : sortedCaseAt c (caseFourAt c) = true) :
    sortedCase c (caseFour c) = true := by
  obtain ⟨w, hw, hok⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, Bool.or_eq_true] at hok
  refine List.any_eq_true.2 ⟨w, hw, ?_⟩
  rw [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨hok.1, hok.2.imp id fun h4 => ?_⟩
  obtain ⟨x, hx, hxo⟩ := List.any_eq_true.1 h4
  rw [Bool.and_eq_true] at hxo
  exact List.any_eq_true.2 ⟨x, hx, hxo.2⟩

/-- **The case (4), as printed, decides finite type.** -/
theorem sortedCaseAt_caseFourAt_iff {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = .sortedOdd)
    (hd : Denotes c S) (hS : S.IsSheet) : sortedCaseAt c (caseFourAt c) = true ↔ S.FRT := by
  refine ⟨fun h => (caseFour_iff hb hd hS).1 (sortedCase_of_sortedCaseAt_four h), fun hf => ?_⟩
  obtain ⟨L, hL, hdec⟩ := hd.described
  obtain ⟨w, hw, hpw, x, hxw, hn, hv, hh⟩ := sortedOdd_complete_at_candidate c S L hb hd hS hf hL
  refine List.any_eq_true.2 ⟨w, hw, ?_⟩
  rw [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨hpw, Or.inr (List.any_eq_true.2 ⟨x, mem_tyEnum _ x _ hn, ?_⟩)⟩
  rw [Bool.and_eq_true, decide_eq_true_iff]
  refine ⟨hxw, ?_⟩
  rw [okB, hv, Bool.true_and]
  exact (hdec _).2 hh

/-- **The two readings of the case (4) agree at every code of a sheet.** -/
theorem sortedCaseAt_caseFourAt {c : SheetCode} {S : EdgeProblem} (hb : branchOf c = .sortedOdd) (hd : Denotes c S)
    (hS : S.IsSheet) : sortedCaseAt c (caseFourAt c) = sortedCase c (caseFour c) := by
  rw [Bool.eq_iff_iff, sortedCaseAt_caseFourAt_iff hb hd hS, caseFour_iff hb hd hS]

theorem restCaseAt_iff {c : SheetCode} {S : EdgeProblem} (hne : branchOf c ≠ .ordinaryEven) (hd : Denotes c S)
    (hS : S.IsSheet) : restCaseAt (branchOf c) c = true ↔ S.FRT := by
  rcases hb : branchOf c with _ | _ | _ | _ | _
  · simp only [restCaseAt, true_iff]
    exact frt_of_orderOneB hd hS (branchOf_eq_orderOne.1 hb)
  · exact caseOne_iff hb hd hS
  · exact absurd hb hne
  · exact sortedCaseAt_caseFourAt_iff hb hd hS
  · change sortedCaseAt c (caseThreeAt c) = true ↔ S.FRT
    rw [sortedCaseAt_caseThreeAt]
    exact caseThree_iff hb hd hS

end AtCandidate

/-- **The function of Theorem 45.2, with (3) and (4) as printed, decides finite type**: at every code of a sheet its
value is `true` exactly when the sheet has finite type. -/
theorem printedDisjunctionAt_correct (c : SheetCode) (S : EdgeProblem) (hd : Denotes c S) (hS : S.IsSheet) :
    printedDisjunctionAt c = true ↔ S.FRT := by
  by_cases hb : branchOf c = .ordinaryEven
  · have rs := relB_relSound allEvenSortedReverse
    rw [printedDisjunctionAt_ordinaryEven hb]
    constructor
    · intro h
      obtain ⟨p, -, hp⟩ := List.any_eq_true.1 h
      rw [Bool.and_eq_true] at hp
      obtain ⟨ho, S', hd', hS', himp⟩ := rs c p.1 p.2 S hb hd hS hp.1
      have hne := branchOf_ne_even_of_sorted ho
      rw [printedDisjunctionAt_of_ne_even hne] at hp
      exact himp ((restCaseAt_iff hne hd' hS').1 hp.2)
    · intro hf
      obtain ⟨p, hp, hr, ho, S', hd', hS', hf'⟩ := relCands_complete c S hb hd hS hf
      refine List.any_eq_true.2 ⟨p, hp, ?_⟩
      have hne := branchOf_ne_even_of_sorted ho
      rw [hr, Bool.true_and, printedDisjunctionAt_of_ne_even hne]
      exact (restCaseAt_iff hne hd' hS').2 hf'
  · rw [printedDisjunctionAt_of_ne_even hb]
    exact restCaseAt_iff hb hd hS

/-- **The two readings of Theorem 45.2 have the same value** at the code of every sheet. -/
theorem printedDisjunctionAt_eq (c : SheetCode) (S : EdgeProblem) (hd : Denotes c S) (hS : S.IsSheet) :
    printedDisjunctionAt c = printedDisjunction c := by
  rw [Bool.eq_iff_iff, printedDisjunctionAt_correct c S hd hS, printedDisjunction_correct c S hd hS]

/-! ### Computable -/

namespace AtCandidate

theorem evenCand_computable : Computable evenCand := by
  change @Computable (Shape × PrimCert) PrimCert (@Primcodable.prod _ _ _ SymPlGH.Decision.Even.primCertT.primcodable)
    _ Prod.snd
  rw [SymPlGH.Decision.Even.primCertT_primcodable]
  exact Computable.snd

theorem oddCand_computable : Computable oddCand := by
  change @Computable (Shape × GPart × PrimCert) PrimCert gCertT.primcodable _ fun x => x.2.2
  rw [gCertT_primcodable]
  exact Computable.snd.comp Computable.snd

theorem caseThreeAt_computable : Computable₂ caseThreeAt := by
  have hp : Computable₂ fun (p : SheetCode × PrimCert) (x : (evenSpecQ 0).cert.denote) =>
      decide (evenCand x = p.2) && okB (evenSpecQ 0) p.1 ((evenSpecQ 0).fill x) :=
    (Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (evenCand_computable.comp Computable.snd)
        (Computable.snd.comp Computable.fst))
      ((okB_computable _).comp (Computable.fst.comp Computable.fst)
        ((evenSpecQ 0).fill_computable.comp Computable.snd))).to₂
  exact (SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any
    (evenListPrinted_computable.comp Computable.fst) hp).to₂

theorem caseFourAt_computable : Computable₂ caseFourAt := by
  have hp : Computable₂ fun (p : SheetCode × PrimCert) (x : sortedOddSpec.cert.denote) =>
      decide (oddCand x = p.2) && okB sortedOddSpec p.1 (sortedOddSpec.fill x) :=
    (Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (oddCand_computable.comp Computable.snd)
        (Computable.snd.comp Computable.fst))
      ((okB_computable _).comp (Computable.fst.comp Computable.fst)
        (sortedOddSpec.fill_computable.comp Computable.snd))).to₂
  exact (SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any
    ((tyEnum_computable sortedOddSpec.cert).comp (sortedOddSpec.size_computable.comp Computable.fst)) hp).to₂

theorem sortedCaseAt_computable {ok : SheetCode → PrimCert → Bool} (hok : Computable₂ ok) :
    Computable fun c => sortedCaseAt c (ok c) := by
  have hn : Computable fun w : PrimCert => decide (w.n = 1) :=
    (Primrec.eq.decide.comp primCertN_primrec (Primrec.const 1)).to_comp
  have hp : Computable₂ fun (c : SheetCode) (w : PrimCert) => primaryCertFull c w && (decide (w.n = 1) || ok c w) :=
    (Primrec.and.to_comp.comp primaryCertFull_computable
      (Primrec.or.to_comp.comp (hn.comp Computable.snd) hok)).to₂
  exact SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any primCands_computable hp

theorem restCaseAt_computable : ∀ b, Computable (restCaseAt b)
  | .orderOne => Computable.const true
  | .ordinaryOdd => certsOK_computable _
  | .ordinaryEven => Computable.const false
  | .sortedOdd => sortedCaseAt_computable caseFourAt_computable
  | .sortedEven => sortedCaseAt_computable caseThreeAt_computable

theorem restBranchAt_computable : Computable fun c => restCaseAt (branchOf c) c :=
  branch_cases_computable restCaseAt restCaseAt_computable branchOf branchOf_computable

end AtCandidate

/-- **The function of Theorem 45.2, with (3) and (4) as printed, is computable.** -/
theorem printedDisjunctionAt_computable : Computable printedDisjunctionAt := by
  have ht := restBranchAt_computable
  have hany : Computable fun c => (relCands c).any
      (fun p => relB c p.1 p.2 && restCaseAt (branchOf p.1) p.1) :=
    SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any relCands_computable
      (Primrec.and.to_comp.comp (relB_computable.comp (Computable.pair Computable.fst
        (Computable.pair (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))))
        (ht.comp (Computable.fst.comp Computable.snd))).to₂
  exact Computable.cond isEvenB_computable hany ht

/-- **Theorem 45.2: the finite disjunction**, with the cases (3) and (4) read at the candidate that passes its check.
The function defined by the cases (0) to (4) is computable, and at the code of every sheet its value is `true` if and
only if the sheet has finite type; it has the value of the function with the per-code reading of (3) and (4). -/
theorem theorem_45_2_at_candidate : Computable printedDisjunctionAt ∧
    (∀ (c : SheetCode) (S : EdgeProblem), Denotes c S → S.IsSheet → (printedDisjunctionAt c = true ↔ S.FRT)) ∧
    (∀ (c : SheetCode) (S : EdgeProblem), Denotes c S → S.IsSheet → printedDisjunctionAt c = printedDisjunction c) :=
  ⟨printedDisjunctionAt_computable, printedDisjunctionAt_correct, printedDisjunctionAt_eq⟩

end SymPlGH.Paper
