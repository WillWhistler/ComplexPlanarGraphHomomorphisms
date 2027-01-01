module

public import SymPlGH.Assembly.DichotomyOfEvaluators
public import SymPlGH.Decision.Bounded.Frontier
public import SymPlGH.Decision.Bounded.Resize
public import SymPlGH.Decision.Bounded.Shapes
public import SymPlGH.Decision.Branch.AllEvenOpen
public import SymPlGH.Decision.Branch.PrimBounded
public import SymPlGH.Decision.Branch.PrimCands
public import SymPlGH.Decision.Branch.PrimFullComplete
public import SymPlGH.Decision.Branch.PrimMatchProg
public import SymPlGH.Decision.Branch.RelCands
public import SymPlGH.Decision.Branch.RelCandsProg
public import SymPlGH.Decision.Branch.RelSearch
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertSound
public import SymPlGH.Decision.Even.CertComplComp
public import SymPlGH.Decision.Run.BlockStages

/-!
# The dichotomy and the decidability statement from the evaluators and the branches of the decision

See Section 42. The dichotomy is `Frontier.dichotomy` at the frontier of the three evaluators
(`frontierOfEvaluators`: the typed parity evaluator of Lemma 17.26 and the even and odd cyclic evaluators
at roots of Theorems 14.1 and 15.1). Decidability is
`DecisionFrontier.decidability` at the decision frontier of the block algorithm of Section 45 and the finite
disjunction of Theorem 45.2 (`decisionFrontierBounded`), with:

* the full check of Lemma 45.1 on the computed candidates (`primaryCertFull`, sound by
  `primaryCertFull_soundC`, complete by `primaryCertFull_completeB`);
* the reduction of Lemma 45.1 on the computed sorted codes (`relB_relSound allEvenSortedReverse`,
  `relCands_complete`);
* the ordinary rows with the further identities `ordMore` on the ordinary branch (Theorem 43.4,
  sound by `ordOdd_branchSound_more`);
* the even certificates with the further identities `moreQ` on the sorted even branch (Section 42,
  sound from the open moves `EvenMovesAt moreQ` by `evenSpecQ_soundBP`);
* one specification of the sorted odd branch with soundness given Lemma 45.1;
* every branch bounded by the largest size of a computed list of certificates that covers a passing one
  at FRT (`Decision.Bounded.resize`).

The test reads the specification only at the branches `ordinaryOdd`, `sortedOdd` and `sortedEven`
(`restB`); the branches `orderOne` and `ordinaryEven` carry the ordinary rows (`seedSpec`).

`statements_of_lists` assembles the two statements from one family of lists. The statements of the three
branches are `OrdinaryOddCovered`, `SortedOddSpecified` and `SortedEvenCovered`, and
`statements_of_branches` derives the two statements from them, the three evaluators and `EvenMovesAt
moreQ`. Completeness of the ordinary or the sorted odd branch with a computable bound gives its
statement, by the list of all certificates of size at most the bound (`ordinaryOddCovered_of_completeB`,
`sortedOddSpecified_of_completeB`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.GHStatement
open SymPlGH.Decision.Bounded SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert SymPlGH.Algorithm.Language

/-- **Soundness of the full check of Lemma 45.1** (Lemma 45.1 and Theorem 11.1): the full check is the
check of Lemma 45.1 together with the match of the certificate, and a passing check of Lemma 45.1 gives the
data of Lemma 45.1. -/
theorem primaryCertFull_soundC : PrimarySoundC primaryCertFull := by
  intro c S w hd hs hb h
  simp only [primaryCertFull, Bool.and_eq_true] at h
  exact primaryCert_soundC c S w hd hs hb h.1

/-- **The rows of the ordinary branch** (Theorem 43.4): the row specification
with the further identities `ordMore`. -/
def ordinaryRows : BranchSpec := rowsSpec (ordData ordMore ordMore_computable)

/-- **The specification of the finite disjunction before its bounds** (Section 45): the even
certificates with the further identities `moreQ` on the sorted even branch, `so` on the sorted odd branch,
and the ordinary rows on the other branches, all at size zero. -/
def seedSpec (so : BoundedSpec) : Branch → BoundedSpec
  | .sortedEven => evenSpecQ 0
  | .sortedOdd => so
  | _ => ofBranchSpec ordinaryRows (fun _ => 0) (Computable.const 0)

/-- **The dichotomy and the decidability statement with the bounds of computed lists** (Theorem 45.2): from
the three evaluators, one specification `so` of the sorted odd branch, sound given Lemma 45.1, the open moves
of Section 42 at the cyclic datum of Lemma 45.1, and computable lists of certificates covering the ordinary,
sorted odd and sorted even branches. -/
theorem statements_of_lists
    (typed : SymPlGH.Evaluation.Ordinary.TypedParityEvaluation)
    (even : SymPlGH.Evaluation.Sorted.EvenCyclicEvaluatorsAtRoots)
    (odd : SymPlGH.Evaluation.Sorted.OddCyclicEvaluatorsAtRoots)
    (so : BoundedSpec) (h3 : BranchSoundBP (seedSpec so) .sortedOdd) (hm : EvenMovesAt moreQ)
    (xs : ∀ b, SheetCode → List (seedSpec so b).cert.denote) (hx : ∀ b, Computable (xs b))
    (c2 : Covered (seedSpec so) xs .ordinaryOdd) (c3 : Covered (seedSpec so) xs .sortedOdd)
    (c4 : Covered (seedSpec so) xs .sortedEven) :
    DichotomyStatement ∧ SymPlGH.Decision.DecidabilityStatement :=
  let h2 : BranchSoundB (seedSpec so) .ordinaryOdd :=
    branchSoundB_of (size := fun _ => 0) (hsize := Computable.const 0) rfl
      (ordOdd_branchSound_more (fun _ => ordinaryRows) rfl)
  let h4 := evenSpecQ_soundBP (κ := 0) (seedSpec so) rfl hm
  let H := frontierOfEvaluators typed even odd
  let J := decisionFrontierBounded H (fun _ => Iff.rfl) blockAlgorithm
    sheetCodeAdmissible blockAlgorithm_admissible (resize (seedSpec so) xs hx)
    primaryCertFull primaryCertFull_computable primCands primCands_computable relCands relCands_computable
    (resize_soundB _ xs hx h2) (resize_soundBP _ xs hx h3) (resize_soundBP _ xs hx h4)
    (resize_completeB _ xs hx c2) (resize_completeB _ xs hx c3) (resize_completeB _ xs hx c4)
    primaryCertFull_soundC primaryCertFull_completeB (relB_relSound allEvenSortedReverse) relCands_complete
  ⟨H.dichotomy, J.decidability⟩

/-! ### The statements of the branches -/

/-- **Coverage of the ordinary branch** (Theorems 43.9 and 45.2): a computable list of shapes at each code
such that, at every code of the branch `ordinaryOdd` denoting a sheet with FRT, some listed shape,
completed by its universal lists, passes the ordinary rows with a true sentence at the described
numbers. The size of the specification is not read by coverage. -/
def OrdinaryOddCovered : Prop :=
  ∃ xs : SheetCode → List Prog.shapeT.denote, Computable xs ∧
    Covered (fun _ => ofBranchSpec ordinaryRows (fun _ => 0) (Computable.const 0)) (fun _ => xs)
      .ordinaryOdd

/-- **A specification of the sorted odd branch** (Section 44 and Theorem 45.2, with the finite lists of
Theorem 44.4 and Lemma 43.8): a specification of the branch `sortedOdd`,
sound given Lemma 45.1, with a computable list of certificates at each code which, at every code of the
branch denoting a sheet with FRT, contains one that completes to a valid certificate with a true sentence
at the described numbers. -/
def SortedOddSpecified : Prop :=
  ∃ (so : BoundedSpec) (xs : SheetCode → List so.cert.denote), Computable xs ∧
    BranchSoundBP (fun _ => so) .sortedOdd ∧ Covered (fun _ => so) (fun _ => xs) .sortedOdd

/-- **Coverage of the sorted even branch** (Section 42 with Theorems 42.1 and 45.2):
a computable list of pairs of a shape and a certificate of Lemma 45.1 at each code such
that, at every code of the branch `sortedEven` denoting a sheet with FRT, some listed pair passes the full
check of Lemma 45.1 and the even checks with the further identities `moreQ` at its cyclic datum, with a
true augmented sentence at the described numbers. The exponent of the specification is not read by
coverage. -/
def SortedEvenCovered : Prop :=
  ∃ xs : SheetCode → List (evenSpecQ 0).cert.denote, Computable xs ∧
    Covered (fun _ => evenSpecQ 0) (fun _ => xs) .sortedEven

/-- The lists of the three branches as one family; the branches `orderOne` and `ordinaryEven` get the
empty list. -/
def joinLists (so : BoundedSpec) (xo : SheetCode → List Prog.shapeT.denote)
    (xso : SheetCode → List so.cert.denote) (xe : SheetCode → List (evenSpecQ 0).cert.denote) :
    ∀ b, SheetCode → List (seedSpec so b).cert.denote
  | .orderOne => fun _ => []
  | .ordinaryOdd => xo
  | .ordinaryEven => fun _ => []
  | .sortedOdd => xso
  | .sortedEven => xe

/-- The joined lists are computable. -/
theorem joinLists_computable {so : BoundedSpec} {xo : SheetCode → List Prog.shapeT.denote}
    {xso : SheetCode → List so.cert.denote} {xe : SheetCode → List (evenSpecQ 0).cert.denote}
    (ho : Computable xo) (hso : Computable xso) (he : Computable xe) :
    ∀ b, Computable (joinLists so xo xso xe b)
  | .orderOne => Computable.const []
  | .ordinaryOdd => ho
  | .ordinaryEven => Computable.const []
  | .sortedOdd => hso
  | .sortedEven => he

/-- **The dichotomy and the decidability statement** (Theorem A) from the three evaluators, the
open moves of Theorem 42.1 at the cyclic datum of Lemma 45.1, coverage of the ordinary and sorted even
branches, and a specification of the sorted odd branch. -/
theorem statements_of_branches
    (typed : SymPlGH.Evaluation.Ordinary.TypedParityEvaluation)
    (even : SymPlGH.Evaluation.Sorted.EvenCyclicEvaluatorsAtRoots)
    (odd : SymPlGH.Evaluation.Sorted.OddCyclicEvaluatorsAtRoots)
    (ho : OrdinaryOddCovered) (hso : SortedOddSpecified) (hm : EvenMovesAt moreQ)
    (he : SortedEvenCovered) :
    DichotomyStatement ∧ SymPlGH.Decision.DecidabilityStatement := by
  obtain ⟨xo, hxo, co⟩ := ho
  obtain ⟨so, xso, hxso, h3, c3⟩ := hso
  obtain ⟨xe, hxe, ce⟩ := he
  exact statements_of_lists typed even odd so h3 hm (joinLists so xo xso xe)
    (joinLists_computable hxo hxso hxe) co c3 ce

/-! ### The statements of the branches from completeness with bounds -/

/-- Coverage of the ordinary branch from completeness of the ordinary rows with a computable bound, by
the list of all shapes of size at most the bound. -/
theorem ordinaryOddCovered_of_completeB {n : SheetCode → ℕ} {hn : Computable n}
    (h : BranchCompleteB (fun _ => ofBranchSpec ordinaryRows n hn) .ordinaryOdd) : OrdinaryOddCovered :=
  ⟨fun c => tyEnum Prog.shapeT (n c), (tyEnum_computable _).comp hn, covered_of_completeB h⟩

/-- A specification of the sorted odd branch from one that is sound given Lemma 45.1 and complete with
its bound, by the list of all certificates of size at most the bound. -/
theorem sortedOddSpecified_of_completeB {so : BoundedSpec} (hs : BranchSoundBP (fun _ => so) .sortedOdd)
    (hc : BranchCompleteB (fun _ => so) .sortedOdd) : SortedOddSpecified :=
  ⟨so, fun c => tyEnum so.cert (so.size c), (tyEnum_computable _).comp so.size_computable, hs,
    covered_of_completeB hc⟩

end SymPlGH.Assembly.OuterJoin
