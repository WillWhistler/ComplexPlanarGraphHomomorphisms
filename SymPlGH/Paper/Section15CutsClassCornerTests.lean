module

public import SymPlGH.Paper.Section15CutsPrintedCorner
public import SymPlGH.Evaluation.Odd.Record.EntryRouteClass

/-!
# Theorem 15.20 at the cuts of `𝒞`: the class corners and the tests

A class corner of the route is the cut `c = (Σ_h h) c₀` of its corner `c₀` by a sum of orthogonal central idempotents
`h`, scalars of the whole lifts whose cuts of the empty word are realized (`EntryRouteClassInputs.cls_root`). Every
realisable central projection lies in `𝒞` (step 15.p.9.cuts: the projection rule for the empty string, Lemma (10a)):
a test passing the cut of the empty word by a central element acts alike on both sides of it
(`TestStrand.nat_closed`). So the sum of the roots of a class corner lies in `𝒞`, and a cut of `𝒞` below the cut
`h c₀` of the corner meeting the class corner in an atom lies below the class corner.

* `testScalar_of_nat`: a scalar of the whole lifts whose cut of the empty word every test passes lies in `𝒞`;
* `testScalar_finsum`: `𝒞` is closed under finite sums;
* `printedCut_le_rootCorner`: **a cut of `𝒞` under `h c₀` meeting the cut `r c₀` by a projection `r` of `𝒞` in an
  atom lies below `r c₀`**;
* `EntryRouteClassInputs.classRoot_testScalar`: **the sum of the roots of a class corner lies in `𝒞`**, a self-adjoint
  idempotent cutting the corner to the class corner, for tests whose strand passes the realized idempotents of the
  empty word;
* `EntryRouteClassInputs.cut_le_classCorner`: **a cut of `𝒞` under `h c₀` meeting a class corner in an atom lies below
  it**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws}

/-- **A scalar of the whole lifts whose cut of the empty word every test passes lies in `𝒞`.** -/
theorem testScalar_of_nat (Q : TestStrand T) {z : R.Reg → L.K} (hz : W.Scalar z)
    (hn : ∀ i, Q.Nat i (ocut R z (oid laws []))) : TestScalar W T z :=
  ⟨hz, fun i => TestStrand.nat_closed i hz.1 (hn i)⟩

/-- **`𝒞` is closed under finite sums.** -/
theorem testScalar_finsum (hW : W.Laws) {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K)
    (h : ∀ j ∈ s, TestScalar W T (f j)) : TestScalar W T (∑ j ∈ s, f j) :=
  Finset.sum_induction f (TestScalar W T) (fun _ _ ha hb => testScalar_add ha hb) (testScalar_zero hW) h

/-- **A finite sum of orthogonal idempotents is idempotent**, when it is central. -/
theorem prod_finsum_self_of_orth (s : Finset (R.Reg → L.K)) (hi : ∀ h ∈ s, R.prod h h = h)
    (ho : ∀ h ∈ s, ∀ h' ∈ s, h ≠ h' → R.prod h h' = 0) (hc : R.IsCentral (∑ h ∈ s, h)) :
    R.prod (∑ h ∈ s, h) (∑ h ∈ s, h) = ∑ h ∈ s, h := by
  rw [R.prod_sum_left]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [← prod_comm_of_central hc, R.prod_sum_left, Finset.sum_eq_single h (fun h' hh' hne => ho h' hh' h hh hne)
    (fun hn => absurd hh hn), hi h hh]

/-- **A cut of `𝒞` under `h c₀` meeting the cut `r c₀` by a projection `r` of `𝒞` in an atom lies below `r c₀`**: the
cut lies below `r` by minimality (`cut_le_corner`) and below `c₀`. -/
theorem printedCut_le_rootCorner {c₀ r c e : R.Reg → L.K} (he : IsPrintedCutUnder W T (R.prod R.root c₀) e)
    (hc₀c : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hr : TestScalar W T r) (hrr : R.prod r r = r)
    (hc : R.prod r c₀ = c) (a : W.Atom) (hae : R.prod a.1 e = a.1) (hac : R.prod a.1 c = a.1) :
    R.prod e c = e := by
  have hrc : R.IsCentral r := hr.1.1
  have hrs : R.star r = r := star_eq_of_centralIdem laws hrc hrr
  have hcr : R.prod c r = c := by
    rw [← hc, R.prod_assoc laws, prod_comm_of_central hc₀c r, ← R.prod_assoc laws, hrr]
  have har : R.prod a.1 r = a.1 := by
    rw [← hac, R.prod_assoc laws, hcr]
  have her : R.prod e r = e := cut_le_corner he.1 hr hrs hrr a hae har
  have hec : R.IsCentral e := he.1.1.1.1
  have hk : R.prod c₀ (R.prod R.root c₀) = R.prod R.root c₀ := by
    rw [prod_comm_of_central hc₀c, R.prod_assoc laws, hc₀i]
  have hc₀e : R.prod c₀ e = e :=
    calc R.prod c₀ e = R.prod c₀ (R.prod (R.prod R.root c₀) e) := by rw [he.2]
      _ = R.prod (R.prod c₀ (R.prod R.root c₀)) e := (R.prod_assoc laws _ _ _).symm
      _ = e := by rw [hk, he.2]
  rw [← hc, ← R.prod_assoc laws, her, prod_comm_of_central hec, hc₀e]

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Paper.Section15Steps
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

/-- **The sum of the roots of a class corner lies in `𝒞`** (step 15.p.9.cuts: every realisable central projection lies
in `𝒞`): for tests whose strand passes the realized idempotents of the empty word, every class corner `c` of a corner
`c₀` is the cut `r c₀` by a self-adjoint idempotent `r` of `𝒞`. -/
theorem EntryRouteClassInputs.classRoot_testScalar {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)} (Q : TestStrand T)
    (hreal : ∀ i (J : (I.datum.adjoinWire A.W).OMap [] []), A.real J →
      (I.datum.adjoinWire A.W).OBimod (adjoinWire_laws I.laws A.hW) J →
        ocomp (adjoinWire_laws I.laws A.hW) J J = J → Q.Nat i J)
    {c₀ c : (I.datum.adjoinWire A.W).Reg → I.L.K} (hcls : A.cls c₀ c) :
    ∃ r, TestScalar (WireCell.lifts A.C) T r ∧ (I.datum.adjoinWire A.W).star r = r ∧
      (I.datum.adjoinWire A.W).prod r r = r ∧ (I.datum.adjoinWire A.W).prod r c₀ = c := by
  obtain ⟨s, hs, ho, rfl⟩ := A.cls_root hcls
  have hT : ∀ h ∈ s, TestScalar (WireCell.lifts A.C) T h := by
    intro h hh
    obtain ⟨hc, hi, hS, hR⟩ := hs h hh
    have hJb : (I.datum.adjoinWire A.W).OBimod (adjoinWire_laws I.laws A.hW)
        (ocut (I.datum.adjoinWire A.W) h (oid (adjoinWire_laws I.laws A.hW) [])) :=
      obimod_ocut hc (obimod_oid (adjoinWire_laws I.laws A.hW) [])
    have hJi : ocomp (adjoinWire_laws I.laws A.hW)
        (ocut (I.datum.adjoinWire A.W) h (oid (adjoinWire_laws I.laws A.hW) []))
        (ocut (I.datum.adjoinWire A.W) h (oid (adjoinWire_laws I.laws A.hW) [])) =
        ocut (I.datum.adjoinWire A.W) h (oid (adjoinWire_laws I.laws A.hW) []) := by
      rw [← ocut_ocomp, ocomp_oid_left (adjoinWire_laws I.laws A.hW) _ hJb.1,
        ocut_ocut (adjoinWire_laws I.laws A.hW), hi]
    exact testScalar_of_nat Q hS fun i => hreal i _ hR hJb hJi
  have hr := testScalar_finsum (WireCell.lifts_laws A.hC) s id hT
  have hrr := prod_finsum_self_of_orth s (fun h hh => (hs h hh).2.1) ho hr.1.1
  exact ⟨∑ h ∈ s, h, hr, star_eq_of_centralIdem (adjoinWire_laws I.laws A.hW) hr.1.1 hrr, hrr,
    (I.datum.adjoinWire A.W).prod_sum_left s id c₀⟩

/-- **A cut of `𝒞` under `h c₀` meeting a class corner in an atom lies below it** (Theorem 15.20 at the cuts of `𝒞`):
for tests whose strand passes the realized idempotents of the empty word, an atom `c₀` of the scalars passing the
embedded letters, a cut `e` of `𝒞` under `h c₀`, a class corner `c` of `c₀` and an atom `a` below both, `e c = e`. -/
theorem EntryRouteClassInputs.cut_le_classCorner {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)} (Q : TestStrand T)
    (hreal : ∀ i (J : (I.datum.adjoinWire A.W).OMap [] []), A.real J →
      (I.datum.adjoinWire A.W).OBimod (adjoinWire_laws I.laws A.hW) J →
        ocomp (adjoinWire_laws I.laws A.hW) J J = J → Q.Nat i J)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    {e : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (he : IsPrintedCutUnder (WireCell.lifts A.C) T
      ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) e)
    {c : (I.datum.adjoinWire A.W).Reg → I.L.K} (hcls : A.cls c₀ c) (a : (WireCell.lifts A.C).Atom)
    (hae : (I.datum.adjoinWire A.W).prod a.1 e = a.1) (hac : (I.datum.adjoinWire A.W).prod a.1 c = a.1) :
    (I.datum.adjoinWire A.W).prod e c = e := by
  obtain ⟨r, hr, -, hrr, hrc⟩ := A.classRoot_testScalar Q hreal hcls
  exact printedCut_le_rootCorner he (LetterAlgebra.IsAtom.isCentral hc₀) (LetterAlgebra.IsAtom.idem hc₀) hr hrr hrc
    a hae hac

end SymPlGH.Evaluation.Odd.Record
