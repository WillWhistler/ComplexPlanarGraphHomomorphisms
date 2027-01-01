module

public import SymPlGH.Paper.Section44CandSupplyW
public import SymPlGH.Paper.PlainLengths.PaperTheorem

/-!
# Theorem 44.4 at every candidate

Theorem 44.4 (shapes) is stated for a bipartite twinned Hadamard matrix `ℍ` with candidate data whose weighted
Hadamard matrix has a nonzero weight at an odd degree (Section 44.1); the candidate data are fixed but arbitrary.
Candidate data are the data of the standing hypothesis of Section 11.1 (Section 42.1): a choice of `(H, θ)` with an
even period `N`, the factorization `H = X ⊗ C` and the factorization of the moments. A candidate of Lemma 45.1(b)
that passes the check is candidate data (Section 45, proof of Lemma 45.1(b)); at finite type of `ℍ`, the weighted
Hadamard matrix `𝕎` of any candidate data has finite type by Theorem 11.1(b), which holds for all candidate data,
and so has its replica (Section 44.2).

In the library a certificate of Lemma 45.1 lists, besides the choices that the check tests, the laws of a choice of
`(H, θ)` with the period `N` that the finite tests do not record (`WitLaws`: the coupon exponent is the period,
`N ≥ 2`, the classes have one size on each shore, the entries of the core are `N`th roots of unity, and its rows and
columns are orthogonal for the pairing `z ↦ z^{N-1}`), the index `t = ν₂(N)` at which the lists are computed, and
its exponents in normal form (`NormMoments`, `NormCExp`). `CandidateData c S w` collects these.

* `exists_oddRNatDatum_at`: at a code of the branch `sortedOdd` denoting a sheet of finite raw type, every passing
  candidate with the laws of a choice describes an outcome whose odd replica carries the datum of the odd branch
  (Theorem 11.1(b) through `cyclic_rawType_of_witLaws`, then the replica of Section 44.2);
* `sortedOdd_supplyCandW_at`, `sortedOdd_supplyP_at`: the supply of the branch at that candidate;
* `sortedOdd_complete_at`: **Theorem 44.4 at every candidate**, at the integers and the size bound of
  `PlainLengths.sortedOdd_soundComplete`: for every candidate data `w`, some valid shape with the candidate `w` has,
  completed, a true sentence;
* `exists_candidateData`: the candidate of the existing supply is candidate data, so the existential form is the
  special case.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Assembly
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Compile.Bal.OddCol (NormMoments NormCExp oddIntsCand oddIntsP printedPeriodOf)
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAtPW OddSupplyAtP)
open SymPlGH.Decision.Loops.Cut (PlainLengths paperLengthsP paperLengthsP_valid paperLengthsP_memValid)

/-- **Candidate data in the library** (Section 42.1): a passing candidate of Lemma 45.1(b) whose choices have the
laws of a choice of `(H, θ)` with the period `N` (`WitLaws` at every reading of its shape), at the index
`t = ν₂(N)` of the code, with its exponents in normal form. -/
def CandidateData (c : SheetCode) : EdgeProblem → PrimCert → Prop
  | .ordinary _, w => w ∈ primCands c ∧ primaryCertFull c w = true ∧ w.t = nuN c ∧ NormMoments w ∧ NormCExp w
  | .sorted (l := l) (r := r) _ B, w => w ∈ primCands c ∧ primaryCertFull c w = true ∧ w.t = nuN c ∧
      NormMoments w ∧ NormCExp w ∧ ∀ h : ShapeOK w l r, WitLaws B (toIn h)

theorem CandidateData.mem {c : SheetCode} {S : EdgeProblem} {w : PrimCert} (h : CandidateData c S w) :
    w ∈ primCands c ∧ primaryCertFull c w = true ∧ w.t = nuN c ∧ NormMoments w ∧ NormCExp w := by
  cases S with
  | ordinary P => exact h
  | sorted F B => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **The datum of the odd branch at every candidate data** (Theorem 11.1(b), Section 44.2): at a code of the branch
`sortedOdd` denoting a sheet of finite raw type, a passing candidate whose choices have the laws of a choice of
`(H, θ)` with the period `N`, at the index `t = ν₂(N)`, describes an outcome with at most `l` colours of its cyclic
datum whose odd replica carries the datum of the odd branch. -/
theorem exists_oddRNatDatum_at {c : SheetCode} (hb : branchOf c = .sortedOdd) (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet) (hFRT : (EdgeProblem.sorted F B).FRT) {w : PrimCert}
    (hp : primaryCertFull c w = true) (hwt : w.t = nuN c) (laws : ∀ h : ShapeOK w l r, WitLaws B (toIn h)) :
    ∃ P : PrimaryData F B, CertMatches w P ∧ P.n ≤ l ∧ P.t = nuN c ∧ Nonempty (OddRNatDatum P) := by
  have hp1 : primaryCert c w = true := by
    simp only [primaryCertFull, Bool.and_eq_true] at hp
    exact hp.1
  obtain ⟨h, hf⟩ := primaryCert_data hd hS hp1
  have hm := certMatches_buildData hd hS hp h hf
  have raw := Decision.Even.Exist.cyclic_rawType_of_witLaws (laws h) hf hFRT
  have tagOne := Decision.Compile.Bal.Graded.hasLocalTagOneWord_buildData hb hd hS hp1 h hf
  obtain ⟨roots, -, -, -, -, -, -, -, -, -, -, hraw, -⟩ := (buildData hf).cyclic.mixedReplicaAtRoots_spec
    (by norm_num) oddLam (oddLam_coprime_tagPeriod (buildData hf)) oddLam_ne
  have finite : (oddReplica (buildData hf)).HasFiniteRawType := hraw raw
  have tagOne' := (buildData hf).frame.hasLocalTagOneWord_replicaBy
    ((buildData hf).cyclic.rootDigits oddLam oddLam_ne) (2 ^ (buildData hf).t) tagOne
  obtain ⟨pair, -, -⟩ := exists_oddEntrance (oddReplica (buildData hf)) tagOne' finite
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  obtain ⟨S⟩ := nonempty_chargedSupportInputs (oddReplicaFrame (buildData hf)) (2 ^ (buildData hf).t)
    (oddReplica (buildData hf)) finite roots pair
  obtain ⟨⟨conj, keep⟩, sqrts⟩ := roots.lower
  obtain ⟨M, hl, hr, xfer, lxfer⟩ := pair.exists_shoreMatrices_transfer₂ (oddReplica (buildData hf)) finite
    S.charts conj keep sqrts
  obtain ⟨d⟩ := (ShoreMatrices.unitSeed M).X.nonempty_fineCodeData S.charts.right S.charts.rightForm S.charts.left
    S.charts.leftForm
  obtain ⟨O, -, hcell⟩ := exists_outerOpening_algebraic_cellLast S
  refine ⟨buildData hf, hm,
    (buildData hf).n_le (Decision.Even.Open.leftClass_surj hd hS hp (buildData hf) hm), hm.2.2.2.1.trans hwt,
    ⟨{ raw := raw, finite := finite, conj := conj, keep := keep, roots := sqrts, pair := pair, S := S,
       M := ShoreMatrices.unitSeed M, hl := hl, hr := hr, xfer := xfer, lxfer := lxfer, d := d, O := O,
       cellLast := hcell, hw := unitSeed_w_mem M xfer (pow_pos (buildData hf).n_pos 4) sqrts }⟩⟩

/-- **The supply of the sorted odd branch at every candidate data, at the stable length of Step 5**: at a code of
the branch `sortedOdd` denoting a sheet of finite raw type, every candidate data `w` has positive order
`w.n ≤ c.rows`, and the branch is supplied at `w` within the integers `oddIntsCand paperLengthsP w.n c`. -/
theorem sortedOdd_supplyCandW_at (c : SheetCode) (S : EdgeProblem) (L : List ℝ)
    (hb : branchOf c = .sortedOdd) (hd : Denotes c S) (hS : S.IsSheet) (hF : S.FRT)
    (_ : SymPlGH.Decision.Compile.Bal.Described c S L) {w : PrimCert} (hw : CandidateData c S w) :
    w.n ≤ c.rows ∧ 0 < w.n ∧
      OddSupplyAtPW.{1, 0} (oddIntsCand paperLengthsP w.n c) (printedPeriodOf w.t) c w L := by
  cases S with
  | ordinary P =>
    exact absurd hd.1 (by simp [SymPlGH.Decision.Branch.ordinary_false_of_isSortedB
      (SymPlGH.Decision.Bounded.sorted_of_branch (.inl hb)), SymPlGH.Assembly.EdgeProblem.isOrdinary])
  | sorted F B =>
    obtain ⟨-, hp, hwt, hmom, hcexp, laws⟩ := hw
    obtain ⟨P, hm, hn, ht, ⟨X⟩⟩ := exists_oddRNatDatum_at hb hd hS hF hp hwt laws
    obtain ⟨cc, hcc, hcn⟩ := SymPlGH.Decision.Even.Cert.cycOf_n c w
    have : NeZero cc.2.2.1 := ⟨by rw [hcn, ← hm.2.2.1]; exact P.n_pos.ne'⟩
    refine ⟨?_, ?_, rnatOddSupplyAtCandW X hm hcc (hn.trans_eq hd.2.1.symm) ht hmom hcexp L⟩
    · rw [← hm.2.2.1]
      exact hn.trans_eq hd.2.1.symm
    · rw [← hm.2.2.1]
      exact P.n_pos

/-- **The supply of the sorted odd branch at every candidate data, at the lengths `paperLengthsP`**: at a code of
the branch `sortedOdd` denoting a sheet of finite raw type, the branch is supplied at every candidate data `w`
within the integers `oddIntsP paperLengthsP c` at the bound `oddGBP paperLengthsP (oddIntsP paperLengthsP c)`. -/
theorem sortedOdd_supplyP_at (c : SheetCode) (S : EdgeProblem) (L : List ℝ)
    (hb : branchOf c = .sortedOdd) (hd : Denotes c S) (hS : S.IsSheet) (hF : S.FRT)
    (_ : SymPlGH.Decision.Compile.Bal.Described c S L) {w : PrimCert} (hw : CandidateData c S w) :
    OddSupplyAtP.{1, 0} paperLengthsP (oddIntsP paperLengthsP c)
      (SymPlGH.Decision.Compile.Bal.OddCol.reqLenP paperLengthsP (oddIntsP paperLengthsP c))
      (SymPlGH.Decision.Compile.Bal.OddCol.oddGBP paperLengthsP (oddIntsP paperLengthsP c)) c w L := by
  cases S with
  | ordinary P =>
    exact absurd hd.1 (by simp [SymPlGH.Decision.Branch.ordinary_false_of_isSortedB
      (SymPlGH.Decision.Bounded.sorted_of_branch (.inl hb)), SymPlGH.Assembly.EdgeProblem.isOrdinary])
  | sorted F B =>
    obtain ⟨-, hp, hwt, hmom, hcexp, laws⟩ := hw
    obtain ⟨P, hm, hn, ht, ⟨X⟩⟩ := exists_oddRNatDatum_at hb hd hS hF hp hwt laws
    obtain ⟨cc, hcc, hcn⟩ := SymPlGH.Decision.Even.Cert.cycOf_n c w
    have : NeZero cc.2.2.1 := ⟨by rw [hcn, ← hm.2.2.1]; exact P.n_pos.ne'⟩
    exact (rnatOddSupplyAtP paperLengthsP_valid paperLengthsP_memValid) X hm hcc (hn.trans_eq hd.2.1.symm) ht hmom
      hcexp L

/-- **The candidate of the existing supply is candidate data**: at a code of the branch `sortedOdd` denoting a sheet
of finite raw type, some candidate data exist (Lemma 45.1(b)). -/
theorem exists_candidateData (c : SheetCode) (S : EdgeProblem) (hb : branchOf c = .sortedOdd) (hd : Denotes c S)
    (hS : S.IsSheet) (hF : S.FRT) : ∃ w, CandidateData c S w := by
  cases S with
  | ordinary P =>
    exact absurd hd.1 (by simp [SymPlGH.Decision.Branch.ordinary_false_of_isSortedB
      (SymPlGH.Decision.Bounded.sorted_of_branch (.inl hb)), SymPlGH.Assembly.EdgeProblem.isOrdinary])
  | sorted F B =>
    obtain ⟨w, hw, hp, ⟨hwt, hmom, hcexp⟩, laws⟩ :=
      exists_fullWitness hd hS hF (Decision.Bounded.sorted_of_branch (.inl hb))
    exact ⟨w, hw, hp, hwt, hmom, hcexp, laws⟩

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.PlainLengths

open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Compile.Bal.OddCol
open SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded
open SymPlGH.Algorithm.Language SymPlGH.Assembly
open SymPlGH.Evaluation.Odd.Record (CandidateData)

/-- The specification of Theorem 44.4 at the lengths `paperLengthsP` (`sortedOdd_soundComplete`). -/
abbrev paperSpec : BoundedSpec :=
  oddGSpec oddMoreW oddMoreW_computable
    (oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
      fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c))
    (oddCSizeP_computable paperLengthsP_valid paperLengthsP_memValid
      (oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
      (reqLenP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
      (oddGBP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid))

/-- **Theorem 44.4 at every candidate** (Section 44.1: the candidate data are fixed but arbitrary): at a code of the
sorted odd branch denoting a sheet of finite type, for every candidate data `w`, some shape with its grading part,
completed with the candidate `w`, is within the size bound of `sortedOdd_soundComplete`, valid, and has a true
sentence at the described numbers. -/
theorem sortedOdd_complete_at :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd →
      Denotes c S → S.IsSheet → S.FRT → Described c S L → ∀ w, CandidateData c S w →
      ∃ (s : Shape) (g : GPart), tyNorm paperSpec.cert ((s, g, w) : Shape × GPart × PrimCert) ≤ paperSpec.size c ∧
        paperSpec.valid c (paperSpec.fill (s, g, w)) = true ∧
        (paperSpec.sent c (paperSpec.fill (s, g, w))).Holds (envOf L) := by
  intro c S L hb hd hS hf hL w hw
  obtain ⟨hwc, hw1, -⟩ := hw.mem
  obtain ⟨C, _, _, _, _, _, _, d, rows, fin, Od, sums, Q, ι, _, o, _, hs, hsep, K, _, _, _, F, G, g, hg,
    hn, hk, hι, hw', hbr⟩ := SymPlGH.Evaluation.Odd.Record.sortedOdd_supplyP_at c S L hb hd hS hf hL hw
  obtain ⟨s, hnorm, hv, hsent⟩ := (oddShape_existsE_sumP paperLengthsP) pairNormST pairBndST pair_shapeDataBEsumT
    (oddIntsP paperLengthsP c) (reqLenP paperLengthsP (oddIntsP paperLengthsP c)) d rows fin Od sums Q o hs hsep F G
    hn hk hι hw' _ _ _ (tOf c w) L hbr
  simp only [Bool.and_eq_true] at hv
  refine ⟨s, g, ?_, ?_, zetaWrap_complete _ _ L hsent⟩
  · have hs' : tyNorm Prog.shapeT s ≤ pairNormST (reqLenP paperLengthsP (oddIntsP paperLengthsP c))
        (oddParamsP paperLengthsP (oddIntsP paperLengthsP c)) := hnorm
    have hwp := le_primSize hwc
    have e : tyNorm gCertT ((s, g, w) : Shape × GPart × PrimCert) =
        tyNorm Prog.shapeT s + (tyNorm gPartT g + tyNorm SymPlGH.Decision.Even.primCertT w) := rfl
    show tyNorm gCertT ((s, g, w) : Shape × GPart × PrimCert) ≤
      pairNormST (reqLenP paperLengthsP (oddIntsP paperLengthsP c))
        (oddParamsP paperLengthsP (oddIntsP paperLengthsP c)) +
        oddGBP paperLengthsP (oddIntsP paperLengthsP c) + primSize c
    omega
  · simp only [paperSpec, oddGSpec, gSpec, gValid, hw1, cycOf_complete c w, hv.1.1, hv.1.2, hv.2, Bool.and_self]

end SymPlGH.Paper.PlainLengths
