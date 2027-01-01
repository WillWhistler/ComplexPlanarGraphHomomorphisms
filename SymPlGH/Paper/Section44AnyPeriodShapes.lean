module

public import SymPlGH.Paper.Section44CandSupplyW
public import SymPlGH.Paper.Section44ShapesEveryCandidate
public import SymPlGH.Paper.Section44ShapesEveryPrinted
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsList
public import SymPlGH.Paper.Section44AnyPeriodWithinVB1Witness

/-!
# Theorem 44.4 at candidate data of any period

Candidate data (Section 42.1) are a choice of `(H, θ)` with an even period `N = N_odd 2^t`, any period of the choice,
with the factorization `H = X ⊗ C` and the factorization of the moments. A certificate `w` of Lemma 45.1 that passes the
check of exact arithmetic gives them (Lemma 45.1(b)); its exponents are listed in normal form, modulo `2^t` and one
for each of the `n` labels (`NormMoments`, `NormCExp`), and its choices have the laws of a choice of `(H, θ)` with the
period of `w` (`WitLaws`). `CandidateDataAny c S w` collects these, at every index `t` and every size of `w`.

* `rnatOddSupplyAtCandWAny`: the support pair of the odd replica supplies the sorted odd branch within the integers
  `candIntsAny c w` of the candidate, whose tag period is `2^(t+1)`;
* `sortedOdd_supplyCandW_atAny`: the supply at every candidate data;
* `theorem_44_4Any`: **Theorem 44.4 (shapes) at every candidate data**: some shape of the list of the valid shapes
  within the bounds for `w` has, completed, a true sentence.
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
open SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha
open SymPlGH.Decision.Run (SheetCode Denotes)
open SymPlGH.Decision.Branch (PrimaryData PrimCert CertMatches CycCode cycOf nuN primCands primaryCertFull)
open SymPlGH.Decision.Compile.Bal.OddCol (oddIntsCand oddFitsP_oddIntsCand)
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAtPW)
open SymPlGH.Decision.Compile.Bal.OddCol (printedPeriodOf)
open SymPlGH.Decision.Compile.Bal.OddCol (oddIntsP le_oddTableQ_oddIntsP oddIntsP_period oddIntsP_leaf_len
  oddIntsP_two_le oddFitsP_oddIntsP oddIntsP_computable oddGBP_oddIntsP_computable litQ_eq_of_cert cexpTable_hadamard
  sortIota sortIota_boxed sortIota_iso leafWordD encVec litC NormMoments NormCExp oddGBP length_oddGens_le)
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAtP oddGSpec oddMoreW oddMoreW_computable oddCSizeP
  oddCSizeP_computable sortedOdd_soundComplete_of_supplyP)
open SymPlGH.Decision.Arithmetic (sortedLam sortedLam_coprime sortedLam_pos detectsTorsion_sortedLam)
open PlanarCounting.Statement (ExactFieldPresentation)

open SymPlGH.Decision.Loops.Cut (OddLengths PlainLengths paperLengthsP paperLengthsP_valid paperLengthsP_memValid)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B}

set_option hygiene false in
local notation "GWX" => ReadWords.functor (ReadWords.extRead (pairAct X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl
  X.pass_ar X.pass_l1 X.pass_lv X.pass_al X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots
  (oddReplica P) X.finite) (X.M.pairFam X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_dr X.pass_al X.pass_ar X.pass_l1
  X.pass_lv X.pass_r1 X.pass_rv).toShores.read)

set_option hygiene false in
local notation "ExtX" => famExt X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv
  X.pass_al X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.lastCell

set_option hygiene false in
local notation "EncX" => famEnc X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv X.pass_al
  X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.lastCell
  (oddRepNum (cc_n_eq hm hcc))

set_option hygiene false in
local notation "NatX" => famNatRec F X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv
  X.pass_al X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.lastCell

set_option hygiene false in
local notation "Rl" => FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)

set_option hygiene false in
local notation "SortX" => oddSortLetter (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hm hcc) (oddRight_dvd hm hcc) (false, 0)

set_option hygiene false in
local notation "T₀" => List.replicate (2 * 2 ^ (cc.1 + 1)) false

set_option hygiene false in
local notation "XF" => (⟨oddReplicaFrame P⟩ : FramedAt (P.n ^ 4))

set_option hygiene false in
local notation "DrX" => (FramedAt.cast hlit (XF)).D

set_option hygiene false in
local notation "ℓX" => castLetter hlit (XF) (localPalette_oddReplica P) (SortX)

set_option hygiene false in
local notation "TX" => castTheta hlit (XF) (localPalette_oddReplica P) (thetaData (oddReplica P)
  OddRNatDatum.colours_pos)

section Lengths

open SymPlGH.Paper.PrintedRows (candIntsAny oddIntsAt)

/-- The integers of the candidate fit the odd column supply. -/
theorem oddFitsP_candIntsAny {c : SheetCode} {w : PrimCert} (hn : w.n ≤ c.rows) :
    SymPlGH.Decision.Compile.Bal.OddCol.OddFitsP paperLengthsP (candIntsAny c w) where
  cnt_le := SymPlGH.Decision.Compile.Bal.OddCol.maxUpTo_mono _ hn
  litN_le := SymPlGH.Decision.Compile.Bal.OddCol.maxUpTo_mono _ hn
  extraN_le := SymPlGH.Decision.Compile.Bal.OddCol.maxUpTo_mono _ hn

/-- **The supply of the sorted odd branch at the candidate, at any index**: at a certificate describing the outcome
`P`, with normalized moments and two-power table, whose cyclic datum has at most `c.rows` colours, the support pair of
the odd replica supplies the branch within the integers `candIntsAny c w` of the candidate, of tag period `2^(t+1)`. -/
theorem rnatOddSupplyAtCandWAny (X : OddRNatDatum P) {c : SheetCode} {w : PrimCert} (hm : CertMatches w P)
    {cc : CycCode} [NeZero cc.2.2.1] (hcc : cycOf c w = some cc) (hrows : P.n ≤ c.rows)
    (hmom : NormMoments w) (hcexp : NormCExp w) (L : List ℝ) :
    OddSupplyAtPW.{1, 0} (candIntsAny c w) (printedPeriodOf w.t) c w L := by
  have hq : P.n ^ 4 ≤ SymPlGH.Decision.Compile.Bal.oddTableQ (candIntsAny c w).1 (candIntsAny c w).2.1 := by
    show P.n ^ 4 ≤ w.n ^ 4
    rw [hm.2.2.1]
  have hlit : P.n ^ 4 = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc := (litQ_eq_of_cert hcc hm).symm
  have hq₀ : P.n ^ (3 + 1) = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc := hlit
  have : NeZero P.n := ⟨P.n_pos.ne'⟩
  have h3 : Nat.Coprime 3 (2 ^ (P.t + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  have hev : Even (2 ^ (P.t + 1)) := Nat.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩
  have hhx : (oddReplica P).tagPeriod = (candIntsAny c w).2.1 := by
    show 2 ^ (P.t + 1) = 2 ^ (w.t + 1)
    rw [hm.2.2.2.1]
  have hper : (candIntsAny c w).2.1 = 2 ^ (cc.1 + 1) := by
    show 2 ^ (w.t + 1) = _
    rw [(SymPlGH.Decision.Compile.Bal.OddCol.cycOf_eq hcc).1]
  have hwn : w.n ≤ (candIntsAny c w).1 := le_rfl
  have hwr : w.n ≤ c.rows := by
    rw [← hm.2.2.1]
    exact hrows
  have hct : cc.1 = w.t := (SymPlGH.Decision.Compile.Bal.OddCol.cycOf_eq hcc).1
  rw [← hct]
  exact pairOddSupplyAtPW F X.M X.xfer X.d X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv
      X.pass_al
    X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.lastSlotL X.lastSlotL_spec
    X.lastSlotR X.lastSlotR_spec X.hw X.cornerV_proj X.lastCell X.lxfer (candIntsAny c w) cc L hcc
    (oddRepNum (cc_n_eq hm hcc)) (fun ρ => famLeafLit_mem X hm hcc F ρ) hq hhx (sortIota_boxed cc)
    (sortIota_iso (cexpTable_hadamard hcc hm)) (DrX) (TX)
    (castMirror hlit (XF) (localPalette_oddReplica P) (Classical.choice (exists_localComplexMirror (oddReplica P))))
    (ℓX) (castLetter_fst hlit (XF) (localPalette_oddReplica P) (SortX)) (rnat_chart X hm hcc hlit)
    P.n hm.2.2.1 P.frame P.cyclic X.raw P.cyclic.tagPeriod P.cyclic.rootsAt hev
    sortedLam (detectsTorsion_sortedLam P.cyclic.tag_period_positive hev h3) (sortedLam_coprime h3) sortedLam_pos hq₀
    (rnatRep hlit hq₀) hper (fun ρ => by
      show _ ≤ 3 * 2 ^ (w.t + 1)
      rw [← (SymPlGH.Decision.Compile.Bal.OddCol.cycOf_eq hcc).1]
      exact SymPlGH.Decision.Compile.Bal.OddCol.leafWordD_length_le cc ρ)
    (by show 2 ≤ 3 * 2 ^ (w.t + 1); have := Nat.one_le_two_pow (n := w.t + 1); omega) X.rank_pos hmom hwn hcexp
    (length_oddGens_le hmom hwn hcc hper.symm) (oddFitsP_candIntsAny hwr)
    (by show 3 * 2 ^ (w.t + 1) = 3 * 2 ^ (cc.1 + 1); rw [hct])
    (show 0 < w.n from hm.2.2.1 ▸ P.n_pos) rfl

end Lengths

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Assembly
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Compile.Bal.OddCol (NormMoments NormCExp oddIntsCand oddIntsP printedPeriodOf)
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAtPW OddSupplyAtP)
open SymPlGH.Decision.Loops.Cut (PlainLengths paperLengthsP paperLengthsP_valid paperLengthsP_memValid)

/-- **Candidate data** (Section 42.1) given by a certificate `w`: a candidate of Lemma 45.1(b) that passes the check of
exact arithmetic, at any index `t` and of any size, with its exponents in normal form and, at a sorted sheet, with the
laws of a choice of `(H, θ)` with the period of `w` (`WitLaws` at every reading of its shape). -/
def CandidateDataAny (c : SheetCode) : EdgeProblem → PrimCert → Prop
  | .ordinary _, w => primaryCertFull c w = true ∧ NormMoments w ∧ NormCExp w
  | .sorted (l := l) (r := r) _ B, w => primaryCertFull c w = true ∧ NormMoments w ∧ NormCExp w ∧
      ∀ h : ShapeOK w l r, WitLaws B (toIn h)

/-- The candidate data of the bounded list at the index `t = ν₂(N)` are candidate data. -/
theorem CandidateData.any {c : SheetCode} {S : EdgeProblem} {w : PrimCert} (h : CandidateData c S w) :
    CandidateDataAny c S w := by
  cases S with
  | ordinary P => exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | sorted F B => exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **The datum of the odd branch at every candidate data** (Theorem 11.1(b), Section 44.2): at a code of the branch
`sortedOdd` denoting a sheet of finite raw type, a passing candidate whose choices have the laws of a choice of
`(H, θ)` with the period `N`, at any index `t`, describes an outcome with at most `l` colours of its cyclic
datum whose odd replica carries the datum of the odd branch. -/
theorem exists_oddRNatDatum_atAny {c : SheetCode} (hb : branchOf c = .sortedOdd) (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet) (hFRT : (EdgeProblem.sorted F B).FRT) {w : PrimCert}
    (hp : primaryCertFull c w = true) (laws : ∀ h : ShapeOK w l r, WitLaws B (toIn h)) :
    ∃ P : PrimaryData F B, CertMatches w P ∧ P.n ≤ l ∧ P.t = w.t ∧ Nonempty (OddRNatDatum P) := by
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
    (buildData hf).n_le (Decision.Even.Open.leftClass_surj hd hS hp (buildData hf) hm), hm.2.2.2.1,
    ⟨{ raw := raw, finite := finite, conj := conj, keep := keep, roots := sqrts, pair := pair, S := S,
       M := ShoreMatrices.unitSeed M, hl := hl, hr := hr, xfer := xfer, lxfer := lxfer, d := d, O := O,
       cellLast := hcell, hw := unitSeed_w_mem M xfer (pow_pos (buildData hf).n_pos 4) sqrts }⟩⟩

/-- **The supply of the sorted odd branch at every candidate data, at any index**: at a code of the branch `sortedOdd`
denoting a sheet of finite raw type, every candidate data `w` has positive order `w.n ≤ c.rows`, and the branch is
supplied at `w` within the integers `candIntsAny c w` of the candidate. -/
theorem sortedOdd_supplyCandW_atAny (c : SheetCode) (S : EdgeProblem) (L : List ℝ)
    (hb : branchOf c = .sortedOdd) (hd : Denotes c S) (hS : S.IsSheet) (hF : S.FRT)
    (_ : SymPlGH.Decision.Compile.Bal.Described c S L) {w : PrimCert} (hw : CandidateDataAny c S w) :
    w.n ≤ c.rows ∧ 0 < w.n ∧
      OddSupplyAtPW.{1, 0} (SymPlGH.Paper.PrintedRows.candIntsAny c w) (printedPeriodOf w.t) c w L := by
  cases S with
  | ordinary P =>
    exact absurd hd.1 (by simp [SymPlGH.Decision.Branch.ordinary_false_of_isSortedB
      (SymPlGH.Decision.Bounded.sorted_of_branch (.inl hb)), SymPlGH.Assembly.EdgeProblem.isOrdinary])
  | sorted F B =>
    obtain ⟨hp, hmom, hcexp, laws⟩ := hw
    obtain ⟨P, hm, hn, -, ⟨X⟩⟩ := exists_oddRNatDatum_atAny hb hd hS hF hp laws
    obtain ⟨cc, hcc, hcn⟩ := SymPlGH.Decision.Even.Cert.cycOf_n c w
    have : NeZero cc.2.2.1 := ⟨by rw [hcn, ← hm.2.2.1]; exact P.n_pos.ne'⟩
    refine ⟨?_, ?_, rnatOddSupplyAtCandWAny X hm hcc (hn.trans_eq hd.2.1.symm) hmom hcexp L⟩
    · rw [← hm.2.2.1]
      exact hn.trans_eq hd.2.1.symm
    · rw [← hm.2.2.1]
      exact P.n_pos

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.Run
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.RealTest
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Record (CandidateData CandidateDataAny)

/-- **The rows of the layout have at most `n₀` terms** (Table 45.bounds, Step 3: `n₀ = n_rep`): at a certificate
with `1 ≤ t` and `0 < n`, one more than the number of the leaves of the table is at most `n_rep`. -/
theorem oddLeafN_succ_le_nRepAny {c : SheetCode} {w : PrimCert} (ht : 1 ≤ w.t) (hn : 0 < w.n) :
    OddCol.oddLeafN (candIntsAny c w) + 1 ≤ nRep w.n (printedPeriod w) := by
  refine leafN_succ_le_nRep (x := candIntsAny c w) (δ := printedPeriod w) hn ?_ ?_
  · rw [OddCol.printedPeriod_eq]
    by_cases h1 : w.t = 1
    · refine ⟨2, le_rfl, ?_⟩
      unfold OddCol.printedPeriodOf
      rw [h1]
      rfl
    · refine ⟨w.t, by omega, ?_⟩
      unfold OddCol.printedPeriodOf
      split_ifs with h
      · exact absurd ((OddCol.two_pow_eq_two_iff w.t).1 h) h1
      · rfl
  · show 2 ^ (w.t + 1) ≤ 2 * printedPeriod w
    rw [OddCol.printedPeriod_eq]
    by_cases h1 : w.t = 1
    · unfold OddCol.printedPeriodOf
      rw [h1]
      norm_num
    · exact (OddCol.period_eq_two_mul h1).le

/-- **The rows of a shape within the bounds have at most `n₀ = n_rep` terms** at a certificate with
`1 ≤ t` and `0 < n`. -/
theorem rowTerms_le_nRepAny {c : SheetCode} {s : Shape} {g : GPart} {w : PrimCert} (hW : PrintedWithinAny c (s, g, w))
    (ht : 1 ≤ w.t) (hn : 0 < w.n) {lay : Cols.ColsLayout}
    (hl : s.layout Cols.ColsLayout = some lay) : ∀ r ∈ lay.2.2.2.2, r.2.2.length ≤ nRep w.n (printedPeriod w) := by
  obtain ⟨lay', hl', hV⟩ := hW.2.1
  obtain rfl : lay' = lay := Option.some.inj (hl'.symm.trans hl)
  exact fun r hr => ((hV.layRows.2 r hr).1).trans (oddLeafN_succ_le_nRepAny ht hn)

/-- **Theorem 44.4 (shapes), at every candidate data of any period** (Section 44.1: the candidate data are fixed but
arbitrary): at a code of the sorted odd branch denoting a sheet of finite type, for every candidate data `w`, at any
index `t` and of any size, some shape of the list of the valid shapes within the bounds for `w` (rows 13 to 26 of
Table 45.bounds at the order and the period of `w`, (VB1) to (VB5) of Section 41.4) has, completed, a true sentence at
the described numbers; each row of its layout has at most `n₀ = n_rep` terms. -/
theorem theorem_44_4Any :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd → Denotes c S → S.IsSheet →
      S.FRT → Described c S L → ∀ w, CandidateDataAny c S w → ∃ y ∈ printedListAny c w,
        PrintedWithinAny c (y.1, y.2, w) ∧ oddSpecP.valid c (oddSpecP.fill (y.1, y.2, w)) = true ∧
        (oddSpecP.sent c (oddSpecP.fill (y.1, y.2, w))).Holds (envOf L) ∧
        ∃ lay, y.1.layout Cols.ColsLayout = some lay ∧
          ∀ r ∈ lay.2.2.2.2, r.2.2.length ≤ nRep w.n (printedPeriod w) := by
  intro c S L hb hd hS hf hL w hw
  have hw1 : primaryCertFull c w = true := by
    cases S with
    | ordinary P => exact hw.1
    | sorted F B => exact hw.1
  obtain ⟨-, hn, hsup⟩ := SymPlGH.Evaluation.Odd.Record.sortedOdd_supplyCandW_atAny c S L hb hd hS hf hL hw
  obtain ⟨⟨s, g, w'⟩, hx, hR, hW, hv, hs⟩ := theorem44ShapesPrinted_complete_vb1_atAny c w L hw1 hn hsup
  obtain rfl : w' = w := hx
  have hP : PrintedWithinAny c (s, g, w') := ⟨(printedRowsCert_fill _).1 hR, hW, reductionsVB5 _⟩
  have ht : 1 ≤ w'.t := by
    simp only [primaryCertFull, primaryCert, Bool.and_eq_true] at hw1
    exact ((twoPowB_iff w').1 hw1.1.2).1
  obtain ⟨lay, hl, -⟩ := hP.2.1
  exact ⟨(s, g), (mem_printedListAny c w' s g).2 ⟨hv, hP⟩, hP, hv, hs, lay, hl, rowTerms_le_nRepAny hP ht hn hl⟩

end SymPlGH.Paper.PrintedRows
