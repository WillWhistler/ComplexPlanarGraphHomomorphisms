module

public import SymPlGH.Paper.Section44PairSupplyW
public import SymPlGH.Paper.Section44CandidateOrder

/-!
# The canonical certificate supplies the sorted odd branch at the stable length of Step 5 (Theorem 44.4)

`rnatOddSupplyAtCand` and `sortedOdd_supplyCand` with the listed data at the stable length of
Step 5, at the period `printedPeriodOf w.t` of the candidate (`rnatOddSupplyAtCandW`,
`sortedOdd_supplyCandW`).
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

open SymPlGH.Decision.Compile.Bal.OddCol (oddIntsCand oddFitsP_oddIntsCand)


/-- **The supply of the sorted odd branch at the order of the candidate, at the stable length of Step 5**
(Section 44.1): at a
certificate describing the outcome `P`, with normalized moments and two-power table, whose cyclic
datum has at most `c.rows` colours and index `ν₂(N)`, the support pair of the odd replica supplies
the branch within the integers `oddIntsCand paperLengthsP w.n c`, whose chains number `q = n⁴` for the order
`n = w.n` of the candidate. -/
theorem rnatOddSupplyAtCandW (X : OddRNatDatum P) {c : SheetCode} {w : PrimCert} (hm : CertMatches w P)
    {cc : CycCode} [NeZero cc.2.2.1] (hcc : cycOf c w = some cc) (hrows : P.n ≤ c.rows) (ht : P.t = nuN c)
    (hmom : NormMoments w) (hcexp : NormCExp w) (L : List ℝ) :
    OddSupplyAtPW.{1, 0} (oddIntsCand paperLengthsP w.n c) (printedPeriodOf w.t) c w L := by
  have hq : P.n ^ 4 ≤ SymPlGH.Decision.Compile.Bal.oddTableQ (oddIntsCand paperLengthsP w.n c).1 (oddIntsCand paperLengthsP w.n c).2.1 := by
    show P.n ^ 4 ≤ w.n ^ 4
    rw [hm.2.2.1]
  have hwt : w.t = nuN c := hm.2.2.2.1.symm.trans ht
  have hlit : P.n ^ 4 = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc := (litQ_eq_of_cert hcc hm).symm
  have hq₀ : P.n ^ (3 + 1) = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc := hlit
  have : NeZero P.n := ⟨P.n_pos.ne'⟩
  have h3 : Nat.Coprime 3 (2 ^ (P.t + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  have hev : Even (2 ^ (P.t + 1)) := Nat.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩
  have hhx : (oddReplica P).tagPeriod = (oddIntsCand paperLengthsP w.n c).2.1 := by
    show 2 ^ (P.t + 1) = 2 ^ (nuN c + 1)
    rw [ht]
  have hper := (oddIntsP_period paperLengthsP) hcc hwt
  have hwn : w.n ≤ (oddIntsCand paperLengthsP w.n c).1 := le_rfl
  have hwr : w.n ≤ c.rows := by
    rw [← hm.2.2.1]
    exact hrows
  have hct : cc.1 = w.t := (SymPlGH.Decision.Compile.Bal.OddCol.cycOf_eq hcc).1
  rw [← hct]
  exact pairOddSupplyAtPW F X.M X.xfer X.d X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv
      X.pass_al
    X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.lastSlotL X.lastSlotL_spec
    X.lastSlotR X.lastSlotR_spec X.hw X.cornerV_proj X.lastCell X.lxfer (oddIntsCand paperLengthsP w.n c) cc L hcc
    (oddRepNum (cc_n_eq hm hcc)) (fun ρ => famLeafLit_mem X hm hcc F ρ) hq hhx (sortIota_boxed cc)
    (sortIota_iso (cexpTable_hadamard hcc hm)) (DrX) (TX)
    (castMirror hlit (XF) (localPalette_oddReplica P) (Classical.choice (exists_localComplexMirror (oddReplica P))))
    (ℓX) (castLetter_fst hlit (XF) (localPalette_oddReplica P) (SortX)) (rnat_chart X hm hcc hlit)
    P.n hm.2.2.1 P.frame P.cyclic X.raw P.cyclic.tagPeriod P.cyclic.rootsAt hev
    sortedLam (detectsTorsion_sortedLam P.cyclic.tag_period_positive hev h3) (sortedLam_coprime h3) sortedLam_pos hq₀
    (rnatRep hlit hq₀) hper ((oddIntsP_leaf_len paperLengthsP) hcc hwt) ((oddIntsP_two_le paperLengthsP) c) X.rank_pos hmom hwn hcexp
    (length_oddGens_le hmom hwn hcc hper.symm) (oddFitsP_oddIntsCand paperLengthsP hwr)
    (by show 3 * 2 ^ (nuN c + 1) = 3 * 2 ^ (cc.1 + 1); rw [hct, hwt]) (hm.2.2.1 ▸ P.n_pos) rfl

/-- **The canonical certificate supplies the sorted odd branch at the order of its candidate, at the stable
length of Step 5**: at a
code of the branch `sortedOdd` denoting a sheet of finite raw type, the certificate of the choices is
a candidate passing the full check, of positive order `w.n ≤ c.rows`, at which the branch is supplied within
the integers `oddIntsCand paperLengthsP w.n c`. -/
theorem sortedOdd_supplyCandW (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .sortedOdd) (hd : Denotes c S) (hS : S.IsSheet) (hF : S.FRT)
    (_ : SymPlGH.Decision.Compile.Bal.Described c S L) :
    ∃ w ∈ primCands c, primaryCertFull c w = true ∧ w.n ≤ c.rows ∧ 0 < w.n ∧
      OddSupplyAtPW.{1, 0} (oddIntsCand paperLengthsP w.n c) (printedPeriodOf w.t) c w L := by
  cases S with
  | ordinary P =>
    exact absurd hd.1 (by simp [SymPlGH.Decision.Branch.ordinary_false_of_isSortedB
      (SymPlGH.Decision.Bounded.sorted_of_branch (.inl hb)), SymPlGH.Assembly.EdgeProblem.isOrdinary])
  | sorted F B =>
    obtain ⟨w, hw, hp, hmom, hcexp, P, hm, hn, ht, ⟨X⟩⟩ := exists_oddRNatDatum hb hd hS hF
    obtain ⟨cc, hcc, hcn⟩ := SymPlGH.Decision.Even.Cert.cycOf_n c w
    have : NeZero cc.2.2.1 := ⟨by rw [hcn, ← hm.2.2.1]; exact P.n_pos.ne'⟩
    refine ⟨w, hw, hp, ?_, ?_, rnatOddSupplyAtCandW X hm hcc (hn.trans_eq hd.2.1.symm) ht hmom hcexp L⟩
    · rw [← hm.2.2.1]
      exact hn.trans_eq hd.2.1.symm
    · rw [← hm.2.2.1]
      exact P.n_pos

end Lengths

end SymPlGH.Evaluation.Odd.Record
