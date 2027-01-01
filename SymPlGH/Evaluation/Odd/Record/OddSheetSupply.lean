module

public import SymPlGH.Evaluation.Odd.Record.PairOddSupply
public import SymPlGH.Evaluation.Odd.Record.FamNatChart
public import SymPlGH.Evaluation.Odd.Record.LeafLitFinal
public import SymPlGH.Evaluation.Odd.Record.OddRNatDatum
public import SymPlGH.Decision.Compile.Bal.OddCol.OddInts
public import SymPlGH.Decision.Compile.Bal.Graded.OddComplete
public import SymPlGH.Decision.ReplicaDatum.MixedCyclic
public import SymPlGH.Evaluation.Odd.Typed.Cyclic
public import SymPlGH.Decision.Even.CertCyc
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The supply of the sorted odd branch at every sheet (Section 44 and Theorem 45.2)

Section 44 (the replica and the neutral pair criterion of Section 41, with the support pair of Lemma 15.5 taken
at the replica), with Theorem 45.2.

* `OddRNatDatum.rank_pos`: **the reference of the joint old opening of the datum is nonzero** (`SlotResolution.pos`),
  so the corner `V = 1` has positive rank;
* `rnatOddSupplyAt`: **the supply of the sorted odd branch at the datum of the odd branch at a sheet**, within the
  integers `oddInts c` at the bound `oddGB (oddInts c)`: `pairOddSupplyAt` at the support pair of the odd replica,
  with the literal states of the leaf rows (`famLeafLit_mem`), the sort encodings of the cyclic datum, the typed
  letters of the replica with the chart of the tested word (`famNatRec_chart`), the mixed replica of the cyclic
  datum at the sorted digit exponents and the integers of the code (`oddInts_period`, `oddInts_leaf_len`,
  `oddFits_oddInts`);
* `sortedOdd_supply`: at a code of the branch `sortedOdd` denoting a sheet of finite raw type, the canonical
  certificate passes the full check and supplies the branch (`exists_oddRNatDatum`);
* `sortedOdd_soundComplete`: **the bounded specification of the sorted odd branch is sound and complete**
  (`sortedOdd_soundComplete_of_supply` at `oddInts` and `oddGB`).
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
open SymPlGH.Decision.Compile.Bal.OddCol (oddInts le_oddTableQ_oddInts oddInts_period oddInts_leaf_len
  oddInts_two_le oddFits_oddInts oddInts_computable oddGB_oddInts_computable litQ_eq_of_cert cexpTable_hadamard
  sortIota sortIota_boxed sortIota_iso leafWordD encVec litC NormMoments NormCExp oddGB length_oddGens_le)
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAt oddGSpec oddMoreW oddMoreW_computable oddCSize
  oddCSize_computable sortedOdd_soundComplete_of_supply)
open SymPlGH.Decision.Arithmetic (sortedLam sortedLam_coprime sortedLam_pos detectsTorsion_sortedLam)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace OddRNatDatum

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B}
  (X : OddRNatDatum P)

/-- **The reference of the joint old opening of the datum is nonzero** (Lemma 13.28): every code has as many slots as
classes, so the regular range of the slot resolution is nonzero. This is the positive rank of the corner `V = 1`. -/
theorem rank_pos : 0 < X.O.k := CodeFamily.SlotResolution.pos _ X.O.res X.O.full

end OddRNatDatum

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B}

open scoped Notation.GWX_ExtX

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

open scoped Notation.T₀

set_option hygiene false in
local notation "XF" => (⟨oddReplicaFrame P⟩ : FramedAt (P.n ^ 4))

set_option hygiene false in
local notation "DrX" => (FramedAt.cast hlit (XF)).D

set_option hygiene false in
local notation "ℓX" => castLetter hlit (XF) (localPalette_oddReplica P) (SortX)

set_option hygiene false in
local notation "TX" => castTheta hlit (XF) (localPalette_oddReplica P) (thetaData (oddReplica P)
  OddRNatDatum.colours_pos)

/-- **The chart of the tested word at the datum of the odd branch, on the colours of the literals** (Section 44):
`famNatRec_chart` read on `litQ cc = n^4` colours (`chart_cast`). -/
theorem rnat_chart (X : OddRNatDatum P) {c : SheetCode} {w : PrimCert} (hm : CertMatches w P)
    {cc : CycCode} [NeZero cc.2.2.1] (hcc : cycOf c w = some cc)
    (hlit : P.n ^ 4 = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc) :
    ∀ u ∈ (NatX) (T₀),
      ∃ φ ∈ (typedAlphabet (DrX).residuePalette (DrX).presentation.field.complexEmbedding).homSpan .empty
          (.tensor (.letter (ℓX)) (.letter (ℓX))),
        SymPlGH.Decision.Diagram.flat (C := litC cc) 2 0 (fun ys _ => star (encVec (GWX) (ExtX) (EncX) (T₀)
          fun r _ => if r = SymPlGH.Decision.Diagram.idx (ys.flatMap (List.replicate (2 ^ (cc.1 + 1)))) then 1
            else 0) ⬝ᵥ u) =
        SymPlGH.Decision.Compile.matFM (dim := fun _ => SymPlGH.Decision.Compile.Bal.OddCol.litQ cc) (X := .empty)
          (Y := (pinLetters (TX)).realization.realize (.tensor (.letter (ℓX)) (.letter (ℓX))))
          ((pinLetters (TX)).realization.chart (.tensor (.letter (ℓX)) (.letter (ℓX))) * φ) :=
  chart_cast hlit (XF) (localPalette_oddReplica P) (thetaData (oddReplica P) OddRNatDatum.colours_pos) (SortX)
    ((NatX) (T₀) : Set _)
    (fun _ u => SymPlGH.Decision.Diagram.flat (C := litC cc) 2 0 (fun ys _ => star (encVec (GWX) (ExtX) (EncX)
      (T₀) fun r _ => if r = SymPlGH.Decision.Diagram.idx (ys.flatMap (List.replicate (2 ^ (cc.1 + 1)))) then 1
        else 0) ⬝ᵥ u))
    (famNatRec_chart X F hm hcc)

/-- **The mixed replica of the cyclic datum at the sorted digit exponents, on the colours of the literals**
(Section 41): the replica of `mixedReplicaAtRoots_spec` read on `litQ cc = n^4` colours (`castRep`). -/
noncomputable def rnatRep {cc : CycCode} (hlit : P.n ^ 4 = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc)
    (hq₀ : P.n ^ (3 + 1) = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc) :
    SymPlGH.Decision.ReplicaDatum.MixedReplicaOver P.frame (DrX) (fun i => sortedLam (Fin.rev i)) hq₀ :=
  castRep hlit (XF) rfl hq₀ (Classical.choice (P.cyclic.mixedReplicaAtRoots_spec (by norm_num) oddLam
    (oddLam_coprime_tagPeriod P) oddLam_ne).2.2.2.2.2.2.2.2.2.2.2.2)

/-- **The supply of the sorted odd branch at the datum of the odd branch at a sheet** (Section 44 and
Theorem 45.2): at a certificate describing the outcome `P`, with normalized moments and two-power table,
whose cyclic datum has at most `c.rows` colours and index `ν₂(N)`, the support pair of the odd replica supplies the
branch within the integers `oddInts c` at the bound `oddGB (oddInts c)` (`pairOddSupplyAt` at the fields of `X`). -/
theorem rnatOddSupplyAt (X : OddRNatDatum P) {c : SheetCode} {w : PrimCert} (hm : CertMatches w P)
    {cc : CycCode} [NeZero cc.2.2.1] (hcc : cycOf c w = some cc) (hrows : P.n ≤ c.rows) (ht : P.t = nuN c)
    (hmom : NormMoments w) (hcexp : NormCExp w) (L : List ℝ) :
    OddSupplyAt.{1, 0} (oddInts c) (SymPlGH.Decision.Compile.Bal.OddCol.reqLenLib (oddInts c)) (oddGB (oddInts c)) c w L := by
  have hq : P.n ^ 4 ≤ SymPlGH.Decision.Compile.Bal.oddTableQ (oddInts c).1 (oddInts c).2.1 :=
    le_oddTableQ_oddInts hrows
  have hwt : w.t = nuN c := hm.2.2.2.1.symm.trans ht
  have hlit : P.n ^ 4 = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc := (litQ_eq_of_cert hcc hm).symm
  have hq₀ : P.n ^ (3 + 1) = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc := hlit
  have : NeZero P.n := ⟨P.n_pos.ne'⟩
  have h3 : Nat.Coprime 3 (2 ^ (P.t + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  have hev : Even (2 ^ (P.t + 1)) := Nat.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩
  have hhx : (oddReplica P).tagPeriod = (oddInts c).2.1 := by
    show 2 ^ (P.t + 1) = 2 ^ (nuN c + 1)
    rw [ht]
  have hper := oddInts_period hcc hwt
  have hwn : w.n ≤ (oddInts c).1 := hm.2.2.1 ▸ hrows
  exact pairOddSupplyAt F X.M X.xfer X.d X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv X.pass_al
    X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.lastSlotL X.lastSlotL_spec
    X.lastSlotR X.lastSlotR_spec X.hw X.cornerV_proj X.lastCell X.lxfer (oddInts c) cc L hcc
    (oddRepNum (cc_n_eq hm hcc)) (fun ρ => famLeafLit_mem X hm hcc F ρ) hq hhx (sortIota_boxed cc)
    (sortIota_iso (cexpTable_hadamard hcc hm)) (DrX) (TX)
    (castMirror hlit (XF) (localPalette_oddReplica P) (Classical.choice (exists_localComplexMirror (oddReplica P))))
    (ℓX) (castLetter_fst hlit (XF) (localPalette_oddReplica P) (SortX)) (rnat_chart X hm hcc hlit)
    P.n hm.2.2.1 P.frame P.cyclic X.raw P.cyclic.tagPeriod P.cyclic.rootsAt hev
    sortedLam (detectsTorsion_sortedLam P.cyclic.tag_period_positive hev h3) (sortedLam_coprime h3) sortedLam_pos hq₀
    (rnatRep hlit hq₀) hper (oddInts_leaf_len hcc hwt) (oddInts_two_le c) X.rank_pos hmom hwn hcexp
    (length_oddGens_le hmom hwn hcc hper.symm) (oddFits_oddInts c)

/-- **The canonical certificate supplies the sorted odd branch** (Section 44 and Theorem 45.2): at a code of the
branch `sortedOdd` denoting a sheet of finite raw type, the certificate of the choices of Lemma 45.1 is a candidate
passing the full check at which the branch is supplied within the integers `oddInts c` at the bound
`oddGB (oddInts c)`. -/
theorem sortedOdd_supply (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .sortedOdd) (hd : Denotes c S) (hS : S.IsSheet) (hF : S.FRT)
    (_ : SymPlGH.Decision.Compile.Bal.Described c S L) :
    ∃ w ∈ primCands c, primaryCertFull c w = true ∧
      OddSupplyAt.{1, 0} (oddInts c) (SymPlGH.Decision.Compile.Bal.OddCol.reqLenLib (oddInts c)) (oddGB (oddInts c)) c w L := by
  cases S with
  | ordinary P =>
    exact absurd hd.1 (by simp [SymPlGH.Decision.Branch.ordinary_false_of_isSortedB
      (SymPlGH.Decision.Bounded.sorted_of_branch (.inl hb)), SymPlGH.Assembly.EdgeProblem.isOrdinary])
  | sorted F B =>
    obtain ⟨w, hw, hp, hmom, hcexp, P, hm, hn, ht, ⟨X⟩⟩ := exists_oddRNatDatum hb hd hS hF
    obtain ⟨cc, hcc, hcn⟩ := SymPlGH.Decision.Even.Cert.cycOf_n c w
    have : NeZero cc.2.2.1 := ⟨by rw [hcn, ← hm.2.2.1]; exact P.n_pos.ne'⟩
    exact ⟨w, hw, hp, rnatOddSupplyAt X hm hcc (hn.trans_eq hd.2.1.symm) ht hmom hcexp L⟩

/-- **The bounded specification of the sorted odd branch is sound and complete**
(Theorems 44.2 and 44.4): the specification of the graded odd branch at the integers `oddInts` and
the bound `oddGB` (`hsoS`, `hsoC`). -/
theorem sortedOdd_soundComplete :
    SymPlGH.Decision.Bounded.BranchSoundBP (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSize oddInts (fun c => SymPlGH.Decision.Compile.Bal.OddCol.reqLenLib (oddInts c)) fun c => oddGB (oddInts c))
        (oddCSize_computable oddInts_computable
          (SymPlGH.Decision.Compile.Bal.OddCol.reqLenLib_computable.comp oddInts_computable)
          oddGB_oddInts_computable))
      .sortedOdd ∧
    SymPlGH.Decision.Bounded.BranchCompleteB (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSize oddInts (fun c => SymPlGH.Decision.Compile.Bal.OddCol.reqLenLib (oddInts c)) fun c => oddGB (oddInts c))
        (oddCSize_computable oddInts_computable
          (SymPlGH.Decision.Compile.Bal.OddCol.reqLenLib_computable.comp oddInts_computable)
          oddGB_oddInts_computable))
      .sortedOdd :=
  sortedOdd_soundComplete_of_supply oddInts_computable
    (SymPlGH.Decision.Compile.Bal.OddCol.reqLenLib_computable.comp oddInts_computable) oddGB_oddInts_computable
    sortedOdd_supply

end SymPlGH.Evaluation.Odd.Record
