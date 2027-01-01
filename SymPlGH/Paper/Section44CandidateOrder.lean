module

public import SymPlGH.Paper.PlainLengths.SheetSupply

/-!
# Theorem 44.4 at the order of the candidate (Section 44.1: `n′ = n⁴`)

The integers of the sorted odd branch start at the number of rows of the code (`oddIntsP`). The
printed integers of Section 44.1 start at `n′ = n⁴`, `n` the order of the reduced matrix of the
candidate. The first integer is used in two ways:
* candidate-specific: `q = n′` (the chains, the reference dimension `ν_num = q^{2q}`, the
  representatives, the generators of the cyclic palette), through `oddTableQ x.1 x.2.1`,
  `oddGensN x.1 x.2.1`, `oddLeafN x`, `oddParamsP Λ x` and `w.n ≤ x.1`;
* bounds of the whole input: the counts of the declared slots and generators, the literal entries
  and the appended slots (`x.2.2.2`), each a maximum over all orders up to the first integer
  (`oddCntNP`, `oddLitN`, `oddExtraNP`), and the bound of the grading part (`oddGBP`).

`oddIntsCand Λ n c` takes the order `n` as the first integer and keeps the bounds of the whole input
at the rows of the code; at `n ≤ c.rows` it fits the supply (`oddFitsP_oddIntsCand`), and at the
candidate the chains number `q = n⁴` with equality (`oddTableQ_oddIntsCand`).

* `rnatOddSupplyAtCand`, `sortedOdd_supplyCand`: the supply of the branch at the canonical
  certificate within `oddIntsCand Λ w.n c`, `w.n` the order of the candidate;
* `oddSizeCand`, `oddCSizeCand`: the size bound of the list, the maximum over the orders
  `n ≤ c.rows` of the shape and grading bounds at `oddIntsCand Λ n c`, with the bound of the
  primary certificate kept outside the candidate-specific integers; it dominates the size bound of
  the library (`oddCSizeP_le_oddCSizeCand`);
* `oddGSpec_completeB_of_supplyCand`, `sortedOdd_soundCompleteCand`,
  `sortedOdd_soundComplete_cand_paper`: the specification of the sorted odd branch with the size
  bound `oddCSizeCand` is sound and complete, with the witness of completeness built at the order of
  its candidate.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Algorithm
  SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Bounded

variable (Λ : PlainLengths)

/-- **The integers of the sorted odd branch at an order `n`**: the order `n` as the first integer,
with the period, the leaf bound and the bounds of the whole input of the code. -/
def oddIntsCand (n : ℕ) (c : SheetCode) : OddInts := (n, (oddIntsP Λ c).2)

/-- At the rows of the code these are the integers of the library. -/
theorem oddIntsCand_rows (c : SheetCode) : oddIntsCand Λ c.rows c = oddIntsP Λ c := rfl

/-- **The chains at the candidate number `q = n⁴`**, with equality. -/
theorem oddTableQ_oddIntsCand (n : ℕ) (c : SheetCode) :
    oddTableQ (oddIntsCand Λ n c).1 (oddIntsCand Λ n c).2.1 = n ^ 4 := rfl

/-- **The integers at an order at most the rows fit the odd column supply**: each bound of the
whole input is a maximum over the orders up to the first integer. -/
theorem oddFitsP_oddIntsCand {n : ℕ} {c : SheetCode} (hn : n ≤ c.rows) : OddFitsP Λ (oddIntsCand Λ n c) where
  cnt_le := maxUpTo_mono _ hn
  litN_le := maxUpTo_mono _ hn
  extraN_le := maxUpTo_mono _ hn

/-- **The bound of the grading part at an order at most the rows** is at most the bound at the rows. -/
theorem oddGBP_oddIntsCand_le {n : ℕ} {c : SheetCode} (hn : n ≤ c.rows) :
    oddGBP Λ (oddIntsCand Λ n c) ≤ oddGBP Λ (oddIntsP Λ c) :=
  maxUpTo_mono _ hn

section Comp

variable {Λ} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

theorem oddIntsCand_computable : Computable fun p : ℕ × SheetCode => oddIntsCand Λ p.1 p.2 :=
  (Computable.pair Computable.fst (Computable.snd.comp ((oddIntsP_computable hΛ hMem).comp Computable.snd))).of_eq
    fun _ => rfl

end Comp

end SymPlGH.Decision.Compile.Bal.OddCol

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Run SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
open SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal SymPlGH.Assembly
open SymPlGH.Decision.Compile.Bal.OddCol (oddIntsCand oddIntsCand_computable oddIntsP oddIntsP_computable oddGBP
  oddGBP_computable maxUpTo le_maxUpTo maxUpTo_computable reqLenP reqLenP_computable)

universe u v

variable (Λ : Loops.Cut.PlainLengths)

/-- **The size bound of the shape and the grading part at the candidates**: the maximum over the
orders `n ≤ c.rows` of the shape bound and the grading bound at `oddIntsCand Λ n c`. -/
def oddSizeCand (c : SheetCode) : ℕ :=
  maxUpTo (fun n => pairNormST (reqLenP Λ (oddIntsCand Λ n c)) (oddParamsP Λ (oddIntsCand Λ n c)) +
    oddGBP Λ (oddIntsCand Λ n c)) c.rows

/-- **The size bound of the sorted odd branch at the candidates**: `oddSizeCand` and the bound of
the primary certificate. -/
def oddCSizeCand (c : SheetCode) : ℕ := oddSizeCand Λ c + primSize c

/-- **The size bound at the candidates dominates the size bound of the library.** -/
theorem oddCSizeP_le_oddCSizeCand (c : SheetCode) :
    oddCSizeP Λ (oddIntsP Λ) (fun c => reqLenP Λ (oddIntsP Λ c)) (fun c => oddGBP Λ (oddIntsP Λ c)) c ≤
      oddCSizeCand Λ c := by
  have h := le_maxUpTo (fun n => pairNormST (reqLenP Λ (oddIntsCand Λ n c)) (oddParamsP Λ (oddIntsCand Λ n c)) +
    oddGBP Λ (oddIntsCand Λ n c))
    (le_refl c.rows)
  show pairNormST (reqLenP Λ (oddIntsP Λ c)) (oddParamsP Λ (oddIntsP Λ c)) + oddGBP Λ (oddIntsP Λ c) + primSize c ≤
    oddSizeCand Λ c + primSize c
  have h' : pairNormST (reqLenP Λ (oddIntsP Λ c)) (oddParamsP Λ (oddIntsP Λ c)) + oddGBP Λ (oddIntsP Λ c) ≤
    oddSizeCand Λ c := h
  omega

section Comp

variable {Λ} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

theorem oddSizeCand_computable : Computable (oddSizeCand Λ) := by
  have hx := oddIntsCand_computable hΛ hMem
  have hR : Computable fun p : ℕ × SheetCode => reqLenP Λ (oddIntsCand Λ p.1 p.2) :=
    (reqLenP_computable hΛ hMem).comp hx
  have hP : Computable fun p : ℕ × SheetCode => oddParamsP Λ (oddIntsCand Λ p.1 p.2) :=
    (oddParamsP_computable hΛ hMem).comp hx
  have hN : Computable fun p : ℕ × SheetCode =>
      pairNormST (reqLenP Λ (oddIntsCand Λ p.1 p.2)) (oddParamsP Λ (oddIntsCand Λ p.1 p.2)) :=
    (pairNormST_computable.comp (hR.pair hP)).of_eq fun _ => rfl
  have hf : Computable fun p : ℕ × SheetCode =>
      pairNormST (reqLenP Λ (oddIntsCand Λ p.1 p.2)) (oddParamsP Λ (oddIntsCand Λ p.1 p.2)) +
        oddGBP Λ (oddIntsCand Λ p.1 p.2) :=
    Primrec.nat_add.to_comp.comp hN ((oddGBP_computable hΛ hMem).comp hx)
  have hm := (maxUpTo_computable hf).comp (Computable.pair SymPlGH.Decision.Compile.Bal.OddCol.rows_computable
    Computable.id)
  refine hm.of_eq fun c => ?_
  unfold oddSizeCand
  rfl

theorem oddCSizeCand_computable : Computable (oddCSizeCand Λ) :=
  Primrec.nat_add.to_comp.comp (oddSizeCand_computable hΛ hMem) primSize_computable

/-- **Bounded completeness of the sorted odd branch from the supply at the order of the candidate**:
if at every code of the branch denoting a sheet of finite raw type some candidate passing the full
check, of order `w.n ≤ c.rows`, supplies the branch within `oddIntsCand Λ w.n c` and the bound
`oddGBP Λ (oddIntsCand Λ w.n c)`, then the specification with the size bound `oddCSizeCand Λ` is
complete with its bound. -/
theorem oddGSpec_completeB_of_supplyCand (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedOdd =
      oddGSpec oddMoreW oddMoreW_computable (oddCSizeCand Λ) (oddCSizeCand_computable hΛ hMem))
    (h : ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedOdd → Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ w ∈ primCands c, primaryCertFull c w = true ∧ w.n ≤ c.rows ∧
          OddSupplyAtP.{u, v} Λ (oddIntsCand Λ w.n c) (reqLenP Λ (oddIntsCand Λ w.n c))
          (oddGBP Λ (oddIntsCand Λ w.n c)) c w L) :
    BranchCompleteB spec Compile.Bal.Branch.sortedOdd := by
  refine gSpec_completeB_of spec he primSize (oddSizeCand Λ) (fun _ => le_rfl) ?_
  intro c S L hb hd hS hf hL
  obtain ⟨w, hwc, hw1, hwr, C, _, _, _, _, _, _, d, rows, fin, Od, sums, Q, ι, _, o, _, hs, hsep, K, _, _, _, F, G,
    g, hg, hn, hk, hι, hw, hbr⟩ := h c S L hb hd hS hf hL
  obtain ⟨s, hnorm, hv, hsent⟩ := (oddShape_existsE_sumP Λ) pairNormST pairBndST pair_shapeDataBEsumT
    (oddIntsCand Λ w.n c) (reqLenP Λ (oddIntsCand Λ w.n c)) d rows fin Od sums Q o hs hsep F G hn hk hι hw _ _ _
    (tOf c w) L hbr
  simp only [Bool.and_eq_true] at hv
  refine ⟨w, le_primSize hwc, hw1, cycOf_complete c w, s, g, ?_, hv.1.1, hv.1.2, hv.2, hsent⟩
  have hs' : tyNorm Prog.shapeT s ≤
      pairNormST (reqLenP Λ (oddIntsCand Λ w.n c)) (oddParamsP Λ (oddIntsCand Λ w.n c)) := hnorm
  have hmax : pairNormST (reqLenP Λ (oddIntsCand Λ w.n c)) (oddParamsP Λ (oddIntsCand Λ w.n c)) +
      oddGBP Λ (oddIntsCand Λ w.n c) ≤ oddSizeCand Λ c :=
    le_maxUpTo (fun n => pairNormST (reqLenP Λ (oddIntsCand Λ n c)) (oddParamsP Λ (oddIntsCand Λ n c)) +
      oddGBP Λ (oddIntsCand Λ n c)) hwr
  omega

end Comp

end SymPlGH.Decision.Compile.Bal.Graded

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha
open SymPlGH.Decision.Run (SheetCode Denotes)
open SymPlGH.Decision.Branch (PrimaryData PrimCert CertMatches CycCode cycOf nuN primCands primaryCertFull)
open SymPlGH.Decision.Compile.Bal.OddCol (oddIntsCand oddFitsP_oddIntsCand)
open SymPlGH.Decision.Compile.Bal.Graded (oddCSizeCand oddCSizeCand_computable oddGSpec_completeB_of_supplyCand
  oddGSpec_soundBP)
open SymPlGH.Decision.Compile.Bal.OddCol (reqLenP)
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

variable {Λ : PlainLengths} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

/-- **The supply of the sorted odd branch at the order of the candidate** (Section 44.1): at a
certificate describing the outcome `P`, with normalized moments and two-power table, whose cyclic
datum has at most `c.rows` colours and index `ν₂(N)`, the support pair of the odd replica supplies
the branch within the integers `oddIntsCand Λ w.n c`, whose chains number `q = n⁴` for the order
`n = w.n` of the candidate. -/
theorem rnatOddSupplyAtCand (X : OddRNatDatum P) {c : SheetCode} {w : PrimCert} (hm : CertMatches w P)
    {cc : CycCode} [NeZero cc.2.2.1] (hcc : cycOf c w = some cc) (hrows : P.n ≤ c.rows) (ht : P.t = nuN c)
    (hmom : NormMoments w) (hcexp : NormCExp w) (L : List ℝ) :
    OddSupplyAtP.{1, 0} Λ (oddIntsCand Λ w.n c) (reqLenP Λ (oddIntsCand Λ w.n c))
          (oddGBP Λ (oddIntsCand Λ w.n c)) c w L := by
  have hq : P.n ^ 4 ≤ SymPlGH.Decision.Compile.Bal.oddTableQ (oddIntsCand Λ w.n c).1 (oddIntsCand Λ w.n c).2.1 := by
    show P.n ^ 4 ≤ w.n ^ 4
    rw [hm.2.2.1]
  have hwt : w.t = nuN c := hm.2.2.2.1.symm.trans ht
  have hlit : P.n ^ 4 = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc := (litQ_eq_of_cert hcc hm).symm
  have hq₀ : P.n ^ (3 + 1) = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc := hlit
  have : NeZero P.n := ⟨P.n_pos.ne'⟩
  have h3 : Nat.Coprime 3 (2 ^ (P.t + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  have hev : Even (2 ^ (P.t + 1)) := Nat.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩
  have hhx : (oddReplica P).tagPeriod = (oddIntsCand Λ w.n c).2.1 := by
    show 2 ^ (P.t + 1) = 2 ^ (nuN c + 1)
    rw [ht]
  have hper := (oddIntsP_period Λ) hcc hwt
  have hwn : w.n ≤ (oddIntsCand Λ w.n c).1 := le_rfl
  have hwr : w.n ≤ c.rows := by
    rw [← hm.2.2.1]
    exact hrows
  exact (pairOddSupplyAtP hΛ hMem) F X.M X.xfer X.d X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv
      X.pass_al
    X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.lastSlotL X.lastSlotL_spec
    X.lastSlotR X.lastSlotR_spec X.hw X.cornerV_proj X.lastCell X.lxfer (oddIntsCand Λ w.n c) cc L hcc
    (oddRepNum (cc_n_eq hm hcc)) (fun ρ => famLeafLit_mem X hm hcc F ρ) hq hhx (sortIota_boxed cc)
    (sortIota_iso (cexpTable_hadamard hcc hm)) (DrX) (TX)
    (castMirror hlit (XF) (localPalette_oddReplica P) (Classical.choice (exists_localComplexMirror (oddReplica P))))
    (ℓX) (castLetter_fst hlit (XF) (localPalette_oddReplica P) (SortX)) (rnat_chart X hm hcc hlit)
    P.n hm.2.2.1 P.frame P.cyclic X.raw P.cyclic.tagPeriod P.cyclic.rootsAt hev
    sortedLam (detectsTorsion_sortedLam P.cyclic.tag_period_positive hev h3) (sortedLam_coprime h3) sortedLam_pos hq₀
    (rnatRep hlit hq₀) hper ((oddIntsP_leaf_len Λ) hcc hwt) ((oddIntsP_two_le Λ) c) X.rank_pos hmom hwn hcexp
    (length_oddGens_le hmom hwn hcc hper.symm) (oddFitsP_oddIntsCand Λ hwr)

/-- **The canonical certificate supplies the sorted odd branch at the order of its candidate**: at a
code of the branch `sortedOdd` denoting a sheet of finite raw type, the certificate of the choices is
a candidate passing the full check, of order `w.n ≤ c.rows`, at which the branch is supplied within
the integers `oddIntsCand Λ w.n c`. -/
theorem sortedOdd_supplyCand (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .sortedOdd) (hd : Denotes c S) (hS : S.IsSheet) (hF : S.FRT)
    (_ : SymPlGH.Decision.Compile.Bal.Described c S L) :
    ∃ w ∈ primCands c, primaryCertFull c w = true ∧ w.n ≤ c.rows ∧
      OddSupplyAtP.{1, 0} Λ (oddIntsCand Λ w.n c) (reqLenP Λ (oddIntsCand Λ w.n c))
          (oddGBP Λ (oddIntsCand Λ w.n c)) c w L := by
  cases S with
  | ordinary P =>
    exact absurd hd.1 (by simp [SymPlGH.Decision.Branch.ordinary_false_of_isSortedB
      (SymPlGH.Decision.Bounded.sorted_of_branch (.inl hb)), SymPlGH.Assembly.EdgeProblem.isOrdinary])
  | sorted F B =>
    obtain ⟨w, hw, hp, hmom, hcexp, P, hm, hn, ht, ⟨X⟩⟩ := exists_oddRNatDatum hb hd hS hF
    obtain ⟨cc, hcc, hcn⟩ := SymPlGH.Decision.Even.Cert.cycOf_n c w
    have : NeZero cc.2.2.1 := ⟨by rw [hcn, ← hm.2.2.1]; exact P.n_pos.ne'⟩
    refine ⟨w, hw, hp, ?_, (rnatOddSupplyAtCand hΛ hMem) X hm hcc (hn.trans_eq hd.2.1.symm) ht hmom hcexp L⟩
    rw [← hm.2.2.1]
    exact hn.trans_eq hd.2.1.symm

/-- **The bounded specification of the sorted odd branch at the candidates is sound and
complete**: the specification of the graded odd branch with the size bound `oddCSizeCand Λ`, whose
witness of completeness is built at the order of its candidate. -/
theorem sortedOdd_soundCompleteCand :
    SymPlGH.Decision.Bounded.BranchSoundBP (fun _ => oddGSpec oddMoreW oddMoreW_computable (oddCSizeCand Λ)
        (oddCSizeCand_computable hΛ hMem)) .sortedOdd ∧
      SymPlGH.Decision.Bounded.BranchCompleteB (fun _ => oddGSpec oddMoreW oddMoreW_computable (oddCSizeCand Λ)
        (oddCSizeCand_computable hΛ hMem)) .sortedOdd :=
  ⟨oddGSpec_soundBP _ _ _ rfl, (oddGSpec_completeB_of_supplyCand hΛ hMem) _ rfl
    fun c S L hb hd hS hf hL => (sortedOdd_supplyCand hΛ hMem) c S L hb hd hS hf hL⟩

end Lengths

/-- **Theorem 44.4 at the lengths of its proof and the order of the candidate**: the specification of
the sorted odd branch at the lengths `paperLengthsP` and the size bound `oddCSizeCand paperLengthsP`
is sound and complete. -/
theorem sortedOdd_soundComplete_cand_paper :
    SymPlGH.Decision.Bounded.BranchSoundBP (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeCand paperLengthsP) (oddCSizeCand_computable paperLengthsP_valid paperLengthsP_memValid))
      .sortedOdd ∧
    SymPlGH.Decision.Bounded.BranchCompleteB (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeCand paperLengthsP) (oddCSizeCand_computable paperLengthsP_valid paperLengthsP_memValid))
      .sortedOdd :=
  sortedOdd_soundCompleteCand paperLengthsP_valid paperLengthsP_memValid

end SymPlGH.Evaluation.Odd.Record
