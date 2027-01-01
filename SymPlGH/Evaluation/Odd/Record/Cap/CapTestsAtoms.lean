module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapKeepFibre
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSameFibre
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSpineDepth
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowStates
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut
public import SymPlGH.Evaluation.Odd.Record.UnitComponents
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Complexity.Structured.FramedListAnyBool

/-!
# The cap tests on the record legs from the tests at the atoms below the root

See Lemma 15.23.

The two tests of the local cap order are decided on the record legs (`CapTestPhysPrograms`):

* the root columns split over the atoms below the root: for elements `e_i` summing to the root with `h e_i = e_i`, a
  column of `L_h` survives the prefix exactly when a column of some `L_{e_i}` does
  (`exists_rootStart_spineNZ_iff_atoms`; `L_h = Σ L_{e_i}` and `L_{e_i} = L_h L_{e_i}`); a column of `L_h` survives
  exactly when a column of `L_e` does, for a nonzero central idempotent `e` below the root (Section 15), so a program
  testing the prefix at every atom of finitely many elements summing to such an `e` gives one testing it at the root,
  by a disjunction over the atoms (`exists_rootPrefixProgram`);
* the cap test (`keepPhysCore`, `keepPhysCore_iff`): decode the legs through the next cap, require the root label `1`
  and the labels `1` at the node of the cap, and test the prefix through the cap at the root; by `keep_record_iff` this
  is `Tr(M_j(a) G_j) ≠ 0`, the labels of the node of a surviving cap being `1` (`nodeOnes_of_spinePass`) and the next
  comp label of a node of labels `1` being `1` (`nextTopOne_of_nodeOnes`);
* the kernel test (`samePhysCore`, `samePhysCore_iff`): require equality of the raw keys `capKey`, decode the two tuples
  through the cap and decide the kernel of the two passed states at the root; by `same_record_iff` this is
  `Tr(M_j(a) M_j(b)) ≠ 0`.

The labels of a test are those of the support decoded on the prefix (`testLabels`), with the code agreement of the
prefix (`keepRec_congr`, `spineK0_local`). Hence the programs of the cap tests of a compilation
(`capTestPhysPrograms_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record SymPlGH.Problem.CaiChen
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-! ### The root columns over the atoms below the root -/

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ### The programs of the two tests on the legs -/

variable {laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

set_option quotPrecheck false in
local notation "KF" => finBitEncoding (R.letters + 1)
set_option quotPrecheck false in
local notation "KB" => listBitEncoding (finBitEncoding (R.letters + 1))
set_option quotPrecheck false in
local notation "RowQ" => listBitEncoding (finBitEncoding q)
set_option quotPrecheck false in
local notation "RowD" => listBitEncoding (finBitEncoding d)

/-- **The program of the cap test on the legs**, from a program testing the prefix of `n` caps at the root: on the
step, the token word, the kinds and the legs, the codes of the labels of the test through the next cap, the root label
and the node of the cap, and the root test of the prefix through the cap. -/
def keepPhysCore
    (rp : Program (ℕ × (List ExprToken × List (Fin d))) Bool (prodBitEncoding NB (prodBitEncoding TKL RowD)) BB) :
    Program ((ℕ × (List ExprToken × List (Fin (R.letters + 1)))) × List (Fin q)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL KB)) RowQ) BB :=
  let I := prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL KB)) RowQ
  let top := projectFirst (prodBitEncoding NB (prodBitEncoding TKL KB)) RowQ
  let jProgram := (projectFirst NB (prodBitEncoding TKL KB)).comp top
  let tk := (projectSecond NB (prodBitEncoding TKL KB)).comp top
  let toks := (projectFirst TKL KB).comp tk
  let ks := (projectSecond TKL KB).comp tk
  let legs := projectSecond (prodBitEncoding NB (prodBitEncoding TKL KB)) RowQ
  let j1 := add.comp (jProgram.fanout (constant I NB 1))
  let nc := capStepsTokProgram.comp toks
  let P := subtract.comp (((lengthFramedList KF).comp ks).fanout
    (multiplication.comp ((constant I NB 6).fanout (subtract.comp (nc.fanout j1)))))
  let tc := (R.testCodesProgram code CL).comp ((P.fanout ks).fanout legs)
  let ok := (projectFirst BB RowD).comp tc
  let codes := (projectSecond BB RowD).comp tc
  let nt := (nodeTopProgram (code 1)).comp (P.fanout codes)
  let rt := rp.comp (j1.fanout (toks.fanout codes))
  andBoolProgram.comp (ok.fanout (andBoolProgram.comp (nt.fanout rt)))

/-- The physical core program of the cap test computes it. -/
theorem keepPhysCore_run
    (rp : Program (ℕ × (List ExprToken × List (Fin d))) Bool (prodBitEncoding NB (prodBitEncoding TKL RowD)) BB)
    (j : ℕ) (toks : List ExprToken) (ks : List (Fin (R.letters + 1))) (legs : List (Fin q)) :
    (R.keepPhysCore code CL rp).run ((j, (toks, ks)), legs) =
      ((R.testCodes code CL (keepPre toks ks.length j) ks legs).1 &&
        ((nodeTopProgram (code 1)).run (keepPre toks ks.length j,
            (R.testCodes code CL (keepPre toks ks.length j) ks legs).2) &&
          rp.run (j + 1, (toks, (R.testCodes code CL (keepPre toks ks.length j) ks legs).2)))) := by
  simp only [keepPhysCore, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    add_run, subtract_run, multiplication_run, lengthFramedList_run, andBoolProgram_run,
    R.testCodesProgram_run code CL]
  rfl

/-- **The program of the kernel test on the legs**, from a program deciding the kernel of the two passed states at the
root: on the step, the token word, the kinds and two tuples of legs, the agreement of the raw keys of the window, the
codes of the labels of the two tests through the cap and the root kernel test. -/
def samePhysCore (kp : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL RowD)) RowD) BB) :
    Program ((ℕ × (List ExprToken × List (Fin (R.letters + 1)))) × (List (Fin q) × List (Fin q))) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL KB)) (prodBitEncoding RowQ RowQ)) BB :=
  let I := prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL KB)) (prodBitEncoding RowQ RowQ)
  let top := projectFirst (prodBitEncoding NB (prodBitEncoding TKL KB)) (prodBitEncoding RowQ RowQ)
  let jProgram := (projectFirst NB (prodBitEncoding TKL KB)).comp top
  let tk := (projectSecond NB (prodBitEncoding TKL KB)).comp top
  let toks := (projectFirst TKL KB).comp tk
  let ks := (projectSecond TKL KB).comp tk
  let legs := projectSecond (prodBitEncoding NB (prodBitEncoding TKL KB)) (prodBitEncoding RowQ RowQ)
  let la := (projectFirst RowQ RowQ).comp legs
  let lb := (projectSecond RowQ RowQ).comp legs
  let nc := capStepsTokProgram.comp toks
  let P := subtract.comp (((lengthFramedList KF).comp ks).fanout
    (multiplication.comp ((constant I NB 6).fanout (subtract.comp (nc.fanout jProgram)))))
  let tcA := (R.testCodesProgram code CL).comp ((P.fanout ks).fanout la)
  let tcB := (R.testCodesProgram code CL).comp ((P.fanout ks).fanout lb)
  let widths := (mapFramedList (ofFiniteDomain KF NB CL.kindWidth)).comp ks
  let key := (keyEqProgram CL.resWord.length).comp (P.fanout (widths.fanout
    (((splitLengthsFramedList (finBitEncoding q)).comp (widths.fanout la)).fanout
      ((splitLengthsFramedList (finBitEncoding q)).comp (widths.fanout lb)))))
  let test := kp.comp ((jProgram.fanout (toks.fanout ((projectSecond BB RowD).comp tcA))).fanout
    ((projectSecond BB RowD).comp tcB))
  andBoolProgram.comp (key.fanout (andBoolProgram.comp (((projectFirst BB RowD).comp tcA).fanout
    (andBoolProgram.comp (((projectFirst BB RowD).comp tcB).fanout test)))))

/-- The physical core program of the kernel test computes it. -/
theorem samePhysCore_run
    (kp : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL RowD)) RowD) BB)
    (j : ℕ) (toks : List ExprToken) (ks : List (Fin (R.letters + 1))) (la lb : List (Fin q)) :
    (R.samePhysCore code CL kp).run ((j, (toks, ks)), (la, lb)) =
      ((keyEqProgram CL.resWord.length).run (samePre toks ks.length j, (ks.map CL.kindWidth,
          ((ks.map CL.kindWidth).splitLengths la, (ks.map CL.kindWidth).splitLengths lb))) &&
        ((R.testCodes code CL (samePre toks ks.length j) ks la).1 &&
          ((R.testCodes code CL (samePre toks ks.length j) ks lb).1 &&
            kp.run ((j, (toks, (R.testCodes code CL (samePre toks ks.length j) ks la).2)),
              (R.testCodes code CL (samePre toks ks.length j) ks lb).2)))) := by
  simp only [samePhysCore, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    subtract_run, multiplication_run, lengthFramedList_run, andBoolProgram_run, mapFramedList_run,
    R.testCodesProgram_run code CL, splitLengthsFramedList_run]
  rfl

variable {R code hr CL}

/-- **The program of the cap test decides the cap test on the legs** (for Lemma 15.23): from a
program testing the prefix
of `n` caps at some column of `L_h` (for the labels with the root `1` and the comp label `1` after the prefix), on a
record expression of the read shape whose caps are natural coupons of `Q` and a step before its last cap, at legs on
the support before the cap. -/
theorem keepPhysCore_iff (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    {Q : Fin R.signature.coupons → Prop}
    (rp : Program (ℕ × (List ExprToken × List (Fin d))) Bool (prodBitEncoding NB (prodBitEncoding TKL RowD)) BB)
    (hrp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []),
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (n : ℕ),
        n ≤ R.capCount c → R.topLabel _ ℓ = 1 → R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (n + 1) = 1 →
          (rp.run (n, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)) = true ↔
            ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) (n + 1)))
    {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e) (hnat : R.CapsNaturalE laws e)
    (hQ : R.CapsUseE Q e) {j : ℕ} (hj : j < R.capSteps e) (a : Fin (R.legArity laws CL e) → Fin q)
    (ha : R.capMLoc code hr CL e j a ≠ 0) :
    (R.keepPhysCore code CL rp).run ((j, (e.tokens, List.ofFn (Expr.kindAt e))), List.ofFn a) = true ↔
      (R.capMLoc code hr CL e j a * R.capGLoc code hr CL e j).trace ≠ 0 := by
  obtain ⟨w, t, c, rfl, htree, hc⟩ := he
  have hnat' : R.CapsNatural laws c := hnat
  have hQc : R.CapsUse Q c := hQ
  have hjc : j < R.capCount c := by simpa [capSteps, capCount] using hj
  rw [R.keep_record_iff code hr CL hRS hself _ hc hnat' hjc a ha, keepPhysCore_run, List.length_ofFn,
    keepPre_eq R (Bend.readAll t) hc hjc]
  rcases hℓ : R.testLabels code hr CL (Expr.comp (Bend.readAll t) c) (j + 1) a with _ | ℓt
  · have hok : (R.testCodes code CL (R.capPre (Expr.comp (Bend.readAll t) c) (j + 1))
        (List.ofFn (Expr.kindAt (Expr.comp (Bend.readAll t) c))) (List.ofFn a)).1 = false := by
      by_contra h
      obtain ⟨ℓ, hℓ'⟩ := R.exists_testLabels_of_testCodes code hr CL (Bend.readAll t) hc (n := j + 1) (by omega)
        (by simpa using h)
      rw [hℓ] at hℓ'
      cases hℓ'
    rw [hok, Bool.false_and]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro ℓ hcl _ _ _
    obtain ⟨ℓ', hℓ', -⟩ := R.exists_testLabels_of_capLabels code hr CL
      (VerificationData.kind_after_capPre (Bend.readAll t) hc (j + 1)) hcl
    rw [hℓ] at hℓ'
    cases hℓ'
  · rw [R.testCodes_of_testLabels code hr CL (Bend.readAll t) hc (by omega) hℓ]
    simp only [Bool.true_and, Bool.and_eq_true]
    rw [R.nodeTopProgram_iff code hr (Bend.readAll t) hc hjc ℓt]
    obtain ⟨ℓ, hcl, hag⟩ := R.exists_capLabels_of_testLabels code hr CL hℓ
    have hagree := VerificationData.getD_agree_of_codeTuple (Bend.readAll t) hc (n := j + 1) (by omega)
      (ℓ := ℓt) (ℓ' := ℓ) fun i hi => (hag i hi).symm
    have hrec := VerificationData.keepRec_congr (laws := laws) (Bend.readAll t) hc hjc hagree
    have hex : (∃ ℓ', R.capLabels code hr CL (Expr.comp (Bend.readAll t) c) (j + 1) a = some ℓ' ∧
        R.topLabel _ ℓ' = 1 ∧ R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 2) = 1 ∧
          ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ' (R.rootStart s) (j + 2)) ↔
        R.topLabel _ ℓ = 1 ∧ R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 2) = 1 ∧
          ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) (j + 2) := by
      constructor
      · rintro ⟨ℓ', hcl', h⟩
        rw [hcl] at hcl'
        cases hcl'
        exact h
      · exact fun h => ⟨ℓ, hcl, h⟩
    rw [hex, ← hrec]
    have hlast_of_nodes : R.nodeOnes code hr (Expr.comp (Bend.readAll t) c) ℓt (j + 1) →
        R.lastLab (Expr.comp (Bend.readAll t) c) ℓt (j + 2) = 1 := by
      intro hn
      have hn' : R.nodeOnes code hr c ℓt.2.2 j := hn
      have hnt := R.nextTopOne_of_nodeOnes laws code hr hc hnat' j hjc ℓt.2.2 hn'
      have hd := (R.nextTopOne_iff_depthLab c ℓt.2.2 j hjc).mp hnt
      rcases Nat.lt_or_ge (j + 1) (R.capCount c) with h1 | h1
      · change R.lastLab c ℓt.2.2 (j + 1) = 1
        rw [← R.depthLab_eq_lastLab c ℓt.2.2 (j + 1) h1]
        exact hd
      · have hj1 : j + 1 = R.capCount c := by omega
        change R.lastLab c ℓt.2.2 (j + 1) = 1
        rw [hj1]
        exact R.lastLab_capCount hc ℓt.2.2
    constructor
    · rintro ⟨⟨htop, hn⟩, hrt⟩
      have hl := hlast_of_nodes hn
      exact ⟨htop, hl, (hrp t c htree hc hnat' hQc ℓt (j + 1) (by omega) htop hl).mp hrt⟩
    · rintro ⟨htop, hl, s, hs⟩
      refine ⟨⟨htop, ?_⟩, (hrp t c htree hc hnat' hQc ℓt (j + 1) (by omega) htop hl).mpr ⟨s, hs⟩⟩
      have hs' : R.spineNZ laws c ℓt.2.2 (R.spineNext laws (Bend.readAll t) c ℓt (R.rootStart s)) (j + 1) := hs
      have hpass := ((R.spineNZ_succ laws c ℓt.2.2 _ j).mp hs').2
      have hd : R.depthLab c ℓt.2.2 (j + 1) = 1 := by
        rcases Nat.lt_or_ge (j + 1) (R.capCount c) with h1 | h1
        · rw [R.depthLab_eq_lastLab c ℓt.2.2 (j + 1) h1]
          exact hl
        · have hj1 : j + 1 = R.capCount c := by omega
          have hend := R.depthLab_end_of_spineNZ laws hc (Bend.readAll t) ℓt (R.rootStart s)
            (by rw [← hj1]; exact hs)
          rw [← hj1] at hend
          exact hend
      have hnt := (R.nextTopOne_iff_depthLab c ℓt.2.2 j hjc).mpr hd
      exact R.nodeOnes_of_spinePass laws code hr hc hnat' j hjc ℓt.2.2 _ hpass hnt

/-- **The program of the kernel test decides the kernel test on the legs** (Lemma 15.23): from a program deciding
the kernel of the two passed states at the root (for labels with the root `1`, the comp label `1` before the cap and
nonzero states before the cap), on a record expression of the read shape whose caps are natural coupons of `Q` and a
step before its last cap, at legs on the support before the cap. -/
theorem samePhysCore_iff {Q : Fin R.signature.coupons → Prop}
    (kp : Program ((ℕ × (List ExprToken × List (Fin d))) × List (Fin d)) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL RowD)) RowD) BB)
    (hkp : ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []),
      Bend.IsFlatTreeState t → IsCapSystem c → R.CapsNatural laws c → R.CapsUse Q c →
      ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ),
        j < R.capCount c → R.topLabel _ ℓ = 1 → R.topLabel _ ℓ' = 1 →
        R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
        R.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 →
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) (j + 1)) →
        (∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ' (R.rootStart s) (j + 1)) →
          (kp.run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ)),
              Expr.encode code hr _ ℓ') = true ↔
            (∑ s, ∑ s', R.spineK0 laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) ℓ'
              (R.rootStart s') (j + 1)) ≠ 0))
    {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e) (hnat : R.CapsNaturalE laws e)
    (hQ : R.CapsUseE Q e) {j : ℕ} (hj : j < R.capSteps e) (a b : Fin (R.legArity laws CL e) → Fin q)
    (ha : R.capMLoc code hr CL e j a ≠ 0) (hb : R.capMLoc code hr CL e j b ≠ 0) :
    (R.samePhysCore code CL kp).run ((j, (e.tokens, List.ofFn (Expr.kindAt e))), (List.ofFn a, List.ofFn b)) = true ↔
      (R.capMLoc code hr CL e j a * R.capMLoc code hr CL e j b).trace ≠ 0 := by
  rw [R.same_record_iff code hr CL he hj a b ha hb]
  obtain ⟨w, t, c, rfl, htree, hc⟩ := he
  have hnat' : R.CapsNatural laws c := hnat
  have hQc : R.CapsUse Q c := hQ
  have hjc : j < R.capCount c := by simpa [capSteps, capCount] using hj
  have hwidths : (List.ofFn (Expr.kindAt (Expr.comp (Bend.readAll t) c))).map CL.kindWidth =
      List.ofFn (CL.termWidth (Expr.comp (Bend.readAll t) c)) := by
    rw [List.map_ofFn]
    rfl
  rw [samePhysCore_run, List.length_ofFn, samePre_eq R (Bend.readAll t) hc hjc.le, hwidths]
  simp only [Bool.and_eq_true]
  rw [keyEq_iff]
  refine and_congr_right fun _ => ?_
  have hdata : ∀ (u : Fin (R.legArity laws CL (Expr.comp (Bend.readAll t) c)) → Fin q) ℓ,
      R.capMLoc code hr CL _ j u ≠ 0 → R.capLabels code hr CL _ j u = some ℓ →
        R.topLabel _ ℓ = 1 ∧ R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 ∧
          ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.rootStart s) (j + 1) := by
    intro u ℓ hu hℓ
    obtain ⟨ℓ0, hℓ0, hlast, htop, s, hnz⟩ := (R.capMLoc_ne_zero_iff code hr CL _ hc j hjc u).mp hu
    rw [hℓ] at hℓ0
    cases hℓ0
    refine ⟨htop, ?_, s, hnz⟩
    have h1 := R.encode_getD_spineOffset code hr (Expr.comp (Bend.readAll t) c) ℓ (j + 1)
      (by simp only [capCount]; omega)
    have hl : (Expr.encode code hr (Expr.comp (Bend.readAll t) c) ℓ).getD
        (R.spineOffset (Expr.comp (Bend.readAll t) c) (j + 1)) (code 1) = code 1 := hlast
    rw [hl] at h1
    exact (code.injective h1).symm
  have htransfer : ∀ (u : Fin (R.legArity laws CL (Expr.comp (Bend.readAll t) c)) → Fin q) ℓ ℓt,
      R.capLabels code hr CL _ j u = some ℓ →
      (∀ i : Fin (Expr.arity (Expr.comp (Bend.readAll t) c)), i.val < R.capPre (Expr.comp (Bend.readAll t) c) j →
        Expr.codeTuple code hr _ ℓt i = Expr.codeTuple code hr _ ℓ i) →
      R.capMLoc code hr CL _ j u ≠ 0 →
        R.topLabel _ ℓt = 1 ∧ R.lastLab (Expr.comp (Bend.readAll t) c) ℓt (j + 1) = 1 ∧
          ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓt (R.rootStart s) (j + 1) := by
    intro u ℓ ℓt hℓ hag hu
    obtain ⟨htop, hlast, s, hnz⟩ := hdata u ℓ hu hℓ
    have hg0 := VerificationData.getD_agree_of_codeTuple (Bend.readAll t) hc (by omega) fun i hi => hag i hi
    refine ⟨(R.topLabel_eq_of_getD_zero code hr (hg0 0 (Nat.zero_le _))).trans htop, ?_, s,
      (R.spineNZ_local laws code hr _ ℓt ℓ _ (j + 1) hg0).mpr hnz⟩
    have e1 := R.encode_getD_spineOffset code hr (Expr.comp (Bend.readAll t) c) ℓt (j + 1)
      (by simp only [capCount]; omega)
    have e2 := R.encode_getD_spineOffset code hr (Expr.comp (Bend.readAll t) c) ℓ (j + 1)
      (by simp only [capCount]; omega)
    rw [hg0 _ le_rfl, e2, hlast] at e1
    exact (code.injective e1).symm
  have hk0 : ∀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c),
      (∀ i : Fin (Expr.arity (Expr.comp (Bend.readAll t) c)), i.val < R.capPre (Expr.comp (Bend.readAll t) c) j →
        Expr.codeTuple code hr _ ℓ₁ i = Expr.codeTuple code hr _ ℓ₃ i) →
      (∀ i : Fin (Expr.arity (Expr.comp (Bend.readAll t) c)), i.val < R.capPre (Expr.comp (Bend.readAll t) c) j →
        Expr.codeTuple code hr _ ℓ₂ i = Expr.codeTuple code hr _ ℓ₄ i) →
      (∑ s, ∑ s', R.spineK0 laws (Expr.comp (Bend.readAll t) c) ℓ₁ (R.rootStart s) ℓ₂ (R.rootStart s') (j + 1)) =
        ∑ s, ∑ s', R.spineK0 laws (Expr.comp (Bend.readAll t) c) ℓ₃ (R.rootStart s) ℓ₄ (R.rootStart s') (j + 1) := by
    intro ℓ₁ ℓ₂ ℓ₃ ℓ₄ h₁ h₂
    have g₁ := VerificationData.getD_agree_of_codeTuple (Bend.readAll t) hc (by omega) h₁
    have g₂ := VerificationData.getD_agree_of_codeTuple (Bend.readAll t) hc (by omega) h₂
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ =>
      R.spineK0_local code hr _ ℓ₁ ℓ₂ ℓ₃ ℓ₄ _ _ (j + 1) g₁ g₂
  have hnone : ∀ u : Fin (R.legArity laws CL (Expr.comp (Bend.readAll t) c)) → Fin q,
      R.testLabels code hr CL (Expr.comp (Bend.readAll t) c) j u = none →
        (R.testCodes code CL (R.capPre (Expr.comp (Bend.readAll t) c) j)
          (List.ofFn (Expr.kindAt (Expr.comp (Bend.readAll t) c))) (List.ofFn u)).1 = false := by
    intro u hu
    by_contra h
    obtain ⟨ℓ, hℓ⟩ := R.exists_testLabels_of_testCodes code hr CL (Bend.readAll t) hc hjc.le (by simpa using h)
    rw [hu] at hℓ
    cases hℓ
  rcases hℓa : R.testLabels code hr CL (Expr.comp (Bend.readAll t) c) j a with _ | ℓt
  · rw [hnone a hℓa]
    simp only [Bool.false_eq_true, false_and, false_iff, not_exists, not_and]
    intro ℓ _ h1 _ _
    obtain ⟨ℓ', h1', -⟩ := R.exists_testLabels_of_capLabels code hr CL
      (VerificationData.kind_after_capPre (Bend.readAll t) hc j) h1
    rw [hℓa] at h1'
    cases h1'
  rcases hℓb : R.testLabels code hr CL (Expr.comp (Bend.readAll t) c) j b with _ | ℓu
  · rw [hnone b hℓb]
    simp only [Bool.false_eq_true, false_and, and_false, false_iff, not_exists, not_and]
    intro _ ℓ' _ h2 _
    obtain ⟨ℓ'', h2', -⟩ := R.exists_testLabels_of_capLabels code hr CL
      (VerificationData.kind_after_capPre (Bend.readAll t) hc j) h2
    rw [hℓb] at h2'
    cases h2'
  rw [R.testCodes_of_testLabels code hr CL (Bend.readAll t) hc hjc.le hℓa,
    R.testCodes_of_testLabels code hr CL (Bend.readAll t) hc hjc.le hℓb]
  simp only [true_and]
  obtain ⟨ℓ, h1, hag1⟩ := R.exists_capLabels_of_testLabels code hr CL hℓa
  obtain ⟨ℓ', h2, hag2⟩ := R.exists_capLabels_of_testLabels code hr CL hℓb
  obtain ⟨ht1, hl1, hp1⟩ := htransfer a ℓ ℓt h1 (fun i hi => (hag1 i hi).symm) ha
  obtain ⟨ht2, hl2, hp2⟩ := htransfer b ℓ' ℓu h2 (fun i hi => (hag2 i hi).symm) hb
  rw [hkp t c htree hc hnat' hQc ℓt ℓu j hjc ht1 ht2 hl1 hl2 hp1 hp2,
    hk0 ℓt ℓu ℓ ℓ' (fun i hi => (hag1 i hi).symm) (fun i hi => (hag2 i hi).symm)]
  constructor
  · intro h
    exact ⟨ℓ, ℓ', h1, h2, h⟩
  · rintro ⟨ℓ₁, ℓ₁', h1', h2', h⟩
    rw [h1] at h1'
    cases h1'
    rw [h2] at h2'
    cases h2'
    exact h

end RecordDatum

/-! ### The programs of the cap tests of a compilation -/

section Programs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (I : OddRecordInputs D period)

/-- **The test of a prefix at the root from the tests at the atoms below a cut of it** (the disjunction over the
starting atoms; Lemmas 15.17 and 15.23): from a program testing the prefix of `n` caps at every atom `i` of finitely
many elements summing to a nonzero central idempotent `e` below the root with `e e_i = e_i`, a program testing it at
some column of `L_h`. A column of `L_h` survives exactly when a column of `L_e` does, by the scalar assertion at the
root. -/
theorem exists_rootPrefixProgram (hRS : I.datum.RootScalarAt I.laws) (hself : I.datum.star I.datum.root = I.datum.root)
    {Q : Fin I.datum.signature.coupons → Prop} {e : I.datum.Reg → I.L.K} (heC : I.datum.IsCentral e)
    (hee : I.datum.prod e e = e) (heh : I.datum.prod I.datum.root e = e) (he0 : e ≠ 0)
    {ι : Type} [Fintype ι] {M : ℕ} (eι : ι ≃ Fin M) (atom : ι → I.datum.Reg → I.L.K)
    (hsum : ∑ i, atom i = e) (hle : ∀ i, I.datum.prod e (atom i) = atom i)
    (pt : Program ((ℕ × (List ExprToken × List (Fin I.d))) × ℕ) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))) NB) BB)
    (hpt : ∀ {w : List (Fin I.datum.letters)} (t : Expr I.datum.signature [] w) (c : Expr I.datum.signature w []),
      Bend.IsFlatTreeState t → IsCapSystem c → I.datum.CapsNatural I.laws c → I.datum.CapsUse Q c →
      ∀ (ℓ : Expr.Labels I.datum.Perms I.datum.readerCount (Expr.comp (Bend.readAll t) c)) (n : ℕ),
        n ≤ I.datum.capCount c → I.datum.topLabel _ ℓ = 1 →
        I.datum.lastLab (Expr.comp (Bend.readAll t) c) ℓ (n + 1) = 1 → ∀ i,
          (pt.run ((n, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode I.code I.hr _ ℓ)), (eι i).val) = true ↔
            ∃ s, I.datum.spineNZ I.laws (Expr.comp (Bend.readAll t) c) ℓ (I.datum.cutStart (atom i) s) (n + 1))) :
    ∃ rp : Program (ℕ × (List ExprToken × List (Fin I.d))) Bool
        (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))) BB,
      ∀ {w : List (Fin I.datum.letters)} (t : Expr I.datum.signature [] w) (c : Expr I.datum.signature w []),
        Bend.IsFlatTreeState t → IsCapSystem c → I.datum.CapsNatural I.laws c → I.datum.CapsUse Q c →
        ∀ (ℓ : Expr.Labels I.datum.Perms I.datum.readerCount (Expr.comp (Bend.readAll t) c)) (n : ℕ),
          n ≤ I.datum.capCount c → I.datum.topLabel _ ℓ = 1 →
          I.datum.lastLab (Expr.comp (Bend.readAll t) c) ℓ (n + 1) = 1 →
            (rp.run (n, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode I.code I.hr _ ℓ)) = true ↔
              ∃ s, I.datum.spineNZ I.laws (Expr.comp (Bend.readAll t) c) ℓ (I.datum.rootStart s) (n + 1)) := by
  let IE := prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))
  let rp : Program (ℕ × (List ExprToken × List (Fin I.d))) Bool IE BB :=
    anyBoolFramedListProgram.comp ((mapFramedList (pt.comp (swapProduct NB IE))).comp
      ((attachRetainedToFramedList NB IE).comp ((constant IE (listBitEncoding NB) (List.range M)).fanout
        (Program.identity IE))))
  have hrun : ∀ x, rp.run x = true ↔ ∃ i < M, pt.run (x, i) = true := by
    intro x
    simp only [rp, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
      attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
    rw [anyBoolFramedListProgram_eq_true_iff]
    constructor
    · rintro ⟨v, hv, hvt⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      refine ⟨i, List.mem_range.mp hi, ?_⟩
      simpa [Function.comp_def, swapProduct_run] using hvt
    · rintro ⟨i, hi, hpt'⟩
      exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, by simpa [Function.comp_def, swapProduct_run]⟩
  refine ⟨rp, fun t c htree hc hnat hQc ℓ n hn htop hlast => ?_⟩
  rw [hrun]
  rw [← RecordDatum.exists_spineNZ_cutStart_iff_comp I.laws hRS hself heC hee heh he0 (Bend.readAll t) hc ℓ n hn hlast,
    RecordDatum.exists_cutStart_spineNZ_iff_atoms_comp I.laws (Bend.readAll t) hc ℓ n hn hlast atom hsum hle]
  constructor
  · rintro ⟨i, hi, h⟩
    have h' := (hpt t c htree hc hnat hQc ℓ n hn htop hlast (eι.symm ⟨i, hi⟩)).mp (by simpa using h)
    exact ⟨_, h'⟩
  · rintro ⟨i, h⟩
    exact ⟨(eι i).val, (eι i).isLt, (hpt t c htree hc hnat hQc ℓ n hn htop hlast i).mpr h⟩

/-- **The programs of the cap tests on the record legs** (Lemma 15.23): `keep` decodes the legs through the next
cap, requires the root label and the labels of the node of the cap to be `1` and tests the prefix through the cap at
the root; `same` requires equality of the raw keys, decodes the two tuples through the cap and decides the kernel of
the two passed states at the root. -/
theorem capTestPhysPrograms_of (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    {Q : Fin I.datum.signature.coupons → Prop}
    (hQ : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []), C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse Q c)
    (hRS : I.datum.RootScalarAt I.laws) (hself : I.datum.star I.datum.root = I.datum.root)
    (rp : Program (ℕ × (List ExprToken × List (Fin I.d))) Bool
        (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d)))) BB)
    (hrp : ∀ {w : List (Fin I.datum.letters)} (t : Expr I.datum.signature [] w) (c : Expr I.datum.signature w []),
        Bend.IsFlatTreeState t → IsCapSystem c → I.datum.CapsNatural I.laws c → I.datum.CapsUse Q c →
        ∀ (ℓ : Expr.Labels I.datum.Perms I.datum.readerCount (Expr.comp (Bend.readAll t) c)) (n : ℕ),
          n ≤ I.datum.capCount c → I.datum.topLabel _ ℓ = 1 →
          I.datum.lastLab (Expr.comp (Bend.readAll t) c) ℓ (n + 1) = 1 →
            (rp.run (n, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode I.code I.hr _ ℓ)) = true ↔
              ∃ s, I.datum.spineNZ I.laws (Expr.comp (Bend.readAll t) c) ℓ (I.datum.rootStart s) (n + 1)))
    (kp : Program ((ℕ × (List ExprToken × List (Fin I.d))) × List (Fin I.d)) Bool
        (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding I.d))))
          (listBitEncoding (finBitEncoding I.d))) BB)
    (hkp : ∀ {w : List (Fin I.datum.letters)} (t : Expr I.datum.signature [] w) (c : Expr I.datum.signature w []),
        Bend.IsFlatTreeState t → IsCapSystem c → I.datum.CapsNatural I.laws c → I.datum.CapsUse Q c →
        ∀ (ℓ ℓ' : Expr.Labels I.datum.Perms I.datum.readerCount (Expr.comp (Bend.readAll t) c)) (j : ℕ),
          j < I.datum.capCount c → I.datum.topLabel _ ℓ = 1 → I.datum.topLabel _ ℓ' = 1 →
          I.datum.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 →
          I.datum.lastLab (Expr.comp (Bend.readAll t) c) ℓ' (j + 1) = 1 →
          (∃ s, I.datum.spineNZ I.laws (Expr.comp (Bend.readAll t) c) ℓ (I.datum.rootStart s) (j + 1)) →
          (∃ s, I.datum.spineNZ I.laws (Expr.comp (Bend.readAll t) c) ℓ' (I.datum.rootStart s) (j + 1)) →
            (kp.run ((j, ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode I.code I.hr _ ℓ)),
                Expr.encode I.code I.hr _ ℓ') = true ↔
              (∑ s, ∑ s', I.datum.spineK0 I.laws (Expr.comp (Bend.readAll t) c) ℓ (I.datum.rootStart s) ℓ'
                (I.datum.rootStart s') (j + 1)) ≠ 0)) :
    CapTestPhysPrograms I C CL := by
  let OB := oddContextBits D period I.ι
  let WQ := prodBitEncoding (Summation.wordBits q) (Summation.wordBits q)
  let xK := (projectSecond NB OB).comp (projectFirst (prodBitEncoding NB OB) (Summation.wordBits q))
  let jK := (projectFirst NB OB).comp (projectFirst (prodBitEncoding NB OB) (Summation.wordBits q))
  let legsK := projectSecond (prodBitEncoding NB OB) (Summation.wordBits q)
  let xS := (projectSecond NB OB).comp (projectFirst (prodBitEncoding NB OB) WQ)
  let jS := (projectFirst NB OB).comp (projectFirst (prodBitEncoding NB OB) WQ)
  let legsS := projectSecond (prodBitEncoding NB OB) WQ
  refine ⟨(I.datum.keepPhysCore I.code CL rp).comp ((jK.fanout ((C.exprProgram.comp xK).fanout
      ((kindProgramOf C.toRecordCompilationProgram).comp xK))).fanout legsK),
    (I.datum.samePhysCore I.code CL kp).comp ((jS.fanout ((C.exprProgram.comp xS).fanout
      ((kindProgramOf C.toRecordCompilationProgram).comp xS))).fanout legsS),
    fun x j a hj ha => ?_, fun x j a b hj ha hb => ?_⟩
  · have hrun : ((I.datum.keepPhysCore I.code CL rp).comp ((jK.fanout ((C.exprProgram.comp xK).fanout
        ((kindProgramOf C.toRecordCompilationProgram).comp xK))).fanout legsK)).run ((j, x), List.ofFn a) =
        (I.datum.keepPhysCore I.code CL rp).run
          ((j, ((C.expr x).tokens, List.ofFn (Expr.kindAt (C.expr x)))), List.ofFn a) := by
      show (I.datum.keepPhysCore I.code CL rp).run
          ((j, (C.exprProgram.run x, (kindProgramOf C.toRecordCompilationProgram).run x)), List.ofFn a) = _
      rw [C.exprProgram_eq, kindProgramOf_run]
    rw [hrun]
    exact RecordDatum.keepPhysCore_iff hRS hself rp hrp (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))
      (RecordDatum.capsUseE_of (hQ x)) hj a ha
  · have hrun : ((I.datum.samePhysCore I.code CL kp).comp ((jS.fanout ((C.exprProgram.comp xS).fanout
        ((kindProgramOf C.toRecordCompilationProgram).comp xS))).fanout legsS)).run
          ((j, x), (List.ofFn a, List.ofFn b)) =
        (I.datum.samePhysCore I.code CL kp).run
          ((j, ((C.expr x).tokens, List.ofFn (Expr.kindAt (C.expr x)))), (List.ofFn a, List.ofFn b)) := by
      show (I.datum.samePhysCore I.code CL kp).run
          ((j, (C.exprProgram.run x, (kindProgramOf C.toRecordCompilationProgram).run x)),
            (List.ofFn a, List.ofFn b)) = _
      rw [C.exprProgram_eq, kindProgramOf_run]
    rw [hrun]
    exact RecordDatum.samePhysCore_iff kp hkp (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))
      (RecordDatum.capsUseE_of (hQ x)) hj a b ha hb

end Programs

end SymPlGH.Evaluation.Odd.Record
