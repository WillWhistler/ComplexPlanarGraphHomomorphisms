module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSitesAdded

/-!
# The fact (R1) at a reached island site (Section 14.10; proof of Lemma 14.23)

A site reached along the public flow lies among the leaves of the root (`subFlow_range`), and a position carried by a
letter of the root at a leaf of the site is carried by that letter in the site (`letterVals_subFlow_rev`), read at its
own slices with its leaves numbered from `0` (`letterVals_site_of_root`). So the letter `(ol, 0)` of the identity leg of
a listed readout of the site, which is the letter of the backward leg of the rank of an added position
(`bwdLegLetter_of_rank`), carries in the site the value printed at that leg (`letterVal_site_bwdLeg`). The public
output at an output letter whose public origin is the output of an occurrence is the value carried by `(ol, 0)`
(the public fact of the site), the private origin there is an unframed added variable of the converted tuple, which
holds the printed value (`slotVal_fill_added`); so the two outputs agree there (`islandOccOut_site`, the fact (R1) of
`IslandReadings` at one output letter).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Sub

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool} {y t : List (Fin d)}

/-- **A subterm reached along the flow lies among the leaves of the expression.** -/
theorem subFlow_range {e : CExpr R₀.signature} {vbe tbe oe : ℕ} {ρe : H} {σe : TSel R₀.readerCount}
    {c : CExpr R₀.signature} {vb tb o : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : SubFlow T hreaders code act inProgram outP X ws letterCup couponOutL tabF carries y t e vbe tbe oe ρe σe c vb tb o ρ σ) :
    o ≤ oe ∧ oe + leafCount e ≤ o + leafCount c := by
  induction h with
  | here => exact ⟨le_refl _, le_refl _⟩
  | compL _ _ ih => simp only [leafCount] at ih ⊢; omega
  | compR _ _ ih => simp only [leafCount] at ih ⊢; omega
  | tensorL _ ih => simp only [leafCount] at ih ⊢; omega
  | tensorR _ ih => simp only [leafCount] at ih ⊢; omega

/-- **A position carried by a letter of the expression at a leaf of a reached subterm is carried by that letter in
the subterm.** -/
theorem letterVals_subFlow_rev {e : CExpr R₀.signature} {vbe tbe oe : ℕ} {ρe : H} {σe : TSel R₀.readerCount}
    {c : CExpr R₀.signature} {vb tb o : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : SubFlow T hreaders code act inProgram outP X ws letterCup couponOutL tabF carries y t e vbe tbe oe ρe σe c vb tb o ρ σ)
    (x : ℕ × ℕ) (v : ℕ) (hx₁ : oe ≤ x.1) (hx₂ : x.1 < oe + leafCount e) :
    (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ →
      (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρe e vbe tbe oe y t σe := by
  induction h with
  | here => exact id
  | @compL f g vb tb o ρ σ _ hs ih =>
      intro hm
      have hr := subFlow_range hs
      simp only [letterVals, List.mem_append] at hm
      rcases hm with hm | hm
      · exact ih hm
      · have := letterVals_range (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF)
          _ g _ _ _ y t _ x v hm
        omega
  | @compR f g vb tb o ρ σ _ hs ih =>
      intro hm
      have hr := subFlow_range hs
      simp only [letterVals, List.mem_append] at hm
      rcases hm with hm | hm
      · have := letterVals_range (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF)
          _ f _ _ _ y t _ x v hm
        omega
      · exact ih hm
  | @tensorL f g vb tb o ρ σ hs ih =>
      intro hm
      have hr := subFlow_range hs
      simp only [letterVals, List.mem_append] at hm
      rcases hm with hm | hm
      · exact ih hm
      · have := letterVals_range (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF)
          _ g _ _ _ y t _ x v hm
        omega
  | @tensorR f g vb tb o ρ σ hs ih =>
      intro hm
      have hr := subFlow_range hs
      simp only [letterVals, List.mem_append] at hm
      rcases hm with hm | hm
      · have := letterVals_range (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF)
          _ f _ _ _ y t _ x v hm
        omega
      · exact ih hm

/-- **A subterm read from `0` at its slices is read at its offsets**: the output of the flow of the slices from `0` is
the output of the flow of the subterm at its offsets. -/
theorem flowAt_zero_slices (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (σ : TSel R₀.readerCount) :
    flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 ((y.drop vb).take (nVars c))
        ((t.drop tb).take (nTurns X ws letterCup c)) σ =
      flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ := by
  simp only [flowAt, List.drop_zero, List.take_take, Nat.min_self]

end Sub

section SiteOf

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}

/-- **A position carried by a letter of the expression at a leaf of a reached site is carried by the corresponding
letter of the site read at its own slices** with its leaves numbered from `0` (the converse of
`letterVals_site_root`). -/
theorem letterVals_site_of_root {c e : CExpr R₀.signature} {vb tb oe vbc tbc oc : ℕ} {ρe ρ : H}
    {σe σ : TSel R₀.readerCount} (y t : List (Fin d))
    (hsub : SubFlow T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF carries y t e vb tb
      oe ρe σe c vbc tbc oc ρ σ)
    (x : ℕ × ℕ) (v : ℕ) (hx : x.1 < leafCount e)
    (hm : ((x.1 + oe, x.2), v) ∈ letterVals T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL
      tabF ρ c vbc tbc oc y t σ) :
    (x, v) ∈ letterVals T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρe e 0 0 0
      ((y.drop vb).take (nVars e)) ((t.drop tb).take (nTurns X ws letterCup e)) σe := by
  have h1 := letterVals_subFlow_rev hsub (x.1 + oe, x.2) v (by simp) (by simp; omega) hm
  have h := letterVals_sameOK (T := T) (hreaders := hreaders) (code := code) (act := act) (couponOutL := couponOutL)
    (X := X) (X' := X) (ws := ws) (ws' := ws) (letterCup := letterCup) (letterCup' := letterCup) (tabF := tabF)
    (tabF' := tabF) (y := y) (y' := (y.drop vb).take (nVars e)) (t := t)
    (t' := (t.drop tb).take (nTurns X ws letterCup e)) rfl e (sameOK_self e) ρe vb 0 tb 0 oe 0 σe
    (by simp) (by simp) _ h1
  have h' : mvLet oe 0 ((x.1 + oe, x.2), v) = (x, v) := by simp [mvLet]
  rwa [h'] at h

end SiteOf

section OccOut

variable {Q : PlusData} (Cat : PlusCatalogue Q) (K : RecordKit) (r : Record)
  {RT : RecordDatum Q.L} {G : Type} [Group G] {TL : LiftedLetters RT Q.R.letters G} {act : G → RT.Perms → RT.Perms}
  {code : RT.Perms ↪ Fin Q.labels}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = Q.R.readerCount a}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [Q.X.letterOf a, Q.X.letterOf (dualLetter a)]}
  {couponOutL : G → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → G → List (Fin Q.labels) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {carries : Fin Q.R.signature.coupons → Bool}
  {X' : CompressedExpansion Q.R.signature} {ws' : WordProgram}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → G → List (Fin Q.labels) → TSel Q.R.readerCount → TSel Q.R.readerCount}

/-- **The letter of the backward leg at a leaf of a reached site carries, in the site read at its slices, the value
printed at the leg.** -/
theorem letterVal_site_bwdLeg (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels)
    (hpv : PrintsLegs Cat K r TL (act := act) code pvU) (z t : List (Fin Q.labels))
    (hR : ReadsRange (Record.plusD Cat K r) z)
    (hroot : LettersOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF (plusPasses (Record.tws Cat K r)) tabTurns 1
      (Record.plusD Cat K r) 0 0 0 z t [])
    (hrootS : SelsOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF 1 (Record.plusD Cat K r) 0 0 z t [])
    {e : CExpr Q.R.signature} {vb tb oe : ℕ} {ρ : G} {σ : TSel Q.R.readerCount}
    (hsub : SubFlow TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF carries z t e vb tb oe ρ σ (Record.plusD Cat K r) 0 0 0 1 [])
    (kk : ℕ) (hkk : kk < (Record.bwdLegs Cat K r).length) (ol : ℕ) (hol : ol < leafCount e)
    (hleg : Record.bwdLegLetter Cat K r kk = (ol + oe, 0)) :
    ((ol, 0), (pvU z kk).val) ∈ letterVals TL hreaders code act (inPC TL Q.X (Record.tws Cat K r))
      (outPC TL Q.X (Record.tws Cat K r)) Q.X (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 0
      ((z.drop vb).take (nVars e)) ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ := by
  have h := (printsLegs_letterVal Cat K r TL code pvU hpv z t hR hroot hrootS kk hkk).1
  rw [hleg] at h
  exact letterVals_site_of_root z t hsub (ol, 0) _ hol h

/-- **The fact (R1) at one output letter of a reached island site** (`IslandReadings`): at an output letter `k` of the
site whose public output is the value carried by the letter `(ol, 0)` of an identity leg of the site (the public fact
of the site), whose private origin is an unframed variable `iv` of the private site, the private tuple being the
converted tuple, whose position `vb' + iv` is added, with the leg of its rank at the leaf of the identity leg
(`bwdLegLetter_of_rank`), the private output there is the public one. -/
theorem islandOccOut_site (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels)
    (hpv : PrintsLegs Cat K r TL (act := act) code pvU) {N : ℕ} (z : Fin N → Fin Q.labels) (t : List (Fin Q.labels))
    (hR : ReadsRange (Record.plusD Cat K r) (List.ofFn z))
    (hroot : LettersOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF (plusPasses (Record.tws Cat K r)) tabTurns 1
      (Record.plusD Cat K r) 0 0 0 (List.ofFn z) t [])
    (hrootS : SelsOK TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF 1 (Record.plusD Cat K r) 0 0 (List.ofFn z) t [])
    {e e' : CExpr Q.R.signature} {vb tb oe : ℕ} {ρ : G} {σ : TSel Q.R.readerCount}
    (hsub : SubFlow TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) letterCup couponOutL tabF carries (List.ofFn z) t e vb tb oe ρ σ (Record.plusD Cat K r)
      0 0 0 1 [])
    (dflt : Fin Q.labels) (src : List (Option ℕ)) {M : ℕ} (hM : src.length = M) (vb' : ℕ) (ts' : List (Fin Q.labels))
    {carries' : Fin Q.R.signature.coupons → Bool} {tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
    {tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
    (hV' : FlowValL TL hreaders code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' couponOutL carries' tabF'
      tabOrig' tabSteps' ρ e' 0 0 (((fillTuple dflt src (List.ofFn z)
        (List.ofFn (addedVal (M := M) pvU src z))).drop vb').take (nVars e')) ts' σ)
    (k : ℕ) (hk' : k < (outLettersC X' ws' e').length)
    (ol : ℕ) (q : ℕ × Bool) (hql : (ol, CExpr.identity q) ∈ leavesFrom e 0)
    (hPub : ∀ w, ((ol, 0), w) ∈ letterVals TL hreaders code act (inPC TL Q.X (Record.tws Cat K r))
        (outPC TL Q.X (Record.tws Cat K r)) Q.X (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 0
        (((List.ofFn z).drop vb).take (nVars e)) ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ →
      Q.R.posOf (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r))
        Q.X (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 (((List.ofFn z).drop vb).take (nVars e))
        ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ) k = w)
    (iv : ℕ) (hiv : iv < nVars e') (hj : src[vb' + iv]? = some none)
    (hO : (outFlowL TL code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' tabOrig' ρ e' 0 0
      (((fillTuple dflt src (List.ofFn z) (List.ofFn (addedVal (M := M) pvU src z))).drop vb').take (nVars e'))).getD k
      FOrig.dflt = (.var iv, 1))
    (cA : CExpr Q.R.signature) (srcA : List (Option ℕ))
    (hrank : ∃ p, srcA[vb' + iv]? = some (some p) ∧ ∃ hk : addedRank src (vb' + iv) < (Record.bwdLegs Cat K r).length,
      (((Record.bwdLegs Cat K r)[addedRank src (vb' + iv)].1, 1), p) ∈ varLetters cA 0 0)
    (hsite : ∀ p, srcA[vb' + iv]? = some (some p) → ((ol + oe, 1), p) ∈ varLetters cA 0 0) :
    Q.R.posOf (flowAt TL hreaders code act (inPC TL X' ws') (outPC TL X' ws') X' ws' letterCup' couponOutL tabF' ρ e'
        0 0 (((fillTuple dflt src (List.ofFn z) (List.ofFn (addedVal (M := M) pvU src z))).drop vb').take (nVars e'))
        ts' σ) k =
      Q.R.posOf (flowAt TL hreaders code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
        (Record.tws Cat K r) letterCup couponOutL tabF ρ e 0 0 (((List.ofFn z).drop vb).take (nVars e))
        ((t.drop tb).take (nTurns Q.X (Record.tws Cat K r) letterCup e)) σ) k := by
  obtain ⟨hkk, hleg⟩ := bwdLegLetter_of_rank Cat K r cA src srcA (vb' + iv) (ol + oe) hrank hsite
  have hol : ol < leafCount e := by
    have := leavesFrom_fst_bounds e 0 hql
    simpa using this.2
  have hw := letterVal_site_bwdLeg Cat K r pvU hpv (List.ofFn z) t hR hroot hrootS hsub _ hkk ol hol hleg
  have hval := slotVal_fill_added (Q := Q) dflt src hM z pvU vb' (nVars e') iv hiv hj
  exact islandOccOut_moved Cat K r pvU hpv (List.ofFn z) t hR hroot hrootS hsub _ ts' hV' _ hkk (ol, 0)
    (by simpa using hleg.symm) _ hw k hk' 1 (by rw [hPub _ hw]; rfl) iv hval hO

end OccOut

end SymPlGH.Paper.Section14Record
