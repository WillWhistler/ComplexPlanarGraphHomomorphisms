module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripStart
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripHole
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripKitCoord
public import SymPlGH.Paper.Section14RecordPlusEntryValuesSorts
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKinds

/-!
# The typed letter of the far letter of a strip and of the letter of its cup (Section 14.10, Lemma 14.47; Lemma 14.37)

A leaf at a position read at a right lift is a leaf of the expression read at that lift (`leafInfo_sub_of_posAtL`).
In a hole of a matched context holding a detached node and its island core, the strip `n` of the core and the cup of the
inverse crossing of the crossing node `2 n + 1` of the node are read at one right lift. The cup and the table of the
strip are untwisted and the letter `k` of `Y` sits at the place `k` of both, so a typed letter of the letter `k` of the
cup has the sort of the typed letter of the far letter `k` of the strip (`stripBranch_endSort`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Leaves

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] {outP : CExpr R₀.signature → H}

/-- **A leaf at a position read at a right lift is a leaf of the expression read at that lift.** -/
theorem leafInfo_sub_of_posAtL {ρ : H} {c J : CExpr R₀.signature} {o i vb : ℕ} {ρ' : H}
    (h : PosAtL outP ρ c J o i vb ρ') :
    ∀ x ∈ leafInfo (outP := outP) ρ' J o, x ∈ leafInfo (outP := outP) ρ c 0 := by
  induction h with
  | refl => exact fun x hx => hx
  | compL _ ih => exact fun x hx => ih x (by simp [leafInfo, hx])
  | compR _ ih => exact fun x hx => ih x (by simp [leafInfo, hx])
  | tens_l _ ih => exact fun x hx => ih x (by simp [leafInfo, hx])
  | tens_r _ ih => exact fun x hx => ih x (by simp [leafInfo, hx])

end Leaves

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' ws₀ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)}
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
    0 0 0 0 1 σ)

include hlo hM in
/-- **A typed letter of the letter `k` of the cup of the inverse crossing of a crossing node has the sort of the typed
letter of the far letter `k` of the strip standing for it** (Lemma 14.47): in a hole holding a tree
`tm` and an enlarged tree `body` with their strips matched (`StripPart`) at one right lift, both fillings typed by
letters, the colour wire and the empty word of no permutation and the targets of the strip tables untwisted, the strip
`n` of `body` at its leaf `os` and the cup `2 n + 1` of `tm` at its leaf `oc + 2`. -/
theorem stripBranch_endSort (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (cs : Bool) (hcolC : outPC T X ws (.identity (Cat.colourPort ws₀ cs false)) = 1)
    (hempC : portWordAt ws (Cat.emptyAddr ws₀, false) = [])
    (htypL : LetTyped X ws K.fillL) (htypR : LetTyped X' ws' K.fillR)
    {e e' : CExpr Q.R.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE') (fc : Fin Q.R.signature.coupons → Bool)
    (c₁ : Fin d) (I : IslandPorts Q.R.signature) (stripL : ℕ → Bool) {tm body : CExpr Q.R.signature}
    {oT iT vbT oB iB vbB : ℕ} {ρT : H} (hTm : PosAtL (outPC T X ws) ρE e tm oT iT vbT ρT)
    (hBd : PosAtL (outPC T X' ws') ρE e' body oB iB vbB ρT)
    (hSP : StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs tm body)
    (htw : ∀ (o l : ℕ) (u : ℕ × Bool), (o, CExpr.table l I.leg u) ∈ leavesFrom body 0 →
      wordPerm T.σ ((portWordAt ws' u).map X'.letterOf) = 1)
    {n os oc : ℕ} (hos : (stripOffs stripL body 0)[n]? = some os) (hoc : (cupOffs tm 0)[2 * n + 1]? = some (oc + 2)) :
    ∃ (Yw : Word) (k₁ : ℕ), (os, CExpr.table (I.labSl Yw) I.leg (I.wp (k₁ + 2))) ∈ leavesFrom body 0 ∧
      (os + 1, CExpr.identity (I.wp k₁)) ∈ leavesFrom body 0 ∧ ∀ k < (portWordAt ws' (I.wp k₁)).length, ∀ a : Fin RT.letters,
        LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 (oE + oT + oc + 2, k) a →
        ∃ a', LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0
            (oE' + oB + os, (portWordAt ws' I.leg).length + k) a' ∧ RT.letterSort a' = RT.letterSort a := by
  obtain ⟨-, hS⟩ := hSP
  obtain ⟨Yw, k₁, ec, os', is, vbs, Y, Yd, cj, oc', ic, vbc, p, h1, h2, hpos, hw0, -, -, -, -⟩ :=
    hS n (List.getElem?_eq_some_iff.mp hos).1
  rw [hos] at h1
  cases h1
  rw [hoc] at h2
  obtain rfl : oc = oc' := by simpa using h2
  obtain ⟨ρs, hs1, hs2⟩ := hpos ρT
  have hlv := leavesFrom_posAt hs1.posAtL.posAt
  refine ⟨Yw, k₁, hlv _ (by simp [stripNodeC, leavesFrom]), hlv _ (by simp [stripNodeC, leavesFrom, leafCount]),
    fun k hk a ha => ?_⟩
  obtain ⟨iE, iE', hE, hE'⟩ := posAtL_ctxHole hlo hH hM (PosAtL.refl (outP := outPC T X ws) (ρ := 1) (c := K.fillL))
    (PosAtL.refl (outP := outPC T X' ws') (ρ := 1) (c := K.fillR))
  have hcG := (hE.trans hTm).trans hs2.posAtL
  have hsG := (hE'.trans hBd).trans hs1.posAtL
  have htypC := letTyped_posAtL hcG htypL
  have htypS := letTyped_posAtL hsG htypR
  -- the words of the cup and of the crossing
  set Y' := portWordAt ws Y with hY'
  have hYd : (portWordAt ws Yd).map X.letterOf = (WordNode.dualWord Y').map X.letterOf := by
    have h := htypC.2.2
    simp only [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1,
      PlusCatalogue.crossPinv, PlusCatalogue.idPorts, outLettersC, inLettersC, hempC, List.map_nil,
      List.nil_append, List.append_nil, List.map_append, List.append_assoc] at h
    exact (List.append_cancel_left (List.append_cancel_left h)).symm
  -- the cup at its right lift
  have hcup := hcG
  simp only [PlusCatalogue.crossNodeC] at hcup
  have hc1 := hcup.compR.compL.tens_l
  simp only [PlusCatalogue.crossRight] at hc1
  have hc2 := hc1.compL.tens_l
  simp only [PlusCatalogue.crossRight1, PlusCatalogue.crossPinv] at hc2
  have hc3 := hc2.compL.tens_l
  have hLc : permLift (outPC T X ws (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.identity Y)))
      (permLift (outPC T X ws (Cat.idPorts ws₀ [])) (permLift (outPC T X ws (.identity Yd)) ρs)) = ρs := by
    have e1 : outPC T X ws (.tensor (.identity (Cat.colourPort ws₀ cs false)) (.identity Y)) =
        wordPerm T.σ (Y'.map X.letterOf) := by
      have := hcolC
      simp only [outPC, outLettersC] at this ⊢
      rw [wordPerm_append, this, mul_one]
    have e2 : outPC T X ws (Cat.idPorts ws₀ []) = 1 := by
      simp [outPC, outLettersC, PlusCatalogue.idPorts, hempC]
    have e3 : outPC T X ws (.identity Yd) = (wordPerm T.σ (Y'.map X.letterOf))⁻¹ := by
      simp only [outPC, outLettersC]
      rw [hYd]
      have := LiftedLetters.wordPerm_dualWord T X.letterOf hσ Y'
      exact eq_inv_of_mul_eq_one_left this
    rw [e1, e2, e3]
    simp [permLift]
  rw [hLc] at hc3
  have hcupO : oE + (oT + oc) + (1 + 1) = oE + oT + oc + 2 := by omega
  -- the typed letter of the cup
  have hmemC : (oE + oT + oc + 2, CExpr.cup Y, ρs) ∈ leafInfo (outP := outPC T X ws) 1 K.fillL 0 := by
    refine leafInfo_sub_of_posAtL hc3 _ ?_
    simp [leafInfo, leafCount]
  have hcupP : outPC T X ws (.cup Y) = 1 := by
    simp only [outPC, outLettersC, List.map_append, wordPerm_append]
    rw [← hY']
    exact LiftedLetters.wordPerm_dualWord T X.letterOf hσ Y'
  have hkY : k < Y'.length := by
    have := congrArg List.length hw0
    simp only [List.length_map] at this
    omega
  obtain ⟨b, hb⟩ : ∃ b, (T.word (Y'.map X.letterOf) ρs)[k]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by rw [LiftedLetters.length_word, List.length_map]; exact hkY)⟩
  have hab : RT.letterSort a = RT.letterSort b := by
    obtain ⟨e₀, he₀, k', hk'⟩ := ha
    have hoff := leafEntry_offset (RT := RT) (a := a) (outP := outPC T X ws) ws he₀ (hk'.imp And.left And.left)
    have heq := leafInfo_unique (outP := outPC T X ws) 1 K.fillL 0 e₀ _ he₀ hmemC hoff.symm
    subst heq
    rcases hk' with ⟨hx, -⟩ | ⟨hx, ha'⟩
    · simp [runSrc] at hx
    · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨hlt, hze⟩ := List.getElem?_eq_some_iff.mp hz
      have hw2 : T.word (outLettersC X ws (.cup Y)) (permLift (outPC T X ws (.cup Y)) ρs) =
          T.word ((Y' ++ WordNode.dualWord Y').map X.letterOf) ρs := by
        rw [hcupP]; simp [permLift, outLettersC, hY']
      rw [hw2] at ha'
      simp only [runTgt, lettersAt, List.length_append, List.length_map, List.length_range, List.length_reverse]
        at hlt hze
      have hYl : Y'.length = (portWordAt ws Y).length := by rw [hY']
      have hb1 : (T.word ((Y' ++ WordNode.dualWord Y').map X.letterOf) ρs)[k]? = some b := by
        rw [List.map_append, T.word_append, List.getElem?_append_left (by
          rw [LiftedLetters.length_word, List.length_map]; exact hkY)]
        exact hb
      by_cases hkk : k' < Y'.length
      · rw [List.getElem_append_left (by simp; exact hkk)] at hze
        simp only [List.getElem_map, List.getElem_range] at hze
        subst hze
        simp only [Prod.mk.injEq] at hzx
        obtain ⟨-, rfl⟩ := hzx
        rw [ha'] at hb1
        cases hb1
        rfl
      · rw [List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)] at hze
        simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
          List.length_range] at hze
        subst hze
        simp only [Prod.mk.injEq] at hzx
        obtain ⟨-, hkz⟩ := hzx
        have hb2 := word_cup_dual (T := T) (X := X) hσ hdualL Y' ρs hkY hb1
        rw [show Y'.length + (Y'.length - 1 - k) = k' by omega, ha'] at hb2
        cases hb2
        exact hds b
  -- the far letter of the strip at the same right lift
  have hst := hsG
  simp only [stripNodeC] at hst
  have ht1 := hst.compL
  have hmemT : (oE' + oB + os, CExpr.table (I.labSl Yw) I.leg (I.wp (k₁ + 2)), ρs) ∈
      leafInfo (outP := outPC T X' ws') 1 K.fillR 0 := by
    refine leafInfo_sub_of_posAtL ht1 _ ?_
    simp [leafInfo]
  have htyT := htypS.2.2
  simp only [stripNodeC, outLettersC, inLettersC, List.append_assoc] at htyT
  have htw' := htw os (I.labSl Yw) (I.wp (k₁ + 2)) (hlv _ (by simp [stripNodeC, leavesFrom]))
  have hkT : k < (portWordAt ws' (I.wp (k₁ + 2))).length := by
    have := congrArg List.length htyT
    simp only [List.length_map, List.length_append] at this
    omega
  refine ⟨b, ⟨_, hmemT, k, Or.inr ⟨?_, ?_⟩⟩, hab.symm⟩
  · simp [runTgt, hkT]
  · show (T.word (outLettersC X' ws' (.table (I.labSl Yw) I.leg (I.wp (k₁ + 2))))
      (permLift (outPC T X' ws' (.table (I.labSl Yw) I.leg (I.wp (k₁ + 2)))) ρs))[k]? = some b
    have hp1 : outPC T X' ws' (.table (I.labSl Yw) I.leg (I.wp (k₁ + 2))) = 1 := htw'
    rw [hp1]
    simp only [permLift, inv_one, one_mul, outLettersC]
    rw [htyT, T.word_append, List.getElem?_append_left (by
      rw [LiftedLetters.length_word, List.length_map]; exact hk), hw0]
    exact hb

include hlo hM in
/-- **A typed letter of the letter `k` of the cup `2 n + 1` of a detached node in a hole has the sort of the typed letter
of the far letter `k` of the strip `n` of its island core** (Lemma 14.47): `stripBranch_endSort`
at a hole holding a detached node of `D⁺` and its island core, as `stripBranch_hole`. -/
theorem stripBranch_hole_endSort (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (cs : Bool) (hcolC : outPC T X ws (.identity (Cat.colourPort ws₀ cs false)) = 1)
    (hempC : portWordAt ws (Cat.emptyAddr ws₀, false) = [])
    (htypL : LetTyped X ws K.fillL) (htypR : LetTyped X' ws' K.fillR)
    (fc : Fin Q.R.signature.coupons → Bool) (c₁ : Fin d)
    (I : IslandPorts Q.R.signature) (stripL : ℕ → Bool) {incl one tm R rd body : CExpr Q.R.signature}
    {cpT cpF pe pN : ℕ × Bool} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 1 0 0
      (.comp incl (.comp (.tensor (.identity cpT) (.tensor (.comp one tm) (.identity cpF))) R))
      (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
      vbE vbE' ρE oE oE')
    (hincl : cupOffs incl 0 = []) (hone : cupOffs one 0 = []) (hrd : stripOffs stripL rd 0 = [])
    (hCl : stripL I.labCl = false) (hCu : stripL I.labCu = false)
    (hcol : outPC T X ws (.identity cpF) = 1)
    (hSP : StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs tm body)
    (htw : ∀ (o l : ℕ) (u : ℕ × Bool), (o, CExpr.table l I.leg u) ∈
      leavesFrom (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root)
        (.comp (.table I.labCu I.root I.leg) body)))) 0 →
      wordPerm T.σ ((portWordAt ws' u).map X'.letterOf) = 1)
    {n os : ℕ} (hn : (stripOffs stripL
      (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
        0)[n]? = some os) :
    ∃ (oc : ℕ) (Yw : Word) (k₁ : ℕ),
      (cupOffs (.comp incl (.comp (.tensor (.identity cpT) (.tensor (.comp one tm) (.identity cpF))) R)) 0)[2 * n + 1]? =
        some oc ∧
      (os, CExpr.table (I.labSl Yw) I.leg (I.wp (k₁ + 2))) ∈ leavesFrom
        (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
          0 ∧
      (os + 1, CExpr.identity (I.wp k₁)) ∈ leavesFrom
        (.tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body))))
          0 ∧
      ∀ k < (portWordAt ws' (I.wp k₁)).length, ∀ a : Fin RT.letters,
        LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 (oE + oc, k) a →
        ∃ a', LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0
            (oE' + os, (portWordAt ws' I.leg).length + k) a' ∧ RT.letterSort a' = RT.letterSort a := by
  set e : CExpr Q.R.signature :=
    .comp incl (.comp (.tensor (.identity cpT) (.tensor (.comp one tm) (.identity cpF))) R) with he
  set e' : CExpr Q.R.signature :=
    .tensor (.identity pe) (.comp rd (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body)))
    with he'
  have hTm : ∃ iT, PosAtL (outPC T X ws) ρE e tm (leafCount incl + 1 + leafCount one) iT
      (nVars incl + nVars one) ρE := by
    have h := ((((PosAtL.refl (outP := outPC T X ws) (ρ := ρE) (c := e)).compR).compL).tens_r).tens_l.compR
    rw [hcol] at h
    simp only [permLift, inv_one, one_mul] at h
    exact ⟨_, h.congr_ov (by simp [leafCount]) (by simp [nVars, CExpr.varKinds])⟩
  obtain ⟨iT, hTm⟩ := hTm
  have hBd : ∃ iB, PosAtL (outPC T X' ws') ρE e' body (1 + leafCount rd + 1 + 1) iB (nVars rd) ρE := by
    have h := ((((PosAtL.refl (outP := outPC T X' ws') (ρ := ρE) (c := e')).tens_r).compR).compR).compR
    exact ⟨_, h.congr_ov (by simp [leafCount]) (by simp [nVars, CExpr.varKinds])⟩
  obtain ⟨iB, hBd⟩ := hBd
  have hso := stripOffs_islandE stripL pe rd body I.labCl I.labCu pN I.root I.leg hrd hCl hCu
  rw [hso, List.getElem?_map] at hn
  obtain ⟨osb, hosb, rfl⟩ := Option.map_eq_some_iff.mp hn
  have hnl : n < (stripOffs stripL body 0).length := (List.getElem?_eq_some_iff.mp hosb).1
  have hlvB := leavesFrom_posAt hBd.posAt
  have hsh : ∀ x ∈ leavesFrom body 0, (x.1 + (1 + leafCount rd + 1 + 1), x.2) ∈ leavesFrom e' 0 := by
    intro x hx
    refine hlvB _ ?_
    rw [leavesFrom_offShift body 0 (1 + leafCount rd + 1 + 1)]
    exact List.mem_map.mpr ⟨x, hx, by simp⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, oc, -, -, -, -, h2, -⟩ := hSP.2 n hnl
  obtain ⟨Yw, k₁, hlT, hlI, hsort⟩ := stripBranch_endSort Cat hlo hM hσ hdualL hds cs hcolC hempC htypL htypR hH fc c₁ I
    stripL hTm hBd hSP (fun o l u hou => htw _ l u (hsh _ hou)) hosb h2
  have hco := cupOffs_detachedE incl one tm R cpT cpF hincl hone
  refine ⟨leafCount incl + 1 + leafCount one + (oc + 2), Yw, k₁, ?_, ?_, ?_, fun k hk a ha => ?_⟩
  · rw [hco, List.getElem?_append_left (by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp h2).1), List.getElem?_map, h2]
    simp only [Option.map_some]
    congr 1
    omega
  · have := hsh _ hlT
    simpa [Nat.add_comm] using this
  · have := hsh _ hlI
    rwa [show osb + 1 + (1 + leafCount rd + 1 + 1) = osb + (1 + leafCount rd + 1 + 1) + 1 by omega] at this
  · obtain ⟨a', ha', hs'⟩ := hsort k hk a (by
      rw [show oE + (leafCount incl + 1 + leafCount one) + oc + 2 =
        oE + (leafCount incl + 1 + leafCount one + (oc + 2)) by omega]
      exact ha)
    exact ⟨a', by
      rw [show oE' + (osb + (1 + leafCount rd + 1 + 1)) = oE' + (1 + leafCount rd + 1 + 1) + osb by omega]
      exact ha', hs'⟩

end SymPlGH.Paper.Section14Record
