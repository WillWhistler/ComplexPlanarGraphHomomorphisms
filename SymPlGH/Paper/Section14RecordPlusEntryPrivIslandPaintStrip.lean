module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintFrontier
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripCoord

/-!
# The target equations of the tree of a detached node from the strips of its island core (Section 14.10,
Lemma 14.47; proof of Lemma 14.23)

In a hole holding the tree `tm` of a detached node, whose island core in the second hole holds the enlarged tree
`body`, read at the same right lift with their strips matched (`StripPart`) and the tuples matched on their island
sites, the private colours of the letters of the target of the second hole satisfy the target equations of the tree
(`treeEqs_hole`): the crossing node on the frontier of `tm` with its second cup at the place `2n + 1` is the crossing
node of the strip `n` (`TgtIn.unique_comp`); in the strip the letter `m - 1 - k` of the identity of `Yᵛ` is joined to
the letter `k` of the identity of `Y` by the band back to the table, the share step between the two letters of the
target of the table carrying one turn coordinate, and the band to the identity of `Y`, with the move of the identity
of `Y` past the enlarged child (`stripTurn_chain`); and that move is the move of the identity of `Y` past the subtree
of the crossing node (`armMove_strip_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section StripTurn

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (sm : Fin R₀.letters → Bool) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (I : IslandPorts R₀.signature)

/-- **The letter `j` of the identity of `Yᵛ` of a strip** is the letter after those of `Y` and of the enlarged child in
the target of the strip. -/
theorem runTgt_stripNodeC_right (Yw : Word) (k₁ : ℕ) (ec : CExpr R₀.signature) (o j : ℕ)
    (hj : j < (portWordAt ws (I.wp (k₁ + 1))).length) :
    (runTgt ws (stripNodeC I Yw k₁ ec) o)[(portWordAt ws (I.wp k₁)).length + (runTgt ws ec 0).length + j]? =
      some ((o + 2 + leafCount ec, j), false) := by
  have l1 : ∀ o', (runTgt ws (CExpr.identity (S := R₀.signature) (I.wp k₁)) o').length =
      (portWordAt ws (I.wp k₁)).length := fun o' => by simp [runTgt, lettersAt]
  have l2 : ∀ o', (runTgt ws ec o').length = (runTgt ws ec 0).length := fun o' => length_runTgt_shift ec _ _
  simp only [stripNodeC, runTgt]
  rw [List.getElem?_append_right (by rw [paintLetters_length]; omega), paintLetters_length,
    show (portWordAt ws (I.wp k₁)).length + (runTgt ws ec 0).length + j - (portWordAt ws (I.wp k₁)).length =
      (runTgt ws ec 0).length + j by omega,
    List.getElem?_append_right (by rw [l2]; omega)]
  simp only [l2]
  rw [show (runTgt ws ec 0).length + j - (runTgt ws ec 0).length = j by omega]
  simp [lettersAt, hj, leafCount]
  all_goals omega

/-- **The letter `m - 1 - k` of the identity of `Yᵛ` of a strip is joined to the letter `k` of the identity of `Y`**,
by the band back to the target of the strip table, a share step and the band to the identity of `Y`, with the move of
the identity of `Y` past the enlarged child. -/
theorem stripTurn_chain {ρ : H} {c : CExpr R₀.signature} {Yw : Word} {k₁ : ℕ} {ec : CExpr R₀.signature}
    {o₀ i₀ vb₀ : ℕ} {ρs : H} (hpos : PosAtL outP ρ c (stripNodeC I Yw k₁ ec) o₀ i₀ vb₀ ρs) (y : List (Fin d))
    {k : ℕ} (hk : k < (portWordAt ws (I.wp k₁)).length)
    (hYd : (portWordAt ws (I.wp k₁)).length ≤ (portWordAt ws (I.wp (k₁ + 1))).length)
    (hlen : (portWordAt ws (I.wp k₁)).length + (inLen ws ec + ((portWordAt ws (I.wp k₁)).length - 1 - k)) <
      (portWordAt ws (I.wp (k₁ + 2))).length)
    (hsh : ShareJoins sm X ws letterCup tabTurns c (o₀, (portWordAt ws I.leg).length + k)
      (o₀, (portWordAt ws I.leg).length + ((portWordAt ws (I.wp k₁)).length +
        (inLen ws ec + ((portWordAt ws (I.wp k₁)).length - 1 - k))))) :
    ∃ t, LetterChainS sm X ws letterCup passes tabTurns c
        (o₀ + 2 + leafCount ec, (portWordAt ws (I.wp k₁)).length - 1 - k) t (o₀ + 1, k) ∧
      chainTransportS T code act inProgram outP X ws ρ c y t =
        armMove T code act inProgram outP X ws (.identity (I.wp k₁)) (.tensor ec (.identity (I.wp (k₁ + 1)))) ρs y vb₀ k := by
  set m := (portWordAt ws (I.wp k₁)).length with hm
  set k' := m + (inLen ws ec + (m - 1 - k)) with hk'
  have hc0 : (compPairs ws (stripNodeC I Yw k₁ ec) o₀)[0]? = some
      ((runTgt ws (CExpr.table (S := R₀.signature) (I.labSl Yw) I.leg (I.wp (k₁ + 2))) o₀).map Prod.fst,
        (runSrc ws (CExpr.tensor (.identity (I.wp k₁)) (.tensor ec (.identity (I.wp (k₁ + 1))))) (o₀ + 1)).map
          Prod.fst) := by
    simp [stripNodeC, compPairs, leafCount]
  have hband := compPairs_posAt hpos.posAt 0 _ hc0
  rw [Nat.add_zero] at hband
  have hm0 : (compMoves T code act inProgram outP X ws ρs (stripNodeC I Yw k₁ ec) vb₀ y)[0]? =
      some (fun k' => srcMoves T code act inProgram outP X ws ρs
        (.tensor (.identity (I.wp k₁)) (.tensor ec (.identity (I.wp (k₁ + 1))))) (vb₀ + 0) y k') := by
    simp [stripNodeC, compMoves, nVars, CExpr.varKinds]
  have hb := bandMoves_posAtL hpos y hm0
  simp only [Nat.add_zero] at hb
  -- the letters of the band
  have hT : ∀ j < (portWordAt ws (I.wp (k₁ + 2))).length,
      ((runTgt ws (CExpr.table (S := R₀.signature) (I.labSl Yw) I.leg (I.wp (k₁ + 2))) o₀).map Prod.fst)[j]? =
        some (o₀, (portWordAt ws I.leg).length + j) := fun j hj => by simp [runTgt, hj]
  have hS1 : ((runSrc ws (CExpr.tensor (.identity (I.wp k₁)) (.tensor ec (.identity (I.wp (k₁ + 1))))) (o₀ + 1)).map
      Prod.fst)[k]? = some (o₀ + 1, k) := by
    simp only [runSrc, List.map_append]
    rw [List.getElem?_append_left (by simp [lettersAt, ← hm, hk])]
    simp [lettersAt, ← hm, hk]
  have hS2 : ((runSrc ws (CExpr.tensor (.identity (I.wp k₁)) (.tensor ec (.identity (I.wp (k₁ + 1))))) (o₀ + 1)).map
      Prod.fst)[k']? = some (o₀ + 2 + leafCount ec, m - 1 - k) := by
    simp only [runSrc, List.map_append]
    rw [List.getElem?_append_right (by simp [lettersAt, ← hm]; omega),
      List.getElem?_append_right (by simp [lettersAt, ← hm, length_runSrc]; omega)]
    simp only [List.length_map, lettersAt, List.length_range, ← hm, length_runSrc]
    rw [show k' - m - inLen ws ec = m - 1 - k by omega]
    simp [show m - 1 - k < (portWordAt ws (I.wp (k₁ + 1))).length by omega, leafCount]
    all_goals omega
  -- the moves of the two bands
  have hmv1 : movesPerm (srcMoves T code act inProgram outP X ws ρs
      (.tensor (.identity (I.wp k₁)) (.tensor ec (.identity (I.wp (k₁ + 1))))) vb₀ y k') = 1 := by
    have h1 : ¬ (k' < inLen ws (CExpr.identity (S := R₀.signature) (I.wp k₁))) := by simp [inLen, ← hm]; omega
    have h2 : ¬ (k' - inLen ws (CExpr.identity (S := R₀.signature) (I.wp k₁)) < inLen ws ec) := by
      simp [inLen, ← hm]; omega
    simp only [srcMoves, h1, h2, ↓reduceIte, movesPerm]
  have hmv2 : movesPerm (srcMoves T code act inProgram outP X ws ρs
      (.tensor (.identity (I.wp k₁)) (.tensor ec (.identity (I.wp (k₁ + 1))))) vb₀ y k) =
      armMove T code act inProgram outP X ws (.identity (I.wp k₁)) (.tensor ec (.identity (I.wp (k₁ + 1)))) ρs y vb₀ k := by
    have h1 : k < inLen ws (CExpr.identity (S := R₀.signature) (I.wp k₁)) := hk
    simp only [srcMoves, h1, ↓reduceIte, movesPerm, one_mul, armMove]
  refine ⟨[(some (.band i₀ k'), false), (none, true), (some (.band i₀ k), true)],
    ⟨(o₀, (portWordAt ws I.leg).length + k'), ⟨_, _, hband, hT k' hlen, hS2⟩,
      ⟨(o₀, (portWordAt ws I.leg).length + k), shareJoins_symm X ws sm letterCup tabTurns hsh,
        ⟨(o₀ + 1, k), ⟨_, _, hband, hT k (by omega), hS1⟩, rfl⟩⟩⟩, ?_⟩
  simp only [chainTransportS, stepPerm, stepMoves, Bool.false_eq_true, ↓reduceIte, hb, hmv1, hmv2, inv_one,
    mul_one, one_mul]

end StripTurn

section Hole

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' ws₀ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)} {passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin Q.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

/-- **The private colours of the target of a hole**: the private colour of the letter at the place `j` of the target
of the second site, the empty colour past its end. -/
def holeColours (T : LiftedLetters RT Q.R.letters H) (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
    (sm : Fin Q.R.letters → Bool) (X' : CompressedExpansion Q.R.signature) (ws' : WordProgram)
    (letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
    (passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    (c' : CExpr Q.R.signature) (y' : List (Fin d)) (e' : CExpr Q.R.signature) (oE' : ℕ) (b : Bool) (j : ℕ) :
    SiteColour :=
  match holeBnd ws' e' oE' b j with
  | some x' => privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' 1 c' y' x'
  | none => SiteColour.bot

theorem holeColours_of {T : LiftedLetters RT Q.R.letters H} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
    {c' e' : CExpr Q.R.signature} {oE' : ℕ} {b : Bool} {j : ℕ} {x' : ℕ × ℕ} (h : holeBnd ws' e' oE' b j = some x') :
    holeColours T code act sm X' ws' letterCup' passes' tabTurns' c' y' e' oE' b j =
      privColour T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes' tabTurns' 1 c' y' x' := by
  simp [holeColours, h]

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
    0 0 0 0 1 σ)

include hlo hM in
/-- **The private colours of the target of the second hole satisfy the target equations of the tree** (Lemma
14.47). -/
theorem treeEqs_hole (hactOne : ∀ t, act t 1 = 1) {e e' : CExpr Q.R.signature} {vbE vbE' : ℕ} {ρE : H}
    {oE oE' : ℕ} (hH : CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE') (fc : Fin Q.R.signature.coupons → Bool)
    (c₁ : Fin d) (I : IslandPorts Q.R.signature) (stripL : ℕ → Bool) (cs : Bool) {tm body : CExpr Q.R.signature}
    {oT iT vbT oB iB vbB : ℕ} {ρT : H} (hTm : PosAtL (outPC T X ws) ρE e tm oT iT vbT ρT)
    (hBd : PosAtL (outPC T X' ws') ρE e' body oB iB vbB ρT)
    (hSP : StripPart Cat T code act X X' ws ws' ws₀ fc c₁ I stripL cs tm body)
    (hcp : CupPair Cat ws₀ (ws := ws) (outP := outPC T X ws) cs tm)
    (hok : CrossOK Cat ws₀ (outPC T X ws) ws cs tm ρT)
    (hP : ∀ q, holeBnd ws' e' oE' false q = ((runTgt ws' body (oE' + oB))[q]?).map Prod.fst)
    (hval : ValidT fc c₁ tm body ((y.drop (vbE + vbT)).take (nVars tm)) ((y'.drop (vbE' + vbB)).take (nVars body)))
    (hsh : ∀ (Yw : Word) (k₁ : ℕ) (ec : CExpr Q.R.signature) (os is vbs : ℕ) (ρs : H) (p : ℕ),
      TgtIn ws' (outPC T X' ws') body ρT (stripNodeC I Yw k₁ ec) os is vbs ρs p →
      (portWordAt ws' (I.wp (k₁ + 1))).length = (portWordAt ws' (I.wp k₁)).length →
      ∀ k < (portWordAt ws' (I.wp k₁)).length,
        (portWordAt ws' (I.wp k₁)).length + (inLen ws' ec + ((portWordAt ws' (I.wp k₁)).length - 1 - k)) <
          (portWordAt ws' (I.wp (k₁ + 2))).length ∧
        ShareJoins sm X' ws' letterCup' tabTurns' K.fillR (oE' + oB + os, (portWordAt ws' I.leg).length + k)
          (oE' + oB + os, (portWordAt ws' I.leg).length + ((portWordAt ws' (I.wp k₁)).length +
            (inLen ws' ec + ((portWordAt ws' (I.wp k₁)).length - 1 - k))))) :
    TreeEqs Cat ws₀ T code act (inPC T X ws) (outPC T X ws) X ws y cs tm ρT (vbE + vbT)
      (holeColours T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' false) := by
  intro Y Yd cj oc ic vbc ρc p hc k hk
  obtain ⟨n, hn⟩ := hcp.2 ρT Y Yd cj oc ic vbc ρc p hc
  have hnl : n < (stripOffs stripL body 0).length := by
    have h1 := (List.getElem?_eq_some_iff.mp hn).1
    rw [hSP.1] at h1
    omega
  obtain ⟨Yw, k₁, ec, os, is, vbs, Y₂, Yd₂, cj₂, oc₂, ic₂, vbc₂, p₂, -, h2, hpos, hw0, hw1, -, ho, htop⟩ :=
    hSP.2 n hnl
  rw [hn] at h2
  obtain rfl : oc = oc₂ := by simp only [Option.some.injEq] at h2; omega
  obtain ⟨ρs, hs1, hs2⟩ := hpos ρT
  obtain ⟨he, rfl, rfl, rfl, rfl⟩ := hc.unique_comp hs2 rfl
    ⟨_, _, rfl⟩ ⟨_, _, rfl⟩
  simp only [PlusCatalogue.crossNodeC, CExpr.comp.injEq, CExpr.tensor.injEq, CExpr.identity.injEq,
    CExpr.cup.injEq] at he
  obtain ⟨⟨-, rfl⟩, ⟨-, rfl⟩, -, rfl, -⟩ := he
  obtain ⟨-, -, hYd, -⟩ := hok Y Yd cj oc ic vbc ρc p hc
  -- the lengths of the words
  have hm : (portWordAt ws' (I.wp k₁)).length = (portWordAt ws Y).length := by
    have := congrArg List.length hw0; simpa using this
  have hm' : (portWordAt ws' (I.wp (k₁ + 1))).length = (portWordAt ws Y).length := by
    have := congrArg List.length hw1
    simp only [List.length_map] at this
    rw [this, hYd]; exact length_portWordAt_flip ws Y.1 Y.2
  have hrt : (runTgt ws' ec 0).length = (runTgt ws cj 0).length := by
    rw [length_runTgt_outLettersC X' ws' ec 0, length_runTgt_outLettersC X ws cj 0, ho]
  have hk' : k < (portWordAt ws' (I.wp k₁)).length := by omega
  -- the letters of the target of the second hole
  have hbY : holeBnd ws' e' oE' false (p + k) = some (oE' + oB + os + 1, k) := by
    rw [hP, runTgt_tgtAt hs1.tgtAt (oE' + oB) k _ (runTgt_stripNodeC I Yw k₁ ec (oE' + oB + os) k hk')]
    rfl
  have hbYd : holeBnd ws' e' oE' false (p + (portWordAt ws Y).length + (runTgt ws cj 0).length +
      ((portWordAt ws Y).length - 1 - k)) =
      some (oE' + oB + os + 2 + leafCount ec, (portWordAt ws' (I.wp k₁)).length - 1 - k) := by
    have := runTgt_stripNodeC_right (ws := ws') I Yw k₁ ec (oE' + oB + os) ((portWordAt ws' (I.wp k₁)).length - 1 - k)
      (by omega)
    rw [hP, show p + (portWordAt ws Y).length + (runTgt ws cj 0).length + ((portWordAt ws Y).length - 1 - k) =
      p + ((portWordAt ws' (I.wp k₁)).length + (runTgt ws' ec 0).length + ((portWordAt ws' (I.wp k₁)).length - 1 - k))
      by omega, runTgt_tgtAt hs1.tgtAt (oE' + oB) _ _ this]
    rfl
  -- the strip in the second filling
  obtain ⟨iE, iE', -, hE'⟩ := posAtL_ctxHole hlo hH hM (PosAtL.refl (outP := outPC T X ws) (ρ := 1) (c := K.fillL))
    (PosAtL.refl (outP := outPC T X' ws') (ρ := 1) (c := K.fillR))
  have hsG := (hE'.trans hBd).trans hs1.posAtL
  obtain ⟨hl, hS⟩ := hsh Yw k₁ ec os is vbs ρc p hs1 (by rw [hm', hm]) k hk'
  obtain ⟨tq, htq, htt⟩ := stripTurn_chain T code act (inPC T X' ws') (outPC T X' ws') sm X' ws' letterCup' passes'
    tabTurns' I hsG y' hk' (by omega) hl (by simpa [Nat.add_assoc] using hS)
  have hcol := privColour_chain (T := T) (code := code) (act := act) (inProgram := inPC T X' ws') (outP := outPC T X' ws')
    (ρ := 1) (y := y') htq
  -- the move of the identity of `Y` past the enlarged child is that past the subtree
  have bT := hs2.nVars_le
  have bB := hs1.nVars_le
  rw [nVars_crossNodeC] at bT
  rw [nVars_stripNodeC] at bB
  have harm := armMove_strip_eq T code act X X' ws ws' I hactOne hw0 hw1 ho y y' (vbE + (vbT + vbc))
    (vbE' + (vbB + vbs)) ρc (fun ρ' => by
      have := htop _ _ hval ρ'
      rwa [slice_slice _ _ _ _ _ bB, slice_slice _ _ _ _ _ bT, Nat.add_assoc, Nat.add_assoc] at this) k
  rw [holeColours_of hbY, holeColours_of hbYd, Nat.add_assoc vbE]
  rw [hcol, htt, show vbE' + vbB + vbs = vbE' + (vbB + vbs) by omega, harm]

end Hole

end SymPlGH.Paper.Section14Record
