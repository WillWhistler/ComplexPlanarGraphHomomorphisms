module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingFixedLegs
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesPrivFrame
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLNodes


/-!
# The frame of a fixed site (Section 14.10, Lemma 14.47; Lemma 14.37)

At a fixed site, a chain of legs, a coupon and a chain of legs against the same first chain, the coupon and the
selector of the letters of the second chain, the two expressions have the same input and output letters and the same
top correction at tuples agreeing on the first chain and the coupon (`siteFrameAt_fixed`); the second chain has the
letters of its selector and no top correction (`outLettersC_legChain`, `topCL_legChain`). At a pair of tuples kept on
the sites of the comparison the tuples agree there (`siteFrameAt_fixed_varsInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Site

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- **The frame of a fixed site** at tuples agreeing on the first chain and the coupon: the same input and output
letters and the same top correction. -/
theorem siteFrameAt_fixed (hlo : X'.letterOf = X.letterOf) (R₁ R₂ : CExpr R₀.signature) (k : Fin R₀.signature.coupons)
    (as : List (Fin R₀.letters)) (h₁ : SameOK X X' ws ws' letterCup letterCup' tabF tabF' R₁)
    (ys₁ : List (Fin d)) (hys₁ : ys₁.length = nVars R₁) (yk : Fin d) (yv zs ts : List (Fin d)) (ρ : H)
    (σ : TSel R₀.readerCount)
    (hoR : outLettersC X ws R₂ = as)
    (htop : ∀ vs ρ, topCL code act (inPC T X ws) (outPC T X ws) R₂ vs ρ = 1) :
    SiteFrameAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF'
      (.comp R₁ (.comp (.occ k) R₂)) (.comp R₁ (.comp (.occ k) (.select as))) (ys₁ ++ yk :: yv) (ys₁ ++ yk :: zs) ts ts
      ρ σ := by
  obtain ⟨hi₁, ho₁, -, -⟩ := sameOK_letters hlo R₁ h₁
  have hout : outLettersC X' ws' (CExpr.comp (CExpr.occ (S := R₀.signature) k) (.select as)) =
      outLettersC X ws (CExpr.comp (CExpr.occ k) R₂) := by
    show as = outLettersC X ws R₂
    rw [hoR]
  have e1 : outPC T X' ws' R₁ = outPC T X ws R₁ := by simp only [outPC, ho₁]
  have e2 : outPC T X' ws' (CExpr.comp (CExpr.occ (S := R₀.signature) k) (.select as)) =
      outPC T X ws (CExpr.comp (CExpr.occ k) R₂) := by simp only [outPC, hout]
  have e3 : outPC T X' ws' (CExpr.select (S := R₀.signature) as) = outPC T X ws R₂ := by
    simp only [outPC]; rw [hoR]; rfl
  have e4 : outPC T X' ws' (CExpr.occ (S := R₀.signature) k) = outPC T X ws (CExpr.occ k) := rfl
  have hv1 : nVars (CExpr.occ (S := R₀.signature) k) = 1 := by simp [nVars, CExpr.varKinds]
  have hd1 : (ys₁ ++ yk :: yv).take (nVars R₁) = ys₁ := by rw [← hys₁]; simp
  have hd2 : (ys₁ ++ yk :: yv).drop (nVars R₁) = yk :: yv := by rw [← hys₁]; simp
  have hd1' : (ys₁ ++ yk :: zs).take (nVars R₁) = ys₁ := by rw [← hys₁]; simp
  have hd2' : (ys₁ ++ yk :: zs).drop (nVars R₁) = yk :: zs := by rw [← hys₁]; simp
  refine ⟨hi₁, hout, ?_⟩
  · simp only [topCL]
    rw [hd1, hd2, hd1', hd2', sameOK_topCL hlo R₁ h₁, e1, e2, e3, e4, hv1,
      htop]
    rfl

/-- **The frame of a fixed site at tuples kept on the sites of the comparison.** -/
theorem siteFrameAt_fixed_varsInv (hlo : X'.letterOf = X.letterOf) (hact : ∀ u, act u 1 = 1) {Lt : ℕ → Prop}
    {isl : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (he0 : portWordAt ws e0 = [])
    (he0' : portWordAt ws' e0 = portWordAt ws e0) (hlg : ∀ o a, LegShape X ws (lg o a) a)
    (hp : ∀ o a p, lg o a = .identity p → portWordAt ws' p = portWordAt ws p)
    (k : Fin R₀.signature.coupons) (U V : Word) {y y' t t' : List (Fin d)} {vb vb' tb tb' : ℕ} (ρ : H)
    (σ : TSel R₀.readerCount)
    (hV : VarsInv X ws Lt (chainOrIsland isl) y y'
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf)))) vb vb')
    (hy : vb + nVars (CExpr.comp (legChain lg (.identity e0) 0 U)
      (.comp (.occ k) (legChain lg (.identity e0) U.length V))) ≤ y.length)
    (hy' : vb' + nVars (CExpr.comp (legChain lg (.identity e0) 0 U)
      (.comp (CExpr.occ (S := R₀.signature) k) (.select (V.map X.letterOf)))) ≤ y'.length) :
    SiteFrameAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF'
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf))))
      ((y.drop vb).take (nVars (CExpr.comp (legChain lg (.identity e0) 0 U)
        (.comp (.occ k) (legChain lg (.identity e0) U.length V)))))
      ((y'.drop vb').take (nVars (CExpr.comp (legChain lg (.identity e0) 0 U)
        (.comp (CExpr.occ (S := R₀.signature) k) (.select (V.map X.letterOf))))))
      ((t.drop tb).take (nTurns X ws letterCup (.comp (legChain lg (.identity e0) 0 U)
        (.comp (.occ k) (legChain lg (.identity e0) U.length V)))))
      ((t'.drop tb').take (nTurns X' ws' letterCup' (.comp (legChain lg (.identity e0) 0 U)
        (.comp (CExpr.occ (S := R₀.signature) k) (.select (V.map X.letterOf)))))) ρ σ := by
  set R₁ := legChain lg (.identity e0) 0 U with hR₁
  set R₂ := legChain lg (.identity e0) U.length V with hR₂
  obtain ⟨-, ⟨E, ps, hE⟩, -, hK⟩ := hV
  obtain ⟨⟨E₁, p₁, hE₁⟩, ⟨E₂, p₂, hE₂⟩⟩ := expandVars_comp_arms hE
  obtain ⟨⟨Eo, po, hEo⟩, -⟩ := expandVars_comp_arms hE₂
  -- the sites of the pair
  have hne1 : CExpr.comp R₁ (.comp (.occ k) R₂) ≠ .comp R₁ (.comp (.occ k) (.select (V.map X.letterOf))) := by
    intro h; simp only [CExpr.comp.injEq, true_and] at h; exact legChain_ne_select lg e0 _ V _ h
  have hne2 : CExpr.comp (.occ k) R₂ ≠ .comp (.occ k) (.select (V.map X.letterOf)) := by
    intro h; simp only [CExpr.comp.injEq, true_and] at h; exact legChain_ne_select lg e0 _ V _ h
  have hs1 : ¬ SpecL Lt (CExpr.comp R₁ (.comp (.occ k) R₂)) (.comp R₁ (.comp (.occ k) (.select (V.map X.letterOf)))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp only [CExpr.comp.injEq] at hb
    exact legChain_ne_table lg e0 0 U l s t hb.1
  have hs2 : ¬ SpecL Lt (CExpr.comp (.occ k) R₂) (.comp (.occ k) (.select (V.map X.letterOf))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp at hb
  have hps : pairSites X ws (SpecL Lt) (chainOrIsland isl) (.comp R₁ (.comp (.occ k) R₂))
      (.comp R₁ (.comp (.occ k) (.select (V.map X.letterOf)))) =
      catSites (reflSrc X ws R₁, reflForced X ws R₁) (catSites (reflSrc X ws (.occ k), reflForced X ws (.occ k))
        (chainSrc R₂, chainForced R₂)) := by
    rw [pairSites_comp_ne hne1 hs1, pairSites_eq, pairSites_comp_ne hne2 hs2, pairSites_eq,
      pairSites_of_not (legChain_ne_select lg e0 _ V _ ∘ fun h => h) (by rintro ⟨l, s, t, e, hb, -⟩; cases hb)
        (by intro f g f' g' _ h; cases h) (by intro f g f' g' _ h; cases h)]
    rfl
  rw [hps] at hK
  obtain ⟨k1, k23⟩ := keptAt_cat hK
  obtain ⟨k2, k3⟩ := keptAt_cat k23
  have hl1 := length_vars_of_expandVars hE₁
  have hlo' := length_vars_of_expandVars hEo
  have hno : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  simp only [reflForced, reflSrc, List.length_replicate, List.length_map, List.length_range, hl1, hlo', hno] at k2 k3
  have hys₁ := keptAt_reflSrc_slice hE₁ k1
  -- the variable of the coupon
  have hnv : nVars (CExpr.comp R₁ (.comp (.occ k) R₂)) = nVars R₁ + (1 + nVars R₂) := by
    simp [nVars, CExpr.varKinds]; omega
  have hnv' : nVars (CExpr.comp R₁ (.comp (CExpr.occ (S := R₀.signature) k) (.select (V.map X.letterOf)))) =
      nVars R₁ + (1 + V.length) := by
    simp [nVars, CExpr.varKinds]; omega
  have hlt : vb + nVars R₁ < y.length := by rw [hnv] at hy; omega
  have hlt' : vb' + nVars R₁ < y'.length := by rw [hnv'] at hy'; omega
  have hk0 := k2 0 0 (by simp)
  simp only [Nat.add_zero] at hk0
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt'] at hk0
  have hyk : y'[vb' + nVars R₁] = y[vb + nVars R₁] := Option.some.inj hk0
  have hT : nTurns X ws letterCup (.comp R₁ (.comp (.occ k) R₂)) = 0 := by
    rw [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_comp, nTurns_legChain X ws letterCup lg e0 hlg, nTurns_legChain X ws letterCup lg e0 hlg]
    rfl
  have hT' : nTurns X' ws' letterCup' (.comp R₁ (.comp (CExpr.occ (S := R₀.signature) k)
      (.select (V.map X.letterOf)))) = 0 := by
    rw [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_comp]
    have h1 : nTurns X' ws' letterCup' R₁ = 0 := by
      rw [(sameOK_letters hlo R₁ (sameOK_legChain (letterCup := letterCup) (letterCup' := letterCup')
        (tabF := tabF) (tabF' := tabF') lg e0 hlg hp he0' 0 U)).2.2.2]
      exact nTurns_legChain X ws letterCup lg e0 hlg 0 U
    rw [h1]; rfl
  rw [hT, hT', List.take_zero, List.take_zero, hnv, hnv', slice_cons_split y vb (nVars R₁) (nVars R₂) hlt,
    slice_cons_split y' vb' (nVars R₁) V.length hlt', ← hys₁, hyk]
  have h₁ : SameOK X X' ws ws' letterCup letterCup' tabF tabF' R₁ :=
    sameOK_legChain lg e0 hlg hp he0' 0 U
  have hlen₁ : ((y.drop vb).take (nVars R₁)).length = nVars R₁ := by
    simp; omega
  refine siteFrameAt_fixed hlo R₁ R₂ k (V.map X.letterOf) h₁ _ hlen₁ _ _ _ [] ρ σ ?_ ?_
  · have hpE : (portWordAt ws e0).map X.letterOf = [] := by simp [he0]
    refine outLettersC_legChain lg e0 hpE U.length V ?_
    intro o a _
    rcases hlg o a with (h | h) | ⟨p, h, hpw⟩
    · rw [h] <;> rfl
    · rw [h] <;> rfl
    · rw [h] <;> exact hpw
  · exact topCL_legChain hact lg e0 hlg U.length V

end Site

end SymPlGH.Paper.Section14Record

