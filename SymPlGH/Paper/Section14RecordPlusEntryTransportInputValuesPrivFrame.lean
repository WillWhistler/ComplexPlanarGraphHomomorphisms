module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesPrivSteps

/-!
# Expressions matched along the public flow at the frame of their sites (Lemma 14.37)

As `FlowMatch` and `LeafIn`, with a site clause asking only for the frame of the two sites (`SiteFrameAt`): the same
source and target letters and the same top label at the right lift. Matched expressions have the same letters
(`letters_frameMatch`) and the same top label (`topCL_frameMatch`), and a leaf off the sites lies in the leaves
(`FrameLeafIn.range`) of matched expressions (`FrameLeafIn.flowMatch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-- **The frame of a site**: the same source and target letters and the same top label at the right lift. -/
def SiteFrameAt {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
    (e e' : CExpr R₀.signature) (ys ys' ts ts' : List (Fin d)) (ρ : H) (σ : TSel R₀.readerCount) : Prop :=
  inLettersC X' ws' e' = inLettersC X ws e ∧ outLettersC X' ws' e' = outLettersC X ws e ∧
  topCL code act (inPC T X' ws') (outPC T X' ws') e' ys' ρ = topCL code act (inPC T X ws) (outPC T X ws) e ys ρ

section Match

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

variable (y y' t t' : List (Fin d))

/-- **Two expressions matched off their sites at the frame of the sites**: as `FlowMatch`, a site agreeing on its
frame (`SiteFrameAt`). -/
inductive FrameMatch : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → Prop
  | same {c : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hs : SameOK X X' ws ws' letterCup letterCup' tabF tabF' c)
      (hy : (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c))
      (ht : (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c)) :
      FrameMatch c c vb vb' tb tb' ρ σ
  | comp {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
      (hf : FrameMatch f f' vb vb' tb tb' ρ σ)
      (hg : FrameMatch g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f vb tb y t σ)) :
      FrameMatch (.comp f g) (.comp f' g') vb vb' tb tb' ρ σ
  | tensor {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hf : FrameMatch f f' vb vb' tb tb' (permLift (outPC T X ws g) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inPC T X ws f) (permLift (outPC T X ws g) ρ)) (σ.take (inLen ws f))))
      (hg : FrameMatch g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') ρ (σ.drop (inLen ws f))) :
      FrameMatch (.tensor f g) (.tensor f' g') vb vb' tb tb' ρ σ
  | site {e e' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (h : SiteFrameAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ) :
      FrameMatch e e' vb vb' tb tb' ρ σ

variable {T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t'}
section Matched

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **Matched expressions have the same source and target letters.** -/
theorem letters_frameMatch {c c' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : FrameMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ) :
    inLettersC X' ws' c' = inLettersC X ws c ∧ outLettersC X' ws' c' = outLettersC X ws c := by
  induction h with
  | same hs _ _ =>
      obtain ⟨h1, h2, -, -⟩ := sameOK_letters hlo _ hs
      exact ⟨h1, h2⟩
  | comp _ _ _ ihf ihg => exact ⟨ihf.1, ihg.2⟩
  | tensor _ _ ihf ihg =>
      refine ⟨?_, ?_⟩
      · show inLettersC X' ws' _ ++ inLettersC X' ws' _ = inLettersC X ws _ ++ inLettersC X ws _
        rw [ihf.1, ihg.1]
      · show outLettersC X' ws' _ ++ outLettersC X' ws' _ = outLettersC X ws _ ++ outLettersC X ws _
        rw [ihf.2, ihg.2]
  | site h => exact ⟨h.1, h.2.1⟩

/-- **Matched expressions have the same top label** at their right lift, at the variables read from the two tuples. -/
theorem topCL_frameMatch {c c' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : FrameMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ) :
    topCL code act (inPC T X' ws') (outPC T X' ws') c' ((y'.drop vb').take (nVars c')) ρ =
      topCL code act (inPC T X ws) (outPC T X ws) c ((y.drop vb).take (nVars c)) ρ := by
  induction h with
  | same hs hy _ =>
      rw [← hy]
      exact sameOK_topCL hlo _ hs _ _
  | @comp f g f' g' vb vb' tb tb' ρ σ _ hf hg ihf ihg =>
      have lf := letters_frameMatch hlo hf
      have lg := letters_frameMatch hlo hg
      simp only [topCL]
      rw [loc_take y vb f g _ (nVars_comp f g), loc_drop y vb f g _ (nVars_comp f g),
        loc_take y' vb' f' g' _ (nVars_comp f' g'), loc_drop y' vb' f' g' _ (nVars_comp f' g'), ihf, ihg]
      simp only [outPC, lf.2, lg.2]
  | @tensor f g f' g' vb vb' tb tb' ρ σ hf hg ihf ihg =>
      have lf := letters_frameMatch hlo hf
      have lg := letters_frameMatch hlo hg
      simp only [topCL]
      rw [loc_take y vb f g _ (nVars_tensor f g), loc_drop y vb f g _ (nVars_tensor f g),
        loc_take y' vb' f' g' _ (nVars_tensor f' g'), loc_drop y' vb' f' g' _ (nVars_tensor f' g'), ihg]
      have e1 : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, lg.2]
      rw [e1, ihf]
      simp only [inPC, outPC, lf.1, lf.2]
  | site h => exact h.2.2

end Matched

section Leaves

variable (T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t') in
/-- **A leaf off the sites of matched expressions** along the public flow: the leaf `p` of the first, numbered from
`o`, and the leaf `p'` of the second, numbered from `o'`, at the same place of a subterm agreeing off the sites, through
matched composites and tensor products. -/
inductive FrameLeafIn : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount →
    ℕ → ℕ → ℕ → ℕ → Prop
  | same {c : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' i : ℕ}
      (hs : SameOK X X' ws ws' letterCup letterCup' tabF tabF' c)
      (hy : (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c))
      (ht : (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c))
      (hi : i < leafCount c) :
      FrameLeafIn c c vb vb' tb tb' ρ σ o o' (o + i) (o' + i)
  | compL {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ}
      (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
      (hf : FrameLeafIn f f' vb vb' tb tb' ρ σ o o' p p')
      (hg : FrameMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' g g'
        (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f) (tb' + nTurns X' ws' letterCup' f') ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f vb tb y t σ)) :
      FrameLeafIn (.comp f g) (.comp f' g') vb vb' tb tb' ρ σ o o' p p'
  | compR {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ}
      (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
      (hf : FrameMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' f f'
        vb vb' tb tb' ρ σ)
      (hg : FrameLeafIn g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f vb tb y t σ)
        (o + leafCount f) (o' + leafCount f') p p') :
      FrameLeafIn (.comp f g) (.comp f' g') vb vb' tb tb' ρ σ o o' p p'
  | tensorL {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ}
      (hf : FrameLeafIn f f' vb vb' tb tb' (permLift (outPC T X ws g) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inPC T X ws f) (permLift (outPC T X ws g) ρ)) (σ.take (inLen ws f))) o o' p p')
      (hg : FrameMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' g g'
        (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f) (tb' + nTurns X' ws' letterCup' f') ρ
        (σ.drop (inLen ws f))) :
      FrameLeafIn (.tensor f g) (.tensor f' g') vb vb' tb tb' ρ σ o o' p p'
  | tensorR {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ}
      (hf : FrameMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' f f'
        vb vb' tb tb' (permLift (outPC T X ws g) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inPC T X ws f) (permLift (outPC T X ws g) ρ)) (σ.take (inLen ws f))))
      (hg : FrameLeafIn g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') ρ (σ.drop (inLen ws f)) (o + leafCount f) (o' + leafCount f') p p') :
      FrameLeafIn (.tensor f g) (.tensor f' g') vb vb' tb tb' ρ σ o o' p p'

/-- **A leaf off the sites lies in the leaves of the expression.** -/
theorem FrameLeafIn.range {c c' : CExpr R₀.signature} {vb vb' tb tb' o o' p p' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : FrameLeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ o o' p p') :
    o ≤ p ∧ p < o + leafCount c := by
  induction h with
  | same _ _ _ hi => exact ⟨by omega, by omega⟩
  | compL _ _ _ ih => simp only [leafCount]; omega
  | compR _ _ _ ih => simp only [leafCount]; omega
  | tensorL _ _ ih => simp only [leafCount]; omega
  | tensorR _ _ ih => simp only [leafCount]; omega

/-- **The expressions of a leaf off the sites are matched.** -/
theorem FrameLeafIn.flowMatch {c c' : CExpr R₀.signature} {vb vb' tb tb' o o' p p' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : FrameLeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ o o' p p') :
    FrameMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ := by
  induction h with
  | same hs hy ht _ => exact .same hs hy ht
  | compL hor _ hg ih => exact .comp hor ih hg
  | compR hor hf _ ih => exact .comp hor hf ih
  | tensorL _ hg ih => exact .tensor ih hg
  | tensorR hf _ ih => exact .tensor hf ih

end Leaves
end Match
end SymPlGH.Paper.Section14Record

