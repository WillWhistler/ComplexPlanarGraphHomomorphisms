module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterHyps

/-!
# The flow of two expressions matched off their sites (Section 14.10; proof of Lemma 14.23)

Two compressed expressions `c` and `c'`, over two expansions `X`, `X'` with the same letters and two word programs
`ws`, `ws'`, read at two tuples of variables `y`, `y'` and two turn tuples `t`, `t'`, **match** (`FlowMatch`) when
`c'` is `c` with some subterms `d`, its sites, replaced by subterms `d'`, the two flows agreeing on every site
(`SiteOK`: the same source and target letters, the same top labels, the same output on every input with the source
letters), and the two expressions agreeing off the sites (`SameOK`: the same words of the ports, the same tables, the
same numbers of turn slots), at the same variables and turn slots there.

The match is read along the public flow (`FlowMatch` at a right lift and an input; `SiteAt` at the arriving lift and
input of a site). Then the two flows have the same top labels (`topCL_flowMatch`) and the same outputs
(`flowAt_flowMatch`), and every position carried by a letter of `c` off the sites is carried by the corresponding
letter of `c'` (`letterVals_leafIn`): the positions at the letters transfer from one expression to the other.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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

/-- **Two expressions agree off the sites at a subterm**: the same words of the ports, the same tables and the same
numbers of turn slots at every leaf. -/
def SameOK : CExpr R₀.signature → Prop
  | .comp f g => SameOK f ∧ SameOK g
  | .tensor f g => SameOK f ∧ SameOK g
  | .table l s t => tabF' l s t = tabF l s t ∧ portWordAt ws' s = portWordAt ws s ∧ portWordAt ws' t = portWordAt ws t ∧
      nTurns X' ws' letterCup' (.table l s t) = nTurns X ws letterCup (.table l s t)
  | .identity q => portWordAt ws' q = portWordAt ws q ∧
      nTurns X' ws' letterCup' (.identity q) = nTurns X ws letterCup (.identity q)
  | .cup q => portWordAt ws' q = portWordAt ws q ∧ nTurns X' ws' letterCup' (.cup q) = nTurns X ws letterCup (.cup q)
  | .cap q => portWordAt ws' q = portWordAt ws q ∧ nTurns X' ws' letterCup' (.cap q) = nTurns X ws letterCup (.cap q)
  | _ => True

/-- **Two flows agree on a site** at the variables `ys`, `ys'` and the turn slots `ts`, `ts'` of its two forms: the
same source and target letters, the same top labels, and the same output on every input with the source letters. -/
def SiteOK (e e' : CExpr R₀.signature) (ys ys' ts ts' : List (Fin d)) : Prop :=
  inLettersC X' ws' e' = inLettersC X ws e ∧ outLettersC X' ws' e' = outLettersC X ws e ∧
  (∀ ρ : H, topCL code act (inPC T X' ws') (outPC T X' ws') e' ys' ρ = topCL code act (inPC T X ws) (outPC T X ws) e ys ρ) ∧
  ∀ (ρ : H) (σ : TSel R₀.readerCount), TSel.letters σ = inLettersC X ws e →
    T.flowCL hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ e' ys' ts' σ =
      T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ e ys ts σ

/-- **Two flows agree on a site at one right lift and one input**: the same source and target letters, the same top
label and the same output there. -/
def SiteAt (e e' : CExpr R₀.signature) (ys ys' ts ts' : List (Fin d)) (ρ : H) (σ : TSel R₀.readerCount) : Prop :=
  inLettersC X' ws' e' = inLettersC X ws e ∧ outLettersC X' ws' e' = outLettersC X ws e ∧
  topCL code act (inPC T X' ws') (outPC T X' ws') e' ys' ρ = topCL code act (inPC T X ws) (outPC T X ws) e ys ρ ∧
  T.flowCL hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ e' ys' ts' σ =
    T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ e ys ts σ

/-- **A site on which the flows agree on every input with the source letters agrees at each of them.** -/
theorem SiteOK.at {e e' : CExpr R₀.signature} {ys ys' ts ts' : List (Fin d)}
    (h : SiteOK T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e' ys ys' ts ts')
    (ρ : H) (σ : TSel R₀.readerCount) (hσ : TSel.letters σ = inLettersC X ws e) :
    SiteAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e' ys ys' ts ts' ρ σ :=
  ⟨h.1, h.2.1, h.2.2.1 ρ, h.2.2.2 ρ σ hσ⟩

variable (y y' t t' : List (Fin d))

/-- **Two expressions matched off their sites** along the public flow, their variables from `vb`, `vb'` and their
turn slots from `tb`, `tb'` in the tuples `y`, `y'`, `t`, `t'`, at the right lift `ρ` and the input `σ`: a subterm
agreeing off the sites read at the same variables and turn slots; a composite (not a local tensor read at once) of
matched arms, the second at the output of the first; a tensor product of matched arms, the first at its moved input;
or a site on which the two flows agree there. -/
inductive FlowMatch : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → Prop
  | same {c : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hs : SameOK X X' ws ws' letterCup letterCup' tabF tabF' c)
      (hy : (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c))
      (ht : (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c)) :
      FlowMatch c c vb vb' tb tb' ρ σ
  | comp {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
      (hf : FlowMatch f f' vb vb' tb tb' ρ σ)
      (hg : FlowMatch g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f vb tb y t σ)) :
      FlowMatch (.comp f g) (.comp f' g') vb vb' tb tb' ρ σ
  | tensor {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (hf : FlowMatch f f' vb vb' tb tb' (permLift (outPC T X ws g) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inPC T X ws f) (permLift (outPC T X ws g) ρ)) (σ.take (inLen ws f))))
      (hg : FlowMatch g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') ρ (σ.drop (inLen ws f))) :
      FlowMatch (.tensor f g) (.tensor f' g') vb vb' tb tb' ρ σ
  | site {e e' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
      (h : SiteAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ) :
      FlowMatch e e' vb vb' tb tb' ρ σ

variable {T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t'}

/-! ## Off the sites -/

section Same

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **Off the sites the letters and the numbers of turn slots agree.** -/
theorem sameOK_letters : ∀ c : CExpr R₀.signature, SameOK X X' ws ws' letterCup letterCup' tabF tabF' c →
    inLettersC X' ws' c = inLettersC X ws c ∧ outLettersC X' ws' c = outLettersC X ws c ∧
      inLen ws' c = inLen ws c ∧ nTurns X' ws' letterCup' c = nTurns X ws letterCup c
  | .comp f g, h => by
      obtain ⟨a1, a2, a3, a4⟩ := sameOK_letters f h.1
      obtain ⟨b1, b2, b3, b4⟩ := sameOK_letters g h.2
      refine ⟨a1, b2, a3, ?_⟩
      rw [nTurns_comp, nTurns_comp, a4, b4]
  | .tensor f g, h => by
      obtain ⟨a1, a2, a3, a4⟩ := sameOK_letters f h.1
      obtain ⟨b1, b2, b3, b4⟩ := sameOK_letters g h.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · show inLettersC X' ws' f ++ inLettersC X' ws' g = inLettersC X ws f ++ inLettersC X ws g
        rw [a1, b1]
      · show outLettersC X' ws' f ++ outLettersC X' ws' g = outLettersC X ws f ++ outLettersC X ws g
        rw [a2, b2]
      · show inLen ws' f + inLen ws' g = inLen ws f + inLen ws g
        rw [a3, b3]
      · rw [nTurns_tensor, nTurns_tensor, a4, b4]
  | .table l s t, h => by
      obtain ⟨-, hs, ht, hn⟩ := h
      refine ⟨?_, ?_, ?_, hn⟩
      · show (portWordAt ws' s).map X'.letterOf = (portWordAt ws s).map X.letterOf
        rw [hs, hlo]
      · show (portWordAt ws' t).map X'.letterOf = (portWordAt ws t).map X.letterOf
        rw [ht, hlo]
      · show (portWordAt ws' s).length = (portWordAt ws s).length
        rw [hs]
  | .identity q, h => by
      obtain ⟨hq, hn⟩ := h
      refine ⟨?_, ?_, ?_, hn⟩
      · show (portWordAt ws' q).map X'.letterOf = (portWordAt ws q).map X.letterOf
        rw [hq, hlo]
      · show (portWordAt ws' q).map X'.letterOf = (portWordAt ws q).map X.letterOf
        rw [hq, hlo]
      · show (portWordAt ws' q).length = (portWordAt ws q).length
        rw [hq]
  | .cup q, h => by
      obtain ⟨hq, hn⟩ := h
      refine ⟨rfl, ?_, rfl, hn⟩
      show (portWordAt ws' q ++ WordNode.dualWord (portWordAt ws' q)).map X'.letterOf =
        (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf
      rw [hq, hlo]
  | .cap q, h => by
      obtain ⟨hq, hn⟩ := h
      refine ⟨?_, rfl, ?_, hn⟩
      · show (WordNode.dualWord (portWordAt ws' q) ++ portWordAt ws' q).map X'.letterOf =
          (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf
        rw [hq, hlo]
      · show (portWordAt ws' q).length + (portWordAt ws' q).length =
          (portWordAt ws q).length + (portWordAt ws q).length
        rw [hq]
  | .occ _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .read _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | .select _, _ => ⟨rfl, rfl, rfl, rfl⟩

/-- **Off the sites the top labels agree.** -/
theorem sameOK_topCL : ∀ (c : CExpr R₀.signature), SameOK X X' ws ws' letterCup letterCup' tabF tabF' c →
    ∀ (ys : List (Fin d)) (ρ : H),
      topCL code act (inPC T X' ws') (outPC T X' ws') c ys ρ = topCL code act (inPC T X ws) (outPC T X ws) c ys ρ
  | .comp f g, h, ys, ρ => by
      have hf := sameOK_letters hlo f h.1
      have hg := sameOK_letters hlo g h.2
      simp only [topCL]
      rw [sameOK_topCL f h.1, sameOK_topCL g h.2]
      simp only [outPC, hf.2.1, hg.2.1]
  | .tensor f g, h, ys, ρ => by
      have hf := sameOK_letters hlo f h.1
      have hg := sameOK_letters hlo g h.2
      simp only [topCL]
      rw [sameOK_topCL f h.1, sameOK_topCL g h.2]
      simp only [inPC, outPC, hf.1, hf.2.1, hg.2.1]
  | .occ _, _, _, _ => rfl
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => rfl
  | .table _ _ _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl

/-- **Off the sites the flows agree.** -/
theorem sameOK_flowCL : ∀ (c : CExpr R₀.signature), SameOK X X' ws ws' letterCup letterCup' tabF tabF' c →
    ∀ (ρ : H) (ys ts : List (Fin d)) (σ : TSel R₀.readerCount),
      T.flowCL hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ c ys ts σ =
        T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ c ys ts σ
  | .comp f g, h, ρ, ys, ts, σ => by
      have hf := sameOK_letters hlo f h.1
      simp only [LiftedLetters.flowCL]
      have e1 : (wordCoords ws' X' (turnCoords X' letterCup' ws') f).length =
          (wordCoords ws X (turnCoords X letterCup ws) f).length := hf.2.2.2
      rw [e1, sameOK_flowCL f h.1, sameOK_flowCL g h.2]
  | .tensor f g, h, ρ, ys, ts, σ => by
      have hf := sameOK_letters hlo f h.1
      have hg := sameOK_letters hlo g h.2
      simp only [LiftedLetters.flowCL]
      have e1 : (wordCoords ws' X' (turnCoords X' letterCup' ws') f).length =
          (wordCoords ws X (turnCoords X letterCup ws) f).length := hf.2.2.2
      rw [e1, sameOK_flowCL f h.1, sameOK_flowCL g h.2, sameOK_topCL hlo g h.2]
      simp only [inPC, outPC, hf.1, hf.2.2.1, hg.2.1]
  | .occ _, _, _, _, _, _ => rfl
  | .read _, _, _, _, _, _ => rfl
  | .select _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _ => rfl
  | .cup q, h, _, _, _, _ => by
      simp only [LiftedLetters.flowCL]
      rw [h.1, hlo]
  | .cap _, _, _, _, _, _ => rfl
  | .table l s t, h, ρ, ys, ts, σ => by
      simp only [LiftedLetters.flowCL]
      rw [h.1]

end Same

/-! ## Matched expressions -/

section Matched

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **Matched expressions have the same source and target letters.** -/
theorem letters_flowMatch {c c' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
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
theorem topCL_flowMatch {c c' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ) :
    topCL code act (inPC T X' ws') (outPC T X' ws') c' ((y'.drop vb').take (nVars c')) ρ =
      topCL code act (inPC T X ws) (outPC T X ws) c ((y.drop vb).take (nVars c)) ρ := by
  induction h with
  | same hs hy _ =>
      rw [← hy]
      exact sameOK_topCL hlo _ hs _ _
  | @comp f g f' g' vb vb' tb tb' ρ σ _ hf hg ihf ihg =>
      have lf := letters_flowMatch hlo hf
      have lg := letters_flowMatch hlo hg
      simp only [topCL]
      rw [loc_take y vb f g _ (nVars_comp f g), loc_drop y vb f g _ (nVars_comp f g),
        loc_take y' vb' f' g' _ (nVars_comp f' g'), loc_drop y' vb' f' g' _ (nVars_comp f' g'), ihf, ihg]
      simp only [outPC, lf.2, lg.2]
  | @tensor f g f' g' vb vb' tb tb' ρ σ hf hg ihf ihg =>
      have lf := letters_flowMatch hlo hf
      have lg := letters_flowMatch hlo hg
      simp only [topCL]
      rw [loc_take y vb f g _ (nVars_tensor f g), loc_drop y vb f g _ (nVars_tensor f g),
        loc_take y' vb' f' g' _ (nVars_tensor f' g'), loc_drop y' vb' f' g' _ (nVars_tensor f' g'), ihg]
      have e1 : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, lg.2]
      rw [e1, ihf]
      simp only [inPC, outPC, lf.1, lf.2]
  | site h => exact h.2.2.1

/-- **Matched expressions have the same output** at their right lift and input. -/
theorem flowAt_flowMatch {c c' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ) :
    flowAt T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ c' vb' tb' y' t' σ =
      flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ c vb tb y t σ := by
  induction h with
  | same hs hy ht =>
      show T.flowCL hreaders code act _ _ X' ws' letterCup' couponOutL tabF' _ _ _ _ _ =
        T.flowCL hreaders code act _ _ X ws letterCup couponOutL tabF _ _ _ _ _
      rw [← hy, ← ht]
      exact sameOK_flowCL hlo _ hs _ _ _ _
  | @comp f g f' g' vb vb' tb tb' ρ σ _ _ _ ihf ihg =>
      rw [flowAt_comp, flowAt_comp, ihf]
      exact ihg
  | @tensor f g f' g' vb vb' tb tb' ρ σ hf hg ihf ihg =>
      have lf := letters_flowMatch hlo hf
      have lg := letters_flowMatch hlo hg
      have hlen : inLen ws' f' = inLen ws f := by
        rw [← length_inLettersC X' ws' f', ← length_inLettersC X ws f, lf.1]
      have e1 : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, lg.2]
      have e2 : inPC T X' ws' f' = inPC T X ws f := by simp only [inPC, lf.1]
      rw [flowAt_tensor, flowAt_tensor, topCL_flowMatch hlo hg, e1, e2, hlen, ihf, ihg]
  | site h => exact h.2.2.2

end Matched

/-! ## The letters off the sites -/

section Letters

theorem slices_split {α : Type} (a b : List α) (i j m n : ℕ)
    (h : (a.drop i).take (m + n) = (b.drop j).take (m + n)) :
    (a.drop i).take m = (b.drop j).take m ∧ (a.drop (i + m)).take n = (b.drop (j + m)).take n := by
  refine ⟨?_, ?_⟩
  · have := congrArg (List.take m) h
    simpa [List.take_take] using this
  · have := congrArg (List.drop m) h
    simpa [List.drop_take, List.drop_drop, Nat.add_comm] using this

/-- **A letter moved from the leaves numbered from `o` to those numbered from `o'`.** -/
def mvLet (o o' : ℕ) (e : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ := ((e.1.1 - o + o', e.1.2), e.2)

variable (hlo : X'.letterOf = X.letterOf)
include hlo

theorem runSrc_sameOK (c : CExpr R₀.signature) (hs : SameOK X X' ws ws' letterCup letterCup' tabF tabF' c)
    (hc1 : ∀ f g, c ≠ .comp f g) (hc2 : ∀ f g, c ≠ .tensor f g) (o o' : ℕ) :
    runSrc ws' c o' = (runSrc ws c o).map fun x => ((x.1.1 - o + o', x.1.2), x.2) := by
  cases c with
  | comp f g => exact absurd rfl (hc1 f g)
  | tensor f g => exact absurd rfl (hc2 f g)
  | occ k => simp [runSrc, lettersAt]
  | read a => simp [runSrc, lettersAt]
  | select ls => simp [runSrc, lettersAt]
  | table l s t => simp [runSrc, lettersAt, hs.2.1]
  | identity q => simp [runSrc, lettersAt, hs.1]
  | cup q => simp [runSrc]
  | cap q => simp [runSrc, lettersAt, hs.1, List.map_reverse, List.map_append, List.map_map, Function.comp_def]

theorem runTgt_sameOK (c : CExpr R₀.signature) (hs : SameOK X X' ws ws' letterCup letterCup' tabF tabF' c)
    (hc1 : ∀ f g, c ≠ .comp f g) (hc2 : ∀ f g, c ≠ .tensor f g) (o o' : ℕ) :
    runTgt ws' c o' = (runTgt ws c o).map fun x => ((x.1.1 - o + o', x.1.2), x.2) := by
  cases c with
  | comp f g => exact absurd rfl (hc1 f g)
  | tensor f g => exact absurd rfl (hc2 f g)
  | occ k => simp [runTgt]
  | read a => simp [runTgt]
  | select ls => simp [runTgt]
  | table l s t => simp [runTgt, hs.2.1, hs.2.2.1]
  | identity q => simp [runTgt, lettersAt, hs.1]
  | cup q => simp [runTgt, lettersAt, hs.1, List.map_reverse, List.map_append, List.map_map, Function.comp_def]
  | cap q => simp [runTgt]

theorem mem_leafVals_mv {ρ : H} {c : CExpr R₀.signature} {vb vb' tb tb' o o' : ℕ} {σ : TSel R₀.readerCount}
    (hs : SameOK X X' ws ws' letterCup letterCup' tabF tabF' c)
    (hc1 : ∀ f g, c ≠ .comp f g) (hc2 : ∀ f g, c ≠ .tensor f g)
    (hfl : flowAt T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ c vb' tb'
      y' t' σ = flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ c vb tb y t σ)
    {e : (ℕ × ℕ) × ℕ}
    (he : e ∈ leafVals T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ c vb tb o y t σ) :
    mvLet o o' e ∈ leafVals T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ c
      vb' tb' o' y' t' σ := by
  have hS := runSrc_sameOK hlo c hs hc1 hc2 o o'
  have hT := runTgt_sameOK hlo c hs hc1 hc2 o o'
  unfold leafVals at he ⊢
  rw [hS, hT, hfl]
  simp only [List.mem_append, List.mem_map, List.mem_range, List.length_map] at he ⊢
  rcases he with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · refine Or.inl ⟨k, hk, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk]
    simp [mvLet]
  · refine Or.inr ⟨k, hk, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk]
    simp [mvLet]

/-- **Off the sites the outputs agree** at the same variables and turn slots. -/
theorem flowAt_sameOK {ρ : H} {c : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {σ : TSel R₀.readerCount}
    (hs : SameOK X X' ws ws' letterCup letterCup' tabF tabF' c)
    (hy : (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c))
    (ht : (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c)) :
    flowAt T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ c vb' tb' y' t' σ =
      flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ c vb tb y t σ := by
  show T.flowCL hreaders code act _ _ X' ws' letterCup' couponOutL tabF' ρ _ _ _ σ =
    T.flowCL hreaders code act _ _ X ws letterCup couponOutL tabF ρ _ _ _ σ
  rw [← hy, ← ht]
  exact sameOK_flowCL hlo _ hs ρ _ _ σ

/-- **Off the sites every position at a letter is carried by the moved letter.** -/
theorem letterVals_sameOK : ∀ (c : CExpr R₀.signature), SameOK X X' ws ws' letterCup letterCup' tabF tabF' c →
    ∀ (ρ : H) (vb vb' tb tb' o o' : ℕ) (σ : TSel R₀.readerCount),
      (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) →
      (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c) →
      ∀ e ∈ letterVals T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ c vb tb o y t σ,
        mvLet o o' e ∈ letterVals T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF'
          ρ c vb' tb' o' y' t' σ
  | .comp f g, hs, ρ, vb, vb', tb, tb', o, o', σ, hy, ht, e, he => by
      obtain ⟨-, -, -, hnf⟩ := sameOK_letters hlo f hs.1
      obtain ⟨-, -, -, hng⟩ := sameOK_letters hlo g hs.2
      obtain ⟨hyf, hyg⟩ := slices_split y y' vb vb' (nVars f) (nVars g) (by rw [← nVars_comp]; exact hy)
      have hnc : nTurns X' ws' letterCup' (.comp f g) = nTurns X ws letterCup (.comp f g) := by
        rw [nTurns_comp, nTurns_comp, hnf, hng]
      obtain ⟨htf, htg⟩ := slices_split t t' tb tb' (nTurns X ws letterCup f) (nTurns X ws letterCup g) (by
        rw [← nTurns_comp, ht, hnc])
      have htf' : (t.drop tb).take (nTurns X ws letterCup f) = (t'.drop tb').take (nTurns X' ws' letterCup' f) := by
        rw [hnf]; exact htf
      have htg' : (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) =
          (t'.drop (tb' + nTurns X' ws' letterCup' f)).take (nTurns X' ws' letterCup' g) := by
        rw [hnf, hng]; exact htg
      simp only [letterVals, List.mem_append] at he ⊢
      rcases he with he | he
      · exact Or.inl (letterVals_sameOK f hs.1 ρ vb vb' tb tb' o o' σ hyf htf' e he)
      · right
        have hr := letterVals_range ρ g _ _ _ y t _ e.1 e.2 he
        have hfa := flowAt_sameOK hlo (T := T) (hreaders := hreaders) (code := code) (act := act)
          (couponOutL := couponOutL) (ρ := ρ) (σ := σ) hs.1 hyf htf'
        rw [hfa]
        have := letterVals_sameOK g hs.2 ρ _ _ _ _ (o + leafCount f) (o' + leafCount f) _ hyg htg' e he
        have hm : mvLet (o + leafCount f) (o' + leafCount f) e = mvLet o o' e := by
          simp only [mvLet, Prod.mk.injEq, and_true]; omega
        rwa [hm] at this
  | .tensor f g, hs, ρ, vb, vb', tb, tb', o, o', σ, hy, ht, e, he => by
      obtain ⟨hif, -, hlf, hnf⟩ := sameOK_letters hlo f hs.1
      obtain ⟨-, hog, -, hng⟩ := sameOK_letters hlo g hs.2
      obtain ⟨hyf, hyg⟩ := slices_split y y' vb vb' (nVars f) (nVars g) (by rw [← nVars_tensor]; exact hy)
      have hnc : nTurns X' ws' letterCup' (.tensor f g) = nTurns X ws letterCup (.tensor f g) := by
        rw [nTurns_tensor, nTurns_tensor, hnf, hng]
      obtain ⟨htf, htg⟩ := slices_split t t' tb tb' (nTurns X ws letterCup f) (nTurns X ws letterCup g) (by
        rw [← nTurns_tensor, ht, hnc])
      have htf' : (t.drop tb).take (nTurns X ws letterCup f) = (t'.drop tb').take (nTurns X' ws' letterCup' f) := by
        rw [hnf]; exact htf
      have htg' : (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) =
          (t'.drop (tb' + nTurns X' ws' letterCup' f)).take (nTurns X' ws' letterCup' g) := by
        rw [hnf, hng]; exact htg
      have htop : topCL code act (inPC T X' ws') (outPC T X' ws') g ((y'.drop (vb' + nVars f)).take (nVars g)) ρ =
          topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ := by
        rw [← hyg]; exact sameOK_topCL hlo g hs.2 _ ρ
      have e1 : outPC T X' ws' g = outPC T X ws g := by simp only [outPC, hog]
      have e2 : inPC T X' ws' f = inPC T X ws f := by simp only [inPC, hif]
      simp only [letterVals, List.mem_append] at he ⊢
      rw [htop, e1, e2, hlf]
      rcases he with he | he
      · exact Or.inl (letterVals_sameOK f hs.1 _ vb vb' tb tb' o o' _ hyf htf' e he)
      · right
        have := letterVals_sameOK g hs.2 ρ _ _ _ _ (o + leafCount f) (o' + leafCount f) _ hyg htg' e he
        have hr := letterVals_range ρ g _ _ _ y t _ e.1 e.2 he
        have hm : mvLet (o + leafCount f) (o' + leafCount f) e = mvLet o o' e := by
          simp only [mvLet, Prod.mk.injEq, and_true]; omega
        rwa [hm] at this
  | .occ k, hs, ρ, vb, vb', tb, tb', o, o', σ, hy, ht, e, he =>
      mem_leafVals_mv hlo hs (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (flowAt_sameOK hlo hs hy ht) he
  | .read a, hs, ρ, vb, vb', tb, tb', o, o', σ, hy, ht, e, he =>
      mem_leafVals_mv hlo hs (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (flowAt_sameOK hlo hs hy ht) he
  | .select ls, hs, ρ, vb, vb', tb, tb', o, o', σ, hy, ht, e, he =>
      mem_leafVals_mv hlo hs (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (flowAt_sameOK hlo hs hy ht) he
  | .identity q, hs, ρ, vb, vb', tb, tb', o, o', σ, hy, ht, e, he =>
      mem_leafVals_mv hlo hs (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (flowAt_sameOK hlo hs hy ht) he
  | .cup q, hs, ρ, vb, vb', tb, tb', o, o', σ, hy, ht, e, he =>
      mem_leafVals_mv hlo hs (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (flowAt_sameOK hlo hs hy ht) he
  | .cap q, hs, ρ, vb, vb', tb, tb', o, o', σ, hy, ht, e, he =>
      mem_leafVals_mv hlo hs (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (flowAt_sameOK hlo hs hy ht) he
  | .table l s t₀, hs, ρ, vb, vb', tb, tb', o, o', σ, hy, ht, e, he =>
      mem_leafVals_mv hlo hs (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (flowAt_sameOK hlo hs hy ht) he

end Letters

/-! ## A letter off the sites -/

section Leaves

variable (T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t') in
/-- **A leaf off the sites of matched expressions** along the public flow: the leaf `p` of the first, numbered from
`o`, and the leaf `p'` of the second, numbered from `o'`, at the same place of a subterm agreeing off the sites, through
matched composites and tensor products. -/
inductive LeafIn : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount →
    ℕ → ℕ → ℕ → ℕ → Prop
  | same {c : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' i : ℕ}
      (hs : SameOK X X' ws ws' letterCup letterCup' tabF tabF' c)
      (hy : (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c))
      (ht : (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c))
      (hi : i < leafCount c) :
      LeafIn c c vb vb' tb tb' ρ σ o o' (o + i) (o' + i)
  | compL {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ}
      (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
      (hf : LeafIn f f' vb vb' tb tb' ρ σ o o' p p')
      (hg : FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' g g'
        (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f) (tb' + nTurns X' ws' letterCup' f') ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f vb tb y t σ)) :
      LeafIn (.comp f g) (.comp f' g') vb vb' tb tb' ρ σ o o' p p'
  | compR {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ}
      (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
      (hf : FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' f f'
        vb vb' tb tb' ρ σ)
      (hg : LeafIn g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f vb tb y t σ)
        (o + leafCount f) (o' + leafCount f') p p') :
      LeafIn (.comp f g) (.comp f' g') vb vb' tb tb' ρ σ o o' p p'
  | tensorL {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ}
      (hf : LeafIn f f' vb vb' tb tb' (permLift (outPC T X ws g) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inPC T X ws f) (permLift (outPC T X ws g) ρ)) (σ.take (inLen ws f))) o o' p p')
      (hg : FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' g g'
        (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f) (tb' + nTurns X' ws' letterCup' f') ρ
        (σ.drop (inLen ws f))) :
      LeafIn (.tensor f g) (.tensor f' g') vb vb' tb tb' ρ σ o o' p p'
  | tensorR {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ}
      (hf : FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' f f'
        vb vb' tb tb' (permLift (outPC T X ws g) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inPC T X ws f) (permLift (outPC T X ws g) ρ)) (σ.take (inLen ws f))))
      (hg : LeafIn g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') ρ (σ.drop (inLen ws f)) (o + leafCount f) (o' + leafCount f') p p') :
      LeafIn (.tensor f g) (.tensor f' g') vb vb' tb tb' ρ σ o o' p p'

/-- **A leaf off the sites lies in the leaves of the expression.** -/
theorem LeafIn.range {c c' : CExpr R₀.signature} {vb vb' tb tb' o o' p p' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : LeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ o o' p p') :
    o ≤ p ∧ p < o + leafCount c := by
  induction h with
  | same _ _ _ hi => exact ⟨by omega, by omega⟩
  | compL _ _ _ ih => simp only [leafCount]; omega
  | compR _ _ _ ih => simp only [leafCount]; omega
  | tensorL _ _ ih => simp only [leafCount]; omega
  | tensorR _ _ ih => simp only [leafCount]; omega

/-- **The expressions of a leaf off the sites are matched.** -/
theorem LeafIn.flowMatch {c c' : CExpr R₀.signature} {vb vb' tb tb' o o' p p' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : LeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ o o' p p') :
    FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ := by
  induction h with
  | same hs hy ht _ => exact .same hs hy ht
  | compL hor _ hg ih => exact .comp hor ih hg
  | compR hor hf _ ih => exact .comp hor hf ih
  | tensorL _ hg ih => exact .tensor ih hg
  | tensorR hf _ ih => exact .tensor hf ih

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **The positions at the letters off the sites transfer** (Lemma 14.37): every position carried by a letter
`(p, k)` of a leaf off the sites of the first expression, at its right lift and input, is carried by the letter
`(p', k)` of the corresponding leaf of the second. -/
theorem letterVals_leafIn {c c' : CExpr R₀.signature} {vb vb' tb tb' o o' p p' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : LeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
      vb vb' tb tb' ρ σ o o' p p') :
    ∀ (k v : ℕ), ((p, k), v) ∈ letterVals T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL
        tabF ρ c vb tb o y t σ →
      ((p', k), v) ∈ letterVals T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL
        tabF' ρ c' vb' tb' o' y' t' σ := by
  induction h with
  | @same c vb vb' tb tb' ρ σ o o' i hs hy ht hi =>
      intro k v hm
      have := letterVals_sameOK hlo c hs ρ vb vb' tb tb' o o' σ hy ht _ hm
      simpa [mvLet, Nat.add_comm] using this
  | @compL f g f' g' vb vb' tb tb' ρ σ o o' p p' hor hf hg ih =>
      intro k v hm
      have hr := LeafIn.range hf
      simp only [letterVals, List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl (ih k v hm)
      · have := letterVals_range ρ g _ _ _ y t _ _ v hm
        simp only at this
        omega
  | @compR f g f' g' vb vb' tb tb' ρ σ o o' p p' hor hf hg ih =>
      intro k v hm
      have hr := LeafIn.range hg
      simp only [letterVals, List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · have := letterVals_range ρ f _ _ _ y t _ _ v hm
        simp only at this
        omega
      · right
        rw [flowAt_flowMatch hlo hf]
        exact ih k v hm
  | @tensorL f g f' g' vb vb' tb tb' ρ σ o o' p p' hf hg ih =>
      intro k v hm
      have lf := letters_flowMatch hlo (LeafIn.flowMatch hf)
      have lg := letters_flowMatch hlo hg
      have hlen : inLen ws' f' = inLen ws f := by
        rw [← length_inLettersC X' ws' f', ← length_inLettersC X ws f, lf.1]
      have e1 : outPC T X' ws' g' = outPC T X ws g := by simp only [outPC, lg.2]
      have e2 : inPC T X' ws' f' = inPC T X ws f := by simp only [inPC, lf.1]
      have hr := LeafIn.range hf
      simp only [letterVals, List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · left
        rw [topCL_flowMatch hlo hg, e1, e2, hlen]
        exact ih k v hm
      · have := letterVals_range ρ g _ _ _ y t _ _ v hm
        simp only at this
        omega
  | @tensorR f g f' g' vb vb' tb tb' ρ σ o o' p p' hf hg ih =>
      intro k v hm
      have lf := letters_flowMatch hlo hf
      have hlen : inLen ws' f' = inLen ws f := by
        rw [← length_inLettersC X' ws' f', ← length_inLettersC X ws f, lf.1]
      have hr := LeafIn.range hg
      simp only [letterVals, List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · have := letterVals_range _ f _ _ _ y t _ _ v hm
        simp only at this
        omega
      · right
        rw [hlen]
        exact ih k v hm

end Leaves

/-! ## A fixed tensor read at its outputs -/

section Fixed

variable (X ws) in
/-- **The output legs of a local tensor matched with one selection of all its outputs**: a tensor product of legs
closed by the identity of the empty word, the leg of the output letter `a` either carrying a variable (a selection or
a reader of `a`), read by the selection at the same value, or the identity of a leaf of `a`, where the selection reads
the position that the output carries there. Along the legs: the letters `as` of the outputs, the variables `ys` of the
legs, the variables `zs` of the selection and the output `σ` of the tensor. -/
def LegsMatch : CExpr R₀.signature → List (Fin R₀.letters) → List (Fin d) → List (Fin d) → TSel R₀.readerCount → Prop
  | .identity e, [], [], [], _ => portWordAt ws e = []
  | .tensor l r, a :: as, ys, z :: zs, s :: σ =>
      ((l = .select [a] ∨ l = .read a) ∧ z.val < R₀.readerCount a ∧ ∃ ys', ys = z :: ys' ∧ LegsMatch r as ys' zs σ) ∨
      ((∃ p, l = .identity p ∧ (portWordAt ws p).map X.letterOf = [a]) ∧ s.1 = a ∧ z.val = s.2.val ∧
        LegsMatch r as ys zs σ)
  | _, _, _, _, _ => False

theorem readsSel_cons' (a : Fin R₀.letters) (as : List (Fin R₀.letters)) (z : Fin d) (zs : List (Fin d))
    (h₀ : z.val < R₀.readerCount a) :
    readsSel (readers := R₀.readerCount) (a :: as) (z :: zs) =
      (readsSel (readers := R₀.readerCount) as zs).map fun tw => ⟨a, ⟨z.val, h₀⟩⟩ :: tw := by
  simp [readsSel, h₀]

theorem moveSel_one_take (l : H) (σ : TSel R₀.readerCount) :
    T.moveSel R₀.readerCount hreaders 1 l (σ.take 1) = σ.take 1 := by
  cases σ with
  | nil => rfl
  | cons s σ =>
      obtain ⟨a, i⟩ := s
      simp only [List.take_succ_cons, List.take_zero, LiftedLetters.moveSel]
      congr 1
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      simp [RecordDatum.readerAct_one]

theorem outLettersC_legsMatch : ∀ (R : CExpr R₀.signature) (as : List (Fin R₀.letters)) (ys zs : List (Fin d))
    (σ : TSel R₀.readerCount), LegsMatch X ws R as ys zs σ → outLettersC X ws R = as
  | .identity e, [], [], [], _, h => by simp [outLettersC, LegsMatch] at h ⊢; simp [h]
  | .tensor l r, a :: as, ys, z :: zs, s :: σ, h => by
      rcases h with ⟨hl, -, ys', -, hr⟩ | ⟨⟨p, rfl, hp⟩, -, -, hr⟩
      · rcases hl with rfl | rfl <;> simp [outLettersC, outLettersC_legsMatch r as ys' zs σ hr]
      · simp [outLettersC, hp, outLettersC_legsMatch r as ys zs σ hr]
  | .identity _, [], [], _ :: _, _, h | .identity _, [], _ :: _, _, _, h | .identity _, _ :: _, _, _, _, h => by
      simp [LegsMatch] at h
  | .tensor _ _, [], _, _, _, h | .tensor _ _, _ :: _, _, [], _, h | .tensor _ _, _ :: _, _, _ :: _, [], h => by
      simp [LegsMatch] at h
  | .occ _, _, _, _, _, h | .read _, _, _, _, _, h | .select _, _, _, _, _, h | .table _ _ _, _, _, _, _, h
  | .cup _, _, _, _, _, h | .cap _, _, _, _, _, h | .comp _ _, _, _, _, _, h => by
      simp [LegsMatch] at h

theorem topCL_legsMatch (hact : ∀ u, act u 1 = 1) (inProgram outP : CExpr R₀.signature → H) :
    ∀ (R : CExpr R₀.signature) (as : List (Fin R₀.letters)) (ys zs : List (Fin d)) (σ : TSel R₀.readerCount),
      LegsMatch X ws R as ys zs σ → ∀ (vs : List (Fin d)) (ρ : H), topCL code act inProgram outP R vs ρ = 1
  | .identity e, [], [], [], _, _, _, _ => rfl
  | .tensor l r, a :: as, ys, z :: zs, s :: σ, h, vs, ρ => by
      simp only [topCL]
      rcases h with ⟨hl, -, ys', -, hr⟩ | ⟨⟨p, rfl, -⟩, -, -, hr⟩
      · rw [topCL_legsMatch hact inProgram outP r as ys' zs σ hr, hact]
        rcases hl with rfl | rfl <;> rfl
      · rw [topCL_legsMatch hact inProgram outP r as ys zs σ hr, hact]
        rfl
  | .identity _, [], [], _ :: _, _, h, _, _ | .identity _, [], _ :: _, _, _, h, _, _
  | .identity _, _ :: _, _, _, _, h, _, _ => by simp [LegsMatch] at h
  | .tensor _ _, [], _, _, _, h, _, _ | .tensor _ _, _ :: _, _, [], _, h, _, _
  | .tensor _ _, _ :: _, _, _ :: _, [], h, _, _ => by simp [LegsMatch] at h
  | .occ _, _, _, _, _, h, _, _ | .read _, _, _, _, _, h, _, _ | .select _, _, _, _, _, h, _, _
  | .table _ _ _, _, _, _, _, h, _, _ | .cup _, _, _, _, _, h, _, _ | .cap _, _, _, _, _, h, _, _
  | .comp _ _, _, _, _, _, h, _, _ => by simp [LegsMatch] at h

theorem nVars_legsMatch : ∀ (R : CExpr R₀.signature) (as : List (Fin R₀.letters)) (ys zs : List (Fin d))
    (σ : TSel R₀.readerCount), LegsMatch X ws R as ys zs σ → nVars R = ys.length
  | .identity e, [], [], [], _, _ => by simp [nVars, CExpr.varKinds]
  | .tensor l r, a :: as, ys, z :: zs, s :: σ, h => by
      rw [nVars_tensor]
      rcases h with ⟨hl, -, ys', rfl, hr⟩ | ⟨⟨p, rfl, -⟩, -, -, hr⟩
      · rw [nVars_legsMatch r as ys' zs σ hr]
        rcases hl with rfl | rfl <;> simp [nVars, CExpr.varKinds] <;> omega
      · rw [nVars_legsMatch r as ys zs σ hr]
        simp [nVars, CExpr.varKinds]
  | .identity _, [], [], _ :: _, _, h | .identity _, [], _ :: _, _, _, h | .identity _, _ :: _, _, _, _, h => by
      simp [LegsMatch] at h
  | .tensor _ _, [], _, _, _, h | .tensor _ _, _ :: _, _, [], _, h | .tensor _ _, _ :: _, _, _ :: _, [], h => by
      simp [LegsMatch] at h
  | .occ _, _, _, _, _, h | .read _, _, _, _, _, h | .select _, _, _, _, _, h | .table _ _ _, _, _, _, _, h
  | .cup _, _, _, _, _, h | .cap _, _, _, _, _, h | .comp _ _, _, _, _, _, h => by
      simp [LegsMatch] at h

theorem readsSel_legsMatch : ∀ (R : CExpr R₀.signature) (as : List (Fin R₀.letters)) (ys zs : List (Fin d))
    (σ : TSel R₀.readerCount), LegsMatch X ws R as ys zs σ →
      (readsSel (readers := R₀.readerCount) as zs).isSome
  | .identity e, [], [], [], _, _ => rfl
  | .tensor l r, a :: as, ys, z :: zs, s :: σ, h => by
      rcases h with ⟨-, hz, ys', -, hr⟩ | ⟨-, hs1, hz, hr⟩
      · rw [readsSel_cons' a as z zs hz]
        simpa using readsSel_legsMatch r as ys' zs σ hr
      · have hz' : z.val < R₀.readerCount a := by rw [hz, ← hs1]; exact s.2.isLt
        rw [readsSel_cons' a as z zs hz']
        simpa using readsSel_legsMatch r as ys zs σ hr
  | .identity _, [], [], _ :: _, _, h | .identity _, [], _ :: _, _, _, h | .identity _, _ :: _, _, _, _, h => by
      simp [LegsMatch] at h
  | .tensor _ _, [], _, _, _, h | .tensor _ _, _ :: _, _, [], _, h | .tensor _ _, _ :: _, _, _ :: _, [], h => by
      simp [LegsMatch] at h
  | .occ _, _, _, _, _, h | .read _, _, _, _, _, h | .select _, _, _, _, _, h | .table _ _ _, _, _, _, _, h
  | .cup _, _, _, _, _, h | .cap _, _, _, _, _, h | .comp _ _, _, _, _, _, h => by
      simp [LegsMatch] at h

/-- **The output legs read as the matched selection.** -/
theorem flowCL_legsMatch (hact : ∀ u, act u 1 = 1) :
    ∀ (R : CExpr R₀.signature) (as : List (Fin R₀.letters)) (ys zs : List (Fin d)) (σ : TSel R₀.readerCount),
      LegsMatch X ws R as ys zs σ → ∀ (ρ : H) (ts : List (Fin d)),
      T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ R ys ts σ =
        ((readsSel (readers := R₀.readerCount) as zs).map (· ++ σ.drop as.length)).getD []
  | .identity e, [], [], [], σ, _, ρ, ts => by simp [LiftedLetters.flowCL, readsSel]
  | .tensor l r, a :: as, ys, z :: zs, s :: σ, h, ρ, ts => by
      have hsome := readsSel_legsMatch (d := d) (X := X) (ws := ws) r as
      rcases h with ⟨hl, hz, ys', rfl, hr⟩ | ⟨⟨p, rfl, hp⟩, hs1, hz, hr⟩
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome ys' zs σ hr)
        have hrest := flowCL_legsMatch hact r as ys' zs σ hr ρ
        rw [readsSel_cons' a as z zs hz, hw]
        rcases hl with rfl | rfl
        · simp only [LiftedLetters.flowCL, nVars, CExpr.varKinds, inLen]
          simp [hrest, hw, readsSel, hz]
          obtain ⟨sa, si⟩ := s
          rfl
        · simp only [LiftedLetters.flowCL, nVars, CExpr.varKinds, inLen]
          simp [hrest, hw, readsSel, hz]
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome ys zs σ hr)
        have hrest := flowCL_legsMatch hact r as ys zs σ hr ρ
        have hz' : z.val < R₀.readerCount a := by rw [hz, ← hs1]; exact s.2.isLt
        have hlen : inLen ws (CExpr.identity (S := R₀.signature) p) = 1 := by
          show (portWordAt ws p).length = 1
          have := congrArg List.length hp
          simpa using this
        rw [readsSel_cons' a as z zs hz', hw]
        simp only [LiftedLetters.flowCL, hlen, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero]
        have hv0 : nVars (CExpr.identity (S := R₀.signature) p) = 0 := by simp [nVars, CExpr.varKinds]
        have ht0 : (wordCoords ws X (turnCoords X letterCup ws) (CExpr.identity (S := R₀.signature) p)).length = 0 := by
          simp [wordCoords, turnCoords]
        rw [hv0, ht0, List.drop_zero, List.drop_zero, topCL_legsMatch hact _ _ r as ys zs σ hr, hrest, hw]
        have hm := moveSel_one_take (T := T) (hreaders := hreaders)
          (permLift (inPC T X ws (.identity p)) (permLift (outPC T X ws r) ρ)) (s :: σ)
        simp only [List.take_succ_cons, List.take_zero] at hm
        rw [hm]
        obtain ⟨sa, si⟩ := s
        simp only at hs1 hz
        subst hs1
        simp only [Option.map_some, Option.getD_some, List.cons_append, List.nil_append, List.length_cons,
          List.drop_succ_cons]
        congr 1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hz.symm))
  | .identity _, [], [], _ :: _, _, h, _, _ | .identity _, [], _ :: _, _, _, h, _, _
  | .identity _, _ :: _, _, _, _, h, _, _ => by simp [LegsMatch] at h
  | .tensor _ _, [], _, _, _, h, _, _ | .tensor _ _, _ :: _, _, [], _, h, _, _
  | .tensor _ _, _ :: _, _, _ :: _, [], h, _, _ => by simp [LegsMatch] at h
  | .occ _, _, _, _, _, h, _, _ | .read _, _, _, _, _, h, _, _ | .select _, _, _, _, _, h, _, _
  | .table _ _ _, _, _, _, _, h, _, _ | .cup _, _, _, _, _, h, _, _ | .cap _, _, _, _, _, h, _, _
  | .comp _ _, _, _, _, _, h, _, _ => by simp [LegsMatch] at h

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **A fixed tensor read at its outputs is a site** (Section 14.10, the evaluation expression): the local tensor `k`
with source legs `R₁` agreeing off the sites and output legs `R₂`, and the same tensor read at all its outputs by one
selection, agree at a right lift and an input, read at the same variables `ys₁` of the source legs and `yk` of the
tensor and at the same turn slots, when the selection matches the output legs (`LegsMatch`): its variable at a leg
carrying a variable is the variable of the leg, and at an identity leg the position that the output of the tensor
carries there. -/
theorem siteAt_fixed (hact : ∀ u, act u 1 = 1) (R₁ R₂ : CExpr R₀.signature) (k : Fin R₀.signature.coupons)
    (as : List (Fin R₀.letters)) (h₁ : SameOK X X' ws ws' letterCup letterCup' tabF tabF' R₁)
    (ys₁ : List (Fin d)) (hys₁ : ys₁.length = nVars R₁) (yk : Fin d) (yv zs ts : List (Fin d)) (ρ : H)
    (σ : TSel R₀.readerCount)
    (hlegs : LegsMatch X ws R₂ as yv zs (couponOutL ρ k
      (topCL code act (inPC T X ws) (outPC T X ws) (.occ k) [yk] ρ)
      (T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ R₁ ys₁
        (ts.take (nTurns X ws letterCup R₁)) σ))) :
    SiteAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF'
      (.comp R₁ (.comp (.occ k) R₂)) (.comp R₁ (.comp (.occ k) (.select as))) (ys₁ ++ yk :: yv) (ys₁ ++ yk :: zs) ts ts
      ρ σ := by
  obtain ⟨hi₁, ho₁, -, hn₁⟩ := sameOK_letters hlo R₁ h₁
  have hoR := outLettersC_legsMatch R₂ as yv zs _ hlegs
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
  have ht1 : (wordCoords ws' X' (turnCoords X' letterCup' ws') R₁).length =
      (wordCoords ws X (turnCoords X letterCup ws) R₁).length := hn₁
  have ht2 : (wordCoords ws X (turnCoords X letterCup ws) (CExpr.occ (S := R₀.signature) k)).length = 0 := by
    simp [wordCoords]
  have ht3 : (wordCoords ws' X' (turnCoords X' letterCup' ws') (CExpr.occ (S := R₀.signature) k)).length = 0 := by
    simp [wordCoords]
  have hd1 : (ys₁ ++ yk :: yv).take (nVars R₁) = ys₁ := by rw [← hys₁]; simp
  have hd2 : (ys₁ ++ yk :: yv).drop (nVars R₁) = yk :: yv := by rw [← hys₁]; simp
  have hd1' : (ys₁ ++ yk :: zs).take (nVars R₁) = ys₁ := by rw [← hys₁]; simp
  have hd2' : (ys₁ ++ yk :: zs).drop (nVars R₁) = yk :: zs := by rw [← hys₁]; simp
  refine ⟨hi₁, hout, ?_, ?_⟩
  · simp only [topCL]
    rw [hd1, hd2, hd1', hd2', sameOK_topCL hlo R₁ h₁, e1, e2, e3, e4, hv1,
      topCL_legsMatch hact _ _ R₂ as yv zs _ hlegs]
    rfl
  · simp only [LiftedLetters.flowCL]
    rw [hd1, hd2, hd1', hd2', ht1, sameOK_flowCL hlo R₁ h₁, hv1]
    simp only [ht2, ht3, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [flowCL_legsMatch hact R₂ as yv zs _ hlegs]
    rfl

end Fixed

end Match

end SymPlGH.Paper.Section14Record
