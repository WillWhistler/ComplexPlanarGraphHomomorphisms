module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintHole

/-!
# Chains inside a hole whose first site takes any colours (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

When the first site of a hole of a matched context takes any colours at its two ends (a local tensor with its legs, as
at a fixed tensor of `D⁺`, `paintOK_wrapOcc`), it is coloured with the private colours of the boundary letters of the
second site moved by the sites, so every chain of the first filling inside the hole between two boundary letters is a
chain with share steps of the second filling between the corresponding letters with the same move up to the moves by
the sites (`hseg_of_paintAny`, the hypothesis `hseg` of `letterChain_splice` at the hole).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Any

variable {Q : PlusData} {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin Q.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
    0 0 0 0 1 σ)

include hlo hM in
/-- **Chains inside a hole whose first site takes any colours between two boundary letters** are chains with share
steps of the second filling between the corresponding letters, with the same move up to the moves by the sites (Lemma
14.47; the hypothesis `hseg` of `letterChain_splice` at the hole). -/
theorem hseg_of_paintAny {e e' : CExpr Q.R.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE')
    (hany : ∀ S Tg : ℕ → SiteColour,
      PaintOK T code act (inPC T X ws) (outPC T X ws) X ws passes y (fun _ _ => True) ρE e vbE oE S Tg) :
    ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (st : List (FlowStep × Bool)),
      holeBnd ws e oE bu ju = some u → holeBnd ws e oE bv jv = some v →
      holeBnd ws' e' oE' bu ju = some u' → holeBnd ws' e' oE' bv jv = some v' →
      LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u st v →
      ∃ s', LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR u' s' v' ∧
        (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ *
          chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y' s' *
          holeCorr T code act X' ws' ρE e' vbE' y' bu ju =
        (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ *
          chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y st *
          holeCorr T code act X ws ρE e vbE y bu ju := by
  obtain ⟨F, ⟨hFt, hFs, hFi⟩, -⟩ := hany
    (holeColoursSrc T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' ρE vbE')
    (holeColours T code act sm X' ws' letterCup' passes' tabTurns' K.fillR y' e' oE' false)
  obtain ⟨iE, -, hE, -⟩ := posAtL_ctxHole hlo hH hM (PosAtL.refl (outP := outPC T X ws) (ρ := 1) (c := K.fillL))
    (PosAtL.refl (outP := outPC T X' ws') (ρ := 1) (c := K.fillR))
  refine hseg_of_colour F (fun b j => holeCorr T code act X ws ρE e vbE y b j)
    (fun b j => holeCorr T code act X' ws' ρE e' vbE' y' b j) hE hFi (fun b j x x' hx hx' => ?_)
  cases b with
  | false =>
      rw [hFt j x (by simpa [holeBnd] using hx), holeColours_of hx']
      simp only [holeCorr_false, inv_one, mul_one, SiteColour.push_one]
  | true =>
      rw [hFs j x (by simpa [holeBnd] using hx)]
      simp only [holeColoursSrc, hx', holeCorr_true]
      rw [SiteColour.push_push]

end Any

section Fixed

variable {Q : PlusData} (Cat : PlusCatalogue Q) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {carries : Fin Q.R.signature.coupons → Bool}
  {X X' : CompressedExpansion Q.R.signature} {ws ws' ws₀ : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin Q.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx Q.R.signature} {σ : TSel Q.R.readerCount}

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
    0 0 0 0 1 σ)

include hlo hM in
/-- **Chains inside a hole holding a local tensor with its legs between two boundary letters** (a fixed tensor of
`D⁺`) are chains with share steps of the second filling between the corresponding letters, with the same move up to
the moves by the sites (Lemma 14.47; the hypothesis `hseg` of `letterChain_splice` at the hole). -/
theorem hseg_wrapOcc_hole (lg : ℕ → Letter → CExpr Q.R.signature) (hleg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin Q.R.signature.coupons) (u v : Word) {e' : CExpr Q.R.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 1 0 0 (Cat.wrapOcc ws₀ lg k u v) e' vbE vbE' ρE oE oE') :
    ∀ (bu bv : Bool) (ju jv : ℕ) (x z x' z' : ℕ × ℕ) (st : List (FlowStep × Bool)),
      holeBnd ws (Cat.wrapOcc ws₀ lg k u v) oE bu ju = some x → holeBnd ws (Cat.wrapOcc ws₀ lg k u v) oE bv jv = some z →
      holeBnd ws' e' oE' bu ju = some x' → holeBnd ws' e' oE' bv jv = some z' →
      LetterChainIn (ws := ws) (passes := passes)
        (fun w => oE ≤ w.1 ∧ w.1 < oE + leafCount (Cat.wrapOcc ws₀ lg k u v)) K.fillL x st z →
      ∃ s', LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR x' s' z' ∧
        (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ *
          chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y' s' *
          holeCorr T code act X' ws' ρE e' vbE' y' bu ju =
        (holeCorr T code act X ws ρE (Cat.wrapOcc ws₀ lg k u v) vbE y bv jv)⁻¹ *
          chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y st *
          holeCorr T code act X ws ρE (Cat.wrapOcc ws₀ lg k u v) vbE y bu ju :=
  hseg_of_paintAny hlo hM hH fun S Tg => paintOK_wrapOcc Cat ws₀ lg hleg k u v ρE vbE oE S Tg

end Fixed

end SymPlGH.Paper.Section14Record
