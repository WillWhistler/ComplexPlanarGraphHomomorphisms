module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSplice
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSegments

/-!
# The chains to the cup of a crossing node and to a strip (Section 14.10, Lemma 14.47; Lemma 14.37)

A hole of a matched context sits at a position of each filling with the right lift it is read at
(`posAtL_ctxHole`). Let a hole of the first filling hold a crossing node and the hole of the second filling a strip, at
the same block of their targets, the subtree and the enlarged child moving the letters of `Y` alike. Then a chain of
letters of the first filling from a letter of a common subterm to the letter `k` of the cup of the inverse crossing of
the crossing node is a chain with share steps of the second filling from the corresponding letter to the letter `k`
of `Y` of the target of the strip table, with the same move (`stripEnd_chain`): the chain followed back from the cup to
the target of the hole is spliced into the second filling, and then followed down into the strip.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Pos

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)}

theorem PosAtL.trans {outP : CExpr R₀.signature → H} {ρ : H} {c e : CExpr R₀.signature} {o i vb : ℕ} {ρe : H}
    (he : PosAtL outP ρ c e o i vb ρe) {f : CExpr R₀.signature} {o' i' vb' : ℕ} {ρf : H}
    (hf : PosAtL outP ρe e f o' i' vb' ρf) : PosAtL outP ρ c f (o + o') (i + i') (vb + vb') ρf := by
  induction hf with
  | refl => simpa using he
  | @compL f g o₁ i₁ vb₁ ρ₁ _ ih => rw [show i + (i₁ + 1) = i + i₁ + 1 by omega]; exact .compL ih
  | @compR f g o₁ i₁ vb₁ ρ₁ _ ih =>
      rw [show o + (o₁ + leafCount f) = o + o₁ + leafCount f by omega,
        show i + (i₁ + 1 + nComp f) = i + i₁ + 1 + nComp f by omega,
        show vb + (vb₁ + nVars f) = vb + vb₁ + nVars f by omega]
      exact .compR ih
  | tens_l _ ih => exact .tens_l ih
  | @tens_r f g o₁ i₁ vb₁ ρ₁ _ ih =>
      rw [show o + (o₁ + leafCount f) = o + o₁ + leafCount f by omega,
        show i + (i₁ + nComp f) = i + i₁ + nComp f by omega,
        show vb + (vb₁ + nVars f) = vb + vb₁ + nVars f by omega]
      exact .tens_r ih

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **A hole of a matched context sits at a position of each filling** with the right lift it is read at along the
public flow. -/
theorem posAtL_ctxHole {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} (hH : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    ∀ {tb tb' : ℕ} {σ : TSel R₀.readerCount},
    CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ →
    ∀ {ρ₀ : H} {c c' : CExpr R₀.signature} {i i' : ℕ},
      PosAtL (outPC T X ws) ρ₀ c K.fillL o i vb ρ → PosAtL (outPC T X' ws') ρ₀ c' K.fillR o' i' vb' ρ →
      ∃ iE iE', PosAtL (outPC T X ws) ρ₀ c e oE iE vbE ρE ∧ PosAtL (outPC T X' ws') ρ₀ c' e' oE' iE' vbE' ρE := by
  induction hH with
  | here => intro _ _ _ _ _ _ _ _ _ h h'; exact ⟨_, _, h, h'⟩
  | compL _ ih =>
      intro tb tb' σ hM ρ₀ c c' i i' h h'
      cases hM with
      | comp hor hf hg => exact ih hf (.compL h) (.compL h')
  | compR _ ih =>
      intro tb tb' σ hM ρ₀ c c' i i' h h'
      cases hM with
      | comp hor hf hg => exact ih hg (.compR h) (.compR h')
  | @tensorL f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' _ ih =>
      intro tb tb' σ hM ρ₀ c c' i i' h h'
      cases hM with
      | tensor hf hg =>
          have hl := (letters_frameMatch hlo (flowMatch_of_ctxMatch hg)).2
          have ho : outPC T X' ws' g.fillR = outPC T X ws g.fillL := by
            show wordPerm T.σ (outLettersC X' ws' g.fillR) = wordPerm T.σ (outLettersC X ws g.fillL)
            rw [hl]
          have h2 := PosAtL.tens_l (outP := outPC T X' ws') h'
          rw [ho] at h2
          exact ih hf (.tens_l h) h2
  | tensorR _ ih =>
      intro tb tb' σ hM ρ₀ c c' i i' h h'
      cases hM with
      | tensor hf hg => exact ih hg (.tens_r h) (.tens_r h')

end Pos

section Targets

variable {Q : PlusData} (Cat : PlusCatalogue Q) {ws ws' ws₀ : WordProgram}

theorem runTgt_crossNodeC (cs : Bool) (Y Yd : ℕ × Bool) (cj : CExpr Q.R.signature) (o k : ℕ)
    (hk : k < (portWordAt ws Y).length) :
    (runTgt ws (Cat.crossNodeC ws₀ cs Y Yd cj) o)[k]? = some ((o + 15, k), false) := by
  simp [PlusCatalogue.crossNodeC, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.idPorts,
    PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, runTgt, lettersAt, leafCount, List.getElem?_append_left, hk]

theorem runTgt_stripNodeC (I : IslandPorts Q.R.signature) (Yw : Word) (k₁ : ℕ) (ec : CExpr Q.R.signature) (o k : ℕ)
    (hk : k < (portWordAt ws' (I.wp k₁)).length) :
    (runTgt ws' (stripNodeC I Yw k₁ ec) o)[k]? = some ((o + 1, k), false) := by
  simp [stripNodeC, runTgt, lettersAt, leafCount, List.getElem?_append_left, hk]

end Targets

end SymPlGH.Paper.Section14Record
