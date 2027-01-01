module

public import SymPlGH.Even.Direct.IslandShape
public import SymPlGH.Even.Direct.Compile.CompileWordCaps
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Typed.TypedWordTabs
public import SymPlGH.Even.Direct.LabelledTextLifts
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The input of the right arm of a word subdivision is the inverse of its key node

See Lemma 14.37 (the outer words of a word subdivision), Lemma 14.36, in the labelled frame of
Lemma 13.25.

At a word subdivision `f ∘ (i₁ ⊗ (C ⊗ i₂))` of a coupon `f` between the leg port `a` and the port
`b = w₁ · leg · w₁*`, the input of the second arm of the composite is the target of `f`. With the outer words of one
length, the child `C` reads the leg and the right outer identity reads `w₁*`. When the key node `n` of the subdivision
reads the letters of `w₁` and the leg has permutation one, the right arm `C ⊗ i₂` has input permutation
`s(w₁*) = s(n)⁻¹` (`stripArm_inPC_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The right arm of a word subdivision has the inverse permutation of its key node**
(Lemmas 13.25 and 14.37): at a word
subdivision whose expansion exists, between the leg port `a` of permutation one and the port `b = w₁ · leg · w₁*`, with
outer words of one length and the key node `n` reading the letters of `w₁`. -/
theorem stripArm_inPC_eq (hmate : ∀ y, T.σ (X.letterOf (dualLetter y)) = (T.σ (X.letterOf y))⁻¹)
    (P : DecoProgram) (n A : ℕ) {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr R₀.signature}
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps))
    (hb : portWordAt ws b = portWordAt ws w₁ ++ (enlargedLegWord A ++ WordNode.dualWord (portWordAt ws w₁)))
    (hlen : (portWordAt ws w₁).length = (portWordAt ws w₂).length)
    (hleg : wordPerm T.σ ((enlargedLegWord A).map X.letterOf) = 1)
    (hn : ((P.word n).map Prod.fst).map X.letterOf = (portWordAt ws w₁).map X.letterOf) :
    EvenProg.inPC T X ws (.tensor Cc (.identity w₂)) = (wordPerm T.σ (tabNodeLetters X.letterOf P n))⁻¹ := by
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv hE
  have h1 := outLettersC_spec X ws _ hf
  have h2 := EvenProg.inLettersC_spec X ws _ hg
  have hrest : inLettersC X ws (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) =
      (portWordAt ws b).map X.letterOf := h2.symm.trans h1
  simp only [inLettersC, hb, List.map_append] at hrest
  have hcut := List.append_cancel_left hrest
  have hl : ((portWordAt ws w₂).map X.letterOf).length =
      ((WordNode.dualWord (portWordAt ws w₁)).map X.letterOf).length := by
    simp only [List.length_map, length_dualWord, hlen]
  obtain ⟨hC, hw₂⟩ := List.append_inj' hcut hl
  have hin : EvenProg.inPC T X ws (.tensor Cc (.identity w₂)) =
      wordPerm T.σ ((WordNode.dualWord (portWordAt ws w₁)).map X.letterOf) *
        wordPerm T.σ ((enlargedLegWord A).map X.letterOf) := by
    unfold EvenProg.inPC
    simp only [inLettersC]
    rw [wordPerm_append, hC, hw₂]
  rw [hin, hleg, mul_one, wordPerm_dualWord (T := T) (lo := X.letterOf) hmate, tabNodeLetters, hn]

end SymPlGH.Record.Direct
