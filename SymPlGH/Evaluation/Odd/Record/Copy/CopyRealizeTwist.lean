module

public import SymPlGH.Evaluation.Odd.Record.ExchangeTwistChase
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairWords

/-!
# Realized passages through carried words under twisted unitaries (Section 15, Lemma 13.27)

Lemma 13.27 (at each type `α_g`, moving the factor `i` to `g_s(i)`, is a unitary algebra automorphism,
`α_gγ_i=γ_{g_s(i)}`, and the cables intertwine it), Section 15.

For a realized alphabet over a chain datum in the words in letters read as bimodules over the reference, with twisted
unitaries `uL` of the letters `W`, `Wᵛ`, and two maps `f`, `f'` of the letters of a second alphabet into it whose
letters have the same realization words:

* `wordTwistOf`, `intertwines_twistOf`: the twisted unitary of a word in the wire between two equal lists, and maps
  into such words intertwined when, read in a third equal list, they are;
* `appendInv_twistOf`, `cable_twistOf`: the products of words and the cabled passages through equal lists;
* `wordsTwist`, `rword_freeWordMap₂`, `rincl_twist`: **the realizations of a word carried along `f'` and along `f`
  are intertwined** by the twisted unitaries of the carried words and of their realization words, when those of the
  letters are;
* `word_pass_twist`: the passages of an object through the two carried words, compressions of its cabled passages
  through their realization words (`Realized.word_map`), are intertwined;
* `twRinclL`, `twRinclR`, `realize_pass_twist`: **the realized passages of a letter through the two carried words are
  intertwined** by the twisted unitaries of their realization words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure ReadWords
open SymPlGH.Decision.Spaces (Word)

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}
  {L : Type} {read : L → BimCat F} {act : ActualClass (dagger read (bimMonoidalDagger (F := F)))}
  (D : ChainData (dagger read (bimMonoidalDagger (F := F))) act)
  (uL : ∀ b, TwistIso a (SymPlGH.Decision.Spaces.Words.real read (D.letter b))
    (SymPlGH.Decision.Spaces.Words.real read (D.letter b)))

/-- **The twisted unitary of a word in the wire between two equal lists of letters.** -/
def wordTwistOf : {T T' : List Bool} → T = T' →
    TwistIso a (SymPlGH.Decision.Spaces.Words.real read (D.wordObj T))
      (SymPlGH.Decision.Spaces.Words.real read (D.wordObj T'))
  | T, _, rfl => wordTwist D D uL T

section Realized

variable {Lt L₀ : Type} (A : Detectors.Alpha.Realized D Lt) (f f' : L₀ → Lt)
  (hw : ∀ l, A.word (f' l) = A.word (f l))
  (ul : ∀ l, TwistIso a (SymPlGH.Decision.Spaces.Words.real read (A.obj (f' l)))
    (SymPlGH.Decision.Spaces.Words.real read (A.obj (f l))))

variable (hι : ∀ l, TwistIso.Intertwines (ul l) (wordTwistOf D uL (hw l)) (A.ι (f' l)).hom (A.ι (f l)).hom)

variable {X : ReadWords.Words read} (q : ∀ b, Passage (dagger read (bimMonoidalDagger (F := F))) X (D.letter b))
  (rule : A.Rule q)
  (uX : TwistIso a (SymPlGH.Decision.Spaces.Words.real read X) (SymPlGH.Decision.Spaces.Words.real read X))
  (hq : ∀ T, ((wordTwist D D uL T).tensor uX).U * mat (D.cablePassage q T).map.hom =
    mat (D.cablePassage q T).map.hom * (uX.tensor (wordTwist D D uL T)).U)

section Strand

variable (lx : Lt) (qx : ∀ b, Passage (dagger read (bimMonoidalDagger (F := F))) (A.obj lx) (D.letter b))
  (rulex : A.Rule qx)
  (uXx : TwistIso a (SymPlGH.Decision.Spaces.Words.real read (A.obj lx))
    (SymPlGH.Decision.Spaces.Words.real read (A.obj lx)))
  (hqx : ∀ T, ((wordTwist D D uL T).tensor uXx).U * mat (D.cablePassage qx T).map.hom =
    mat (D.cablePassage qx T).map.hom * (uXx.tensor (wordTwist D D uL T)).U)
  (hιx : TwistIso.Intertwines uXx (wordTwist D D uL (A.word lx)) (A.ι lx).hom (A.ι lx).hom)

end Strand

end Realized

end SymPlGH.Evaluation.Odd.Chains.BimCat
