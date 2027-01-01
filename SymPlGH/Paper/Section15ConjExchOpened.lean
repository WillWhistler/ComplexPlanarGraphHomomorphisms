module

public import SymPlGH.Paper.Section15ConjExchThird
public import SymPlGH.Evaluation.Odd.Fine.FineCutCrossings

/-!
# Lemma 15.66: the opened conjugate exchange of two fine strands

The conjugate `ū` of the exchange of two fine strands is a natural map of the tensor carriers of the fine code family
(`FineCodeData.exchConj_hom`); opened at a component it is a map of words of the opened fine strands:

* `FineCodeData.openedExchC`: the opening of `ū_{p',p}` between the tensor comparisons;
* `FineCodeData.fineLetterPassC`: the same among the opened fine strands;
* `FineCodeData.fine_braid_letterC`: the passage of every opened fine strand is natural for it (Lemma 13.9, the
  third strand passing the pair, `FineCodeData.exchConj_braid_third`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

attribute [local instance] StrandComponent.positionGroup

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- **The opened conjugate exchange of two fine strands** at a component: the opening of the conjugate `ū_{p',p}`
of the physical exchange between the tensor comparisons. -/
def openedExchC (p' p : Bool) :
    d.strandLine R hV hp pass p' ⊗ d.strandLine R hV hp pass p ⟶
      d.strandLine R hV hp pass p ⊗ d.strandLine R hV hp pass p' :=
  show (d.strandLine R hV hp pass p' ⊗ d.strandLine R hV hp pass p).bo ⟶
      (d.strandLine R hV hp pass p ⊗ d.strandLine R hV hp pass p').bo from
  (carrierTensorIso R (d.strandCarrier p') (d.strandCarrier p) hV hp (pass p') (pass p)
      (d.pass_strands R hV hp pass p' p)).hom ≫
    carrierHom R hV hp (d.exchConj_hom p' p)
      (d.pass_strands R hV hp pass p' p) (d.pass_strands R hV hp pass p p') ≫
    (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p') hV hp (pass p) (pass p')
      (d.pass_strands R hV hp pass p p')).inv

/-- **The conjugate passage of the opened strand `p'` through the opened strand `l`**, among the opened strands. -/
def fineLetterPassC (p' l : Bool) :
    letterObj (openedLetters (d.strandLetters R hV hp pass)) p' ⊗
        letterObj (openedLetters (d.strandLetters R hV hp pass)) l ⟶
      letterObj (openedLetters (d.strandLetters R hV hp pass)) l ⊗
        letterObj (openedLetters (d.strandLetters R hV hp pass)) p' :=
  d.openedExchC R hV hp pass p' l

/-- **The passage of an opened fine strand is natural for the opened conjugate exchange** (Lemma 13.9, the third
strand passing the pair): the passage of the strand `p` is natural for `ū_{p',l}`. -/
theorem fine_braid_letterC (p p' l : Bool) :
    (d.fineDetector R hV hp pass p).Natural (d.fineLetterPassC R hV hp pass p' l) := by
  unfold DetectorPassage.Natural
  simp only [fineDetector, wordDetector_pass_tensor, wordDetector_pass_letter, cablePass', Category.assoc]
  exact tensorOpened_braid3 (d.exch_hom p p') (d.exch_hom p l)
    (d.exchConj_hom p' l) (pass p) (pass p') (pass l)
    (d.pass_strands R hV hp pass p p') (d.pass_strands R hV hp pass p' p) (d.pass_strands R hV hp pass p l)
    (d.pass_strands R hV hp pass l p) (d.pass_strands R hV hp pass p' l) (d.pass_strands R hV hp pass l p')
    (passesCarrier_tensor R hV hp _ _ (pass p) (d.pass_strands R hV hp pass p' l))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass p p') (pass l))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass p' p) (pass l))
    (passesCarrier_tensor R hV hp _ _ (pass p') (d.pass_strands R hV hp pass p l))
    (passesCarrier_tensor R hV hp _ _ (pass p') (d.pass_strands R hV hp pass l p))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass p' l) (pass p))
    (passesCarrier_tensor R hV hp _ _ (pass p) (d.pass_strands R hV hp pass l p'))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass p l) (pass p'))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass l p) (pass p'))
    (passesCarrier_tensor R hV hp _ _ (pass l) (d.pass_strands R hV hp pass p p'))
    (passesCarrier_tensor R hV hp _ _ (pass l) (d.pass_strands R hV hp pass p' p))
    (passesCarrier_tensor R hV hp _ _ (d.pass_strands R hV hp pass l p') (pass p))
    (braid3_of_probeHalfBraid (d.exchConj_braid_third p p' l))

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
