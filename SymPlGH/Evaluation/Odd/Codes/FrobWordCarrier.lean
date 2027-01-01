module

public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierTensor
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierCable
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# The words of a family of codes as carriers, and carrier maps through cables (Theorem 13.16 and Lemma 13.19)

Section 13 (the crossings of the codes), Lemma 13.19 (carriers, the cable of a carrier over a word, and
`I ⊗ f` a bimodule map exactly when `c_V (I ⊗ f) = (f ⊗ I) c_Y`).

* `codeLetterCarrier y`: a code `y` of the family is a carrier, passed by every code by its crossing;
  `codeWordCarrier w`: the word `w` is the tensor of the carriers of its letters.
* `Carrier.Hom.cable`: a map of carriers natural for the codes is natural for the cable over every word, and
  `Carrier.Hom.cable_rightAction`: it commutes with every action conjugated by the cables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **A code of the family as a carrier** (Theorem 13.16 and Lemma 13.19): every code passes it by its crossing. -/
def codeLetterCarrier (y : σ) : F.Carrier (F.code y).H where
  pass x := F.T x y
  laws x := F.laws x y
  braid s t := F.braid s t y

/-- The passage of the carrier of the letter `y` through `x` is the self-crossing matrix `T x y`. -/
theorem codeLetterCarrier_pass (y x : σ) : (F.codeLetterCarrier y).pass x = F.T x y := rfl

/-- **A word of the family as a carrier**: the tensor of the carriers of its letters. -/
def codeWordCarrier : ∀ w : List σ, F.Carrier (F.word w)
  | [] => Carrier.unitC F
  | y :: w => (F.codeLetterCarrier y).tensor (codeWordCarrier w)

variable {F} {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **A map of carriers natural for the codes is natural for the cable over every word.** -/
theorem Carrier.Hom.cable {V : F.Carrier Y} {V' : F.Carrier Z} {M : Matrix Z Y ℂ} (h : Carrier.Hom V V' M) :
    ∀ w : List σ, V'.cable w * ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix (F.word w) (F.word w) ℂ)) * V.cable w
  | [] => by
    rw [Carrier.cable_nil, Carrier.cable_nil]
    refine (matrixCarrierNaturality_iff_block (U := Unit) _ _ M).mpr fun a c => ?_
    rw [passageBlock_unitCarrierPassage, passageBlock_unitCarrierPassage]
    split_ifs <;> simp
  | s :: w => by
    rw [Carrier.cable_cons, Carrier.cable_cons]
    exact successiveCablePassage_carrierNaturality _ _ _ _ M
      ((matrixCarrierNaturality_iff_block _ _ M).mpr (h s)) (Carrier.Hom.cable h w)

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
