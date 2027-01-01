module

public import SymPlGH.Evaluation.Odd.Codes.PinCutBlocks

/-!
# Pin cuts from two commuting families of one-code cuts (Lemma 15.16 and Section 15)

Lemma 15.16 (each probe is cut by the position of the slot of its own code),
Section 15 (the pins are pairs of points of `O_L` and `O_R`; the two codes pass a carrier by
commuting blocks).

On pins `τ = (τ_L, τ_R)`, projections `K τ` lying under `L τ_L · R τ_R` (`K τ L R = K τ`), where `L` and `R` are
families of pairwise orthogonal self-adjoint idempotents that commute with each other, are pairwise orthogonal
(`pinCuts_of_le_product`). A cut by one code separates only its own component; the two cuts together separate the
pins.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {XL XR Z : Type} [Fintype XL] [DecidableEq XL] [Fintype XR] [DecidableEq XR] [Fintype Z] [DecidableEq Z]

/-- **Two commuting families of one-component cuts.** -/
structure ComponentCuts (L : XL → Matrix Z Z ℂ) (R : XR → Matrix Z Z ℂ) : Prop where
  idemL : ∀ a, L a * L a = L a
  hermL : ∀ a, (L a)ᴴ = L a
  orthL : ∀ a a', a ≠ a' → L a * L a' = 0
  idemR : ∀ b, R b * R b = R b
  hermR : ∀ b, (R b)ᴴ = R b
  orthR : ∀ b b', b ≠ b' → R b * R b' = 0
  comm : ∀ a b, L a * R b = R b * L a

end SymPlGH.Evaluation.Odd.Codes
