module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly

/-!
# The scale of the product of the comparison code is real (Lemma 15.17)

Lemma 15.17 (the product of `J`, scaled to a special Frobenius structure).

The scale `n^(-1/2) d_B k²` of the product of the comparison code at the cell is a product of real numbers, so it is
fixed by the complex conjugation (`RNatCell.jScale_star`). The action of `J` carries this scale, and its dagger law
needs it real.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The scale of the product of the comparison code is real.** -/
theorem jScale_star (n : ℕ) : star (Y.jScale n) = Y.jScale n := by
  unfold jScale cellJk RangeClosure.k
  simp only [star_mul', star_inv₀, star_pow, Complex.star_def, Complex.conj_ofReal]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
