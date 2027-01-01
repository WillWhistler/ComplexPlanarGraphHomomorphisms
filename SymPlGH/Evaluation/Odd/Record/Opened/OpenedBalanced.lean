module

public import SymPlGH.Evaluation.Odd.Record.BalancedMultiplication
public import SymPlGH.Evaluation.Odd.Record.RightLinClosure
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants

/-!
# The opened tensor product of words through multiplication

Lemma 13.25 (the tensor rule of opened maps), Section 43 (the balanced product).

`wordJt u u' : F(u) ⊗ F(u') → F(u u')` is the multiplication map `m ⊗ (r ⊗ y') ↦ (m · r) ⊗ y'` for the
word passage of `u`, on the coordinates of the word `u u'`.

* `atUnit_otensor_wordJt`: for opened maps `f : u → v` right-linear for the word passages (`OLin`) and
  `g : u' → v'` commuting with left multiplication (`LeftComm`), the value at the unit of `f ⊗ g`
  after `wordJt u u'` is `wordJt v v'` after the tensor product of the values at the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The multiplication map of two words** on the coordinates of the joined word. -/
def wordJt (u u' : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim (u ++ u'))
      ((R.Reg × WordIdx R.letterDim u) × (R.Reg × WordIdx R.letterDim u')) L.K :=
  (jt (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')).submatrix
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) id

/-- **The opened tensor product is the tensor product through multiplication.** -/
theorem atUnit_otensor_wordJt {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v')
    (hf : R.OLin laws f) (hg : R.LeftComm laws g) :
    atUnit (R.regAlgebra laws) (otensor laws f g) * wordJt laws u u' =
      wordJt laws v v' * (atUnit (R.regAlgebra laws) f ⊗ₖ atUnit (R.regAlgebra laws) g) := by
  have h := tensorConj_mul_jt (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
    (wordPassage (R.refPassage laws) v) f g hf hg
  rw [atUnit_otensor, wordJt, wordJt]
  have e1 : (jt (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) id =
      (jt (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) (Equiv.refl _) := rfl
  rw [e1, Matrix.submatrix_mul_equiv, h]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
