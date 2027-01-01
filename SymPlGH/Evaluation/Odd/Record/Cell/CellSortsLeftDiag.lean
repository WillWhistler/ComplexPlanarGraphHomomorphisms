module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagLiteral
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The codes of a cell at the sorts with the comparison codes on their pin-summed copies (Lemma 15.17)

Lemma 15.17 (the opening of a code is one copy: the sum over the position pairs of its
transported lifts), Lemma 15.17 (the comparison code on the physical pair).

* `cellDiagCode`: the sub-code of a code of the cell on an isometry into its range, as a code; it is the code of
  `cellDiagLeftCode` (`cellDiagLeftCode_code`);
* `sortsLeftD`: the codes of the cell at the sorts at their left letters, the grade code and the code of the centre
  as in `sortsLeft`, the comparison codes on their sub-codes (`CellSortCode.diagLeft`);
* `sortsLeftD_grade`, `sortsLeftD_centre`, `sortsLeftD_comp`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  Word
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (k : ℕ)

variable {Y K Pw k}

/-- **The sub-code of a code of the cell on an isometry into its range, as a code** (Lemma 15.17). -/
def cellDiagCode (Dd : CellDiagData Y K Pw k) : FrobCode :=
  FrobCode.compress
    { H := Fin K.code.P.rank
      P := Dd.v * Dd.vᴴ
      m := Dd.v * (Dd.κ • (Dd.Dmᴴ * K.code.m * (Dd.Dm ⊗ₖ Dd.Dm))) * (Dd.vᴴ ⊗ₖ Dd.vᴴ)
      η := Dd.v * (Dd.κ⁻¹ • (Dd.Dmᴴ * K.code.η))
      idem := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dd.vᴴ, Dd.v_iso, Matrix.one_mul]
      adj := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      supp := supportedUnitalProduct_inflate Dd.v Dd.v_iso _ _ Dd.frob
      frob := specialDaggerFrobeniusMatrix_inflate Dd.v Dd.v_iso _ _ Dd.frob } Dd.v Dd.v_iso rfl

variable (Y) in
/-- **The codes of the cell at the sorts with the comparison codes on their sub-codes**, at their left letters at a
period above `2` (Lemma 15.17). -/
def sortsLeftD (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)) : RNatSort → LeftOpenedCode S
  | .grade => (sc .grade).leftCode hper
  | .centre => (sc .centre).leftCode hper
  | .comp j => (sc (.comp j)).diagLeft hper (Dd j)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
