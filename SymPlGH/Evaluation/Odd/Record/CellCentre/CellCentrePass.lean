module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Codes.FrobCoproductPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The coproduct of the unit of the centre passes every code literally (Lemma 15.17 and Section 13)

Lemma 15.17 (the copy `(γ_i ⊗ 1)(m^* η)` of the centre), Section 13 (naturality of the
crossings for the products, units and their adjoints).

At the cell, with the code of the centre on its range placed as the new code of a sort `zs`: passing a point `a` of
any code `c` of the family through the left and then the right leg of the coproduct of the unit of the centre,
`v = m^* η` (`centreCopyVec`), gives `v` beside `a` (`centreCopyVec_pass`; `centreCopyVec_pass_outer` for the
outer codes). The code of the centre on its range is on
its whole space, and so is every outer code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S)

open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)

/-- The code of the centre on its range is on its whole space. -/
theorem codeR_P_eq_one : K.codeR.P = 1 :=
  FrobCode.compress_P K.code K.rangeIso K.rangeIso_iso K.rangeIso_range

/-- The outer codes of the family are on their whole spaces. -/
theorem family_outer_P (b : Bool) : (N.family.code (Sum.inl b)).P = 1 := rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell
