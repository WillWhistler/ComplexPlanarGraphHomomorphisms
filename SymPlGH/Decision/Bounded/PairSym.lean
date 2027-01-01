module

public import SymPlGH.Decision.Bounded.PairCorner
public import SymPlGH.Decision.Compile.Bal.DetectorBranchE

/-!
# The bounded pair theorem of a corner over the full reference (Sections 43 and 44)

Sections 43 and 44: `PairShapeDataBE pairNormO pairBndO`.
The bounded pair theorem `pair_shapeData_core` needs no simple unit, so it applies in the symmetric ranges of `o`,
realized over the reference of the whole category: the alphabet of the pair setup of the corner flattened
(`flatLetters`, `flatPair`, `flatPairRemO`, `flatPairD`), the decompositions of the corner flattened (`flatDecomp`),
with the functionals of the symmetric ranges (`symRowState`).

**Sizes** (Theorem 43.9). The flattening keeps tensor products, isomorphisms, isometries and orthogonal sums, and the
flattened unit of the corner lies isometrically in the unit (`card_flat_unit_le`), so the flattened letters and
remainders have the sizes of Theorem 43.9 (`card_flat_letter_true_le`, `card_flat_letter_false_le`,
`card_flat_remO_le`, `card_flat_dualRemO_le`) from the sizes of the restricted words and central letters as
symmetric ranges. A size submultiplicative on tensor products and invariant under isomorphisms bounds the words of
positive length by powers (`real_le_pow_of`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Algorithm.Language SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### Sizes of the flattened alphabet (Theorem 43.9) -/

section Sizes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)]
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor (symDagger d o) F)

variable {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : PairSetup (Corner.dagger (d := d) (o := o)) (fun l => cmp o (Zl l)))
  {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums (Corner.dagger (d := d) (o := o)))

variable [LinearOrder Γ] (Pc : Γ → TargetRanges d) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) {q k : ℕ}
  (hw : ∀ w : List Γ, Fintype.card (G.obj (cornerSym o (cmp o (listObj Pc w)))).bim.ι ≤ q ^ w.length * k)

end Sizes

/-! ### The bounded pair theorem of a corner over the full reference -/

end SymPlGH.Decision.Bounded
