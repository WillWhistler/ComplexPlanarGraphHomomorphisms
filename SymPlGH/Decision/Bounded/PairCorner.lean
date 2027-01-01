module

public import SymPlGH.Decision.Bounded.PairSkel
public import SymPlGH.Decision.Spaces.Pair.CornerRemainders

/-!
# The bounded pair theorem at a corner (Sections 43 and 44)

Sections 43 and 44 (the alphabet: the two symmetric letters and each
**whole** remainder are restricted to `o` at both ends): `PairShapeDataBo pairNormO pairBndO`. The
letters are the symmetric
letters of the pair setup at the corner of `o`; the remainders are `L^ε ⊗ o P_S o`, each chain word restricted to
`o` as a whole (`PairSetup.remObjO`). The products of two remainders decompose through the reductions of the uncut
chain words by the uncut pair data (`PairSetup.exists_decompositionsLO`), and the duals of the remainders are built
from the restricted duals of the uncut words (`PairSetup.dualRemO`).

**Sizes** (Theorem 43.9). When every restricted word `o P_w o` has at most `q^|w| k` coordinates, a restricted
remainder and its dual have at most `max k (n c) · q^n k` (`card_remO_le`, `card_dualRemO_le`), the dual of a
restricted word lying isometrically in the restricted reversed word (`card_cwordPair_dual_le`). With the restricted
central letters bounded by `p³`, the theorem is `pair_shapeData_core` at `p³`: `pairNormO` and `pairBndO` are
`pairNorm` and `pairBnd` with `p³` in place of `p`.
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

/-! ### The integers -/

/-! ### Sizes of the restricted alphabet (Theorem 43.9) -/

universe u v

section Sizes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)]
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor (Corner.dagger (d := d) (o := o)) F)
  {Λ : Type} {Zl : Λ → TargetRanges d} (U : PairSetup (Corner.dagger (d := d) (o := o)) (fun l => cmp o (Zl l)))
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (sums : HasOrthSums (Corner.dagger (d := d) (o := o)))
  (Pc : Γ → TargetRanges d) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) {q k : ℕ}
  (hw : ∀ w : List Γ, Fintype.card (G.obj (cmp o (listObj Pc w))).bim.ι ≤ q ^ w.length * k)

end Sizes

/-! ### The bounded pair theorem at a corner -/

end SymPlGH.Decision.Bounded
