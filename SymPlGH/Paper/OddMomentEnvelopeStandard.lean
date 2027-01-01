module

public import SymPlGH.Paper.OddMomentEnvelope
public import SymPlGH.Tensor.Symmetry.Twist
public import SymPlGH.Decision.Spaces.Pair.Realize
public import SymPlGH.Decision.Spaces.Words.PairReduce

/-!
# Standard duals in the formal setting of Section 43

The formal setting of Lemma 43.6 is the family of the ranges of the projections on the direct sums of strings
(`Fam F`, the self-adjoint ranges of `Env F`, with the dagger `famDagger F`).

A conjugate pair `(X̄, s : 1 → X X̄, r : 1 → X̄ X)` bends a map `T : X ⟶ X'` to a map `X̄' ⟶ X̄` in two ways: to the
right, by `s_X` and the cap `r_{X'}^*` (`rmate`), and to the left, by `r_X` and the cap `s_{X'}^*` (`lmate`). A
choice of *standard* conjugate pairs (`StandardPairs`) is a class of conjugate pairs containing one for every
object, closed under the nested pairs of tensor products and under passing to the dual, for which the two bendings
agree; for these the bending commutes with the adjoint. `StandardPairsStatement F` says that the family generated
by self-dual wires `P` has such a choice.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

section Bending

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The right bending** of `T : X ⟶ X'` through conjugate pairs: `X̄' ⟶ X̄`, by the cup `s_X` on the right and
the cap `r_{X'}^*` on the left (the right adjoint mate for the exact pairings `(s, r^*)`). -/
def rmate {X X' : C} (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') : P'.dual ⟶ P.dual :=
  (ρ_ P'.dual).inv ≫ P'.dual ◁ P.s ≫ P'.dual ◁ T ▷ P.dual ≫ (α_ _ _ _).inv ≫
    d.adjoint P'.r ▷ P.dual ≫ (λ_ P.dual).hom

/-- **The left bending** of `T : X ⟶ X'` through conjugate pairs: `X̄' ⟶ X̄`, by the cup `r_X` on the left and the
cap `s_{X'}^*` on the right (the left adjoint mate for the exact pairings `(r, s^*)`). -/
def lmate {X X' : C} (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') : P'.dual ⟶ P.dual :=
  (λ_ P'.dual).inv ≫ P.r ▷ P'.dual ≫ (P.dual ◁ T) ▷ P'.dual ≫ (α_ _ _ _).hom ≫
    P.dual ◁ d.adjoint P'.s ≫ (ρ_ P.dual).hom

variable (d) in
/-- **A choice of standard conjugate pairs**: a class `Std` of conjugate pairs with one for every object, containing
the pair of the unit, closed under nested tensor products and under duals, on which the right and the left bending
agree. -/
structure StandardPairs where
  Std : ∀ {X : C}, ConjugatePair d X → Prop
  exists_std : ∀ X : C, ∃ P : ConjugatePair d X, Std P
  unit : Std (ConjugatePair.ofExactPairing (X := 𝟙_ C) (𝟙_ C))
  tensor : ∀ {X Y : C} {P : ConjugatePair d X} {Q : ConjugatePair d Y}, Std P → Std Q → Std (P.tensorPair Q)
  dual : ∀ {X : C} {P : ConjugatePair d X}, Std P → Std P.dualPair
  balanced : ∀ {X X' : C} {P : ConjugatePair d X} {P' : ConjugatePair d X'}, Std P → Std P' →
    ∀ T : X ⟶ X', rmate P P' T = lmate P P' T

end Bending

section Family

variable {L : Type} (F : Alphabet L)

/-- **The formal setting of Section 43**: the ranges of the projections on the direct sums of strings. -/
abbrev Fam := TargetRanges (Env.monoidalDagger F)

/-- The dagger of the formal setting. -/
abbrev famDagger : MonoidalDagger (Fam F) := DaggerKaroubi.monoidalDagger (Env.monoidalDagger F)

variable {F}

/-- The string of a list of wires of the family of maps between strings. -/
def strObj {Γ : Type} (Pc : Γ → Obj F) : List Γ → Obj F
  | [] => 𝟙_ (Obj F)
  | p :: w => Pc p ⊗ strObj Pc w

variable (F) in
/-- **The wires `P` generate the family as to its wires**: every letter is carried isometrically into a string of
the wires `P`, so that it is the range of a projection of the family on that string. -/
def GeneratedBy {Γ : Type} (Pc : Γ → Obj F) : Prop :=
  ∀ l : L, ∃ (w : List Γ) (j : (⟨.letter l⟩ : Obj F) ⟶ strObj Pc w), IsIsometry (Obj.monoidalDagger F) j

variable (F) in
/-- **Standard duals in the formal setting**: if the family is generated, as to its wires, by wires `P` each dual
to itself, then its ranges of projections on direct sums of strings have a choice of standard conjugate pairs. -/
def StandardPairsStatement : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (Pc : Γ → Obj F), (∀ p, ExactPairing (Pc p) (Pc p)) → GeneratedBy F Pc →
    Nonempty (StandardPairs (famDagger F))

end Family

end SymPlGH.Paper.OddMoment
