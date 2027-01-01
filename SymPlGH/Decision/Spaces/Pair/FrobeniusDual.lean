module

public import SymPlGH.Decision.Spaces.Pair.CompressPair
public import SymPlGH.Decision.Spaces.Pair.Remainders
public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion

/-!
# Self-duality of Frobenius objects in a simple-unit corner

See Section 44 and Lemma 43.6 (the pair criterion asks `P ≅ P^∨` for the
symmetric letters, `selfDual`).

* `inclPair`: a conjugate pair of an object gives a conjugate pair of its range of the identity in the
  self-adjoint ranges (`incl`), with the cups read literally.
* `frobeniusConjugate`: the conjugate pair of a special dagger Frobenius algebra (cup `m^* e`, cap `e^* m`,
  `frobeniusPairing`) on the range of its identity.
* `cornerFrobeniusPairing`: its compression to the corner of a unit projection `o` is an exact pairing of the
  compressed object with itself.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- The unit target range has the identity as projection. -/
theorem incl_unit_p : (𝟙_ (TargetRanges d)).obj.p = 𝟙 _ := rfl

/-- **A conjugate pair carried into the self-adjoint ranges** of the identities. -/
def inclPair {X : C} (P : ConjugatePair d X) :
    ConjugatePair (DaggerKaroubi.monoidalDagger d) (incl d X) where
  dual := incl d P.dual
  s := fullMap incl_unit_p (incl_tensor_p _ _) P.s
  r := fullMap incl_unit_p (incl_tensor_p _ _) P.r
  zig := by
    apply DaggerKaroubi.underlying_injective
    change (𝟙 P.dual ⊗ₘ P.s) ≫ ((𝟙 P.dual ⊗ₘ (𝟙 X ⊗ₘ 𝟙 P.dual)) ≫ (α_ P.dual X P.dual).inv) ≫
        (d.adjoint P.r ⊗ₘ 𝟙 P.dual) =
      ((𝟙 P.dual ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ P.dual).hom) ≫ (𝟙 P.dual ≫ (λ_ P.dual).inv)
    simpa using P.zig
  zag := by
    apply DaggerKaroubi.underlying_injective
    change (P.s ⊗ₘ 𝟙 X) ≫ (((𝟙 X ⊗ₘ 𝟙 P.dual) ⊗ₘ 𝟙 X) ≫ (α_ X P.dual X).hom) ≫ (𝟙 X ⊗ₘ d.adjoint P.r) =
      ((𝟙 (𝟙_ C) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom) ≫ (𝟙 X ≫ (ρ_ X).inv)
    simpa using P.zag

/-- The conjugate pair of a special dagger Frobenius algebra on the range of its identity, with dual the
same range. -/
def frobeniusConjugate (A : FrobeniusAlgebra d) :
    ConjugatePair (DaggerKaroubi.monoidalDagger d) (incl d A.obj) :=
  letI := frobeniusPairing A
  inclPair (ConjugatePair.ofExactPairing (d := d) (X := A.obj) A.obj)

attribute [local instance] Corner.monoidal

variable {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)]

/-- **A Frobenius object is self-dual in the corner** (Section 44): the compressed conjugate pair of
`frobeniusConjugate`. -/
@[instance_reducible]
def cornerFrobeniusPairing (A : FrobeniusAlgebra d) :
    ExactPairing (cmp o (incl d A.obj)) (cmp o (incl d A.obj)) :=
  (cmpPair o (frobeniusConjugate A)).exactPairing

end SymPlGH.Decision.Spaces.Pair
