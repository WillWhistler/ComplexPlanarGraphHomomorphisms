module

public import SymPlGH.Evaluation.Odd.Structure.CentralRangeFrobenius
public import SymPlGH.Decision.Spaces.Pair.CompressCentral

/-!
# A range Frobenius algebra on a word compressed to a corner (Lemmas 15.16 and 43.6)

Lemma 15.16 (the super fibre functor on every simple component of the endomorphisms of the
unit), Lemma 43.6.

For central letters `Z` of the self-adjoint ranges and a unit projection `o`, the compression `cmpW o` of maps between
words respects composition, the whiskerings, the associator, the unitors and the adjoint (`cmpW_adjoint`,
`cmpW_tensorHom`). So a range Frobenius algebra on the realization of a word compresses to a range Frobenius algebra of
the corner on the compressed word (`RangeFrobenius.compress`), and when its projection, product and unit are central
its compression has central structure maps for the compressed letters (`isCentral_cmpW`), giving a Frobenius algebra of
the self-adjoint ranges of the compressed central words (`RangeFrobenius.cornerAlgebra`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
  SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]
  {Λ : Type} {D : Λ → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

/-- **Compression respects the adjoint.** -/
theorem cmpW_adjoint {U W : Word Λ} (f : real D U ⟶ real D W) :
    (Corner.dagger (d := d) (o := o)).adjoint (cmpW o f) = cmpW o ((DaggerKaroubi.monoidalDagger d).adjoint f) := by
  apply ObjectProperty.hom_ext
  change (DaggerKaroubi.monoidalDagger d).adjoint (cmpW o f).hom = (cmpW o _).hom
  rw [cmpW_hom, cmpW_hom, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint, Category.assoc]

include Z in
/-- **Compression respects the tensor product of maps.** -/
theorem cmpW_tensorHom {U U' W W' : Word Λ} (f : real D U ⟶ real D W) (g : real D U' ⟶ real D W') :
    cmpW o (U := .tensor U U') (W := .tensor W W') (f ⊗ₘ g) = cmpW o f ⊗ₘ cmpW o g := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  rw [cmpW_comp Z (U := .tensor U U') (V := .tensor W U') (W := .tensor W W') (f ▷ real D U') (real D W ◁ g),
    cmpW_whiskerRight, cmpW_whiskerLeft]

namespace RangeFrobenius

variable {W : Word Λ} (B : RangeFrobenius (DaggerKaroubi.monoidalDagger d) (real D W))

/-- **A range Frobenius algebra on a word compressed to the corner.** -/
def compress : RangeFrobenius (Corner.dagger (d := d) (o := o)) (real (fun b => cmp o (D b)) W) where
  e := cmpW o B.e
  e_idem := by rw [← cmpW_comp Z, B.e_idem]
  e_adj := by rw [cmpW_adjoint, B.e_adj]
  mul := cmpW o (U := .tensor W W) B.mul
  mul_supp := by
    rw [← cmpW_tensorHom Z (U := W) (U' := W) (W := W) (W' := W), ← cmpW_comp Z, ← cmpW_comp Z, B.mul_supp]
  unit := cmpW o (U := .empty) B.unit
  unit_supp := by rw [← cmpW_comp Z, B.unit_supp]
  mul_assoc := by
    rw [← cmpW_whiskerRight, ← cmpW_comp Z, ← cmpW_whiskerLeft, ← cmpW_comp Z, ← cmpW_associator,
      ← cmpW_comp Z, B.mul_assoc]
  unit_mul := by
    rw [← cmpW_leftUnitor_inv Z, ← cmpW_whiskerRight, ← cmpW_comp Z, ← cmpW_comp Z, B.unit_mul]
  mul_unit := by
    rw [← cmpW_rightUnitor_inv, ← cmpW_whiskerLeft, ← cmpW_comp Z, ← cmpW_comp Z, B.mul_unit]
  special := by rw [cmpW_adjoint (U := .tensor W W) (W := W) B.mul, ← cmpW_comp Z, B.special]
  frobenius := by
    rw [cmpW_adjoint (U := .tensor W W) (W := W) B.mul, ← cmpW_whiskerLeft, ← cmpW_associator_inv,
      ← cmpW_whiskerRight, ← cmpW_comp Z,
      ← cmpW_comp Z, ← cmpW_comp Z, B.frobenius]

/-- The multiplication of the compressed range algebra is the compression of the multiplication. -/
theorem compress_mul : (B.compress (o := o) Z).mul = cmpW o (U := .tensor W W) B.mul := rfl

/-- The unit of the compressed range algebra is the compression of the unit. -/
theorem compress_unit : (B.compress (o := o) Z).unit = cmpW o (U := .empty) B.unit := rfl

variable (o) in
/-- **The algebra of a compressed range on a word** in the self-adjoint ranges of the compressed central words, when
the projection, the product and the unit are central. -/
def cornerAlgebra (he : IsCentral Z B.e) (hm : IsCentral Z (U := .tensor W W) (W := W) B.mul)
    (hu : IsCentral Z (U := .empty) (W := W) B.unit) :
    FrobeniusAlgebra (DaggerKaroubi.monoidalDagger (centralDagger (cmpLetters o Z))) :=
  (B.compress (o := o) Z).centralAlgebra (cmpLetters o Z) (isCentral_cmpW Z he) (isCentral_cmpW Z hm)
    (isCentral_cmpW Z hu)

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
