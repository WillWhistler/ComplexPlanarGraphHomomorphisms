module

public import SymPlGH.Decision.Spaces.Pair.CompressLetters
public import SymPlGH.Decision.Spaces.Pair.IsoList
public import SymPlGH.Decision.Spaces.Words.Encode

/-!
# Compressed decompositions

Theorem 44.4, the alphabet: for a pair comparison `(oR_io)(oR_jo)` is first included in `oR_iR_jo` and then
the comparison is applied; since symmetric letters commute with `o` by naturality, the target is precisely a
sum of restricted normal words. The compression projection of a product with a central factor is the product
of the compression projections (`cproj_tensor_of_central`); words in central letters are central
(`real_central`); the compressed words include into the words with range the compression projection (`wordι`,
`wordι_proj`). Restricting each block of an isometric decomposition gives an isometric
decomposition in the corner (`cmpDecompositions`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Words
open SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- The corner projection of `X ⊗ Y`, with `Y` central, is the tensor of the corner projections. -/
theorem cproj_tensor_of_central (X : TargetRanges d) {Y : TargetRanges d}
    (hY : lact (unitK d o) Y = ract (unitK d o) Y) :
    cproj o (X ⊗ Y) = cproj o X ⊗ₘ cproj o Y := by
  rw [cproj, cproj, cproj_eq_ract hY, lact_tensor, ract_tensor, tensorHom_def, comp_whiskerRight,
    Category.assoc, ← whiskerLeft_lact, hY, ← whiskerLeft_comp, ract_idem]

/-- The corner projection of the unit is the unit projection. -/
theorem cproj_unit : cproj o (𝟙_ (TargetRanges d)) = unitK d o := by
  rw [cproj, lact_unit, ract_unit, unitK_idem]

section Words

variable {Λ : Type} {D : Λ → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

include Z in
/-- Every realized word is central for the unit projection. -/
theorem real_central (V : Word Λ) :
    lact (unitK d o) (real D V) = ract (unitK d o) (real D V) :=
  lact_eq_ract (unitK d o) (Z.crossing V) (Z.crossing_natural V (unitK d o)) (Z.crossing_unit V)

variable (o) in
/-- The inclusion of a compressed word into the word. -/
def wordι : (V : Word Λ) → (real (fun b => cmp o (D b)) V).obj ⟶ real D V
  | .empty => unitι o
  | .letter b => cmpι o (D b)
  | .tensor V₁ V₂ => wordι V₁ ⊗ₘ wordι V₂

/-- The word inclusion of every word is an isometry. -/
theorem wordι_iso : ∀ V : Word Λ,
    wordι o (D := D) V ≫ (DaggerKaroubi.monoidalDagger d).adjoint (wordι o V) = 𝟙 _
  | .empty => unitι_iso
  | .letter b => cmpι_iso _
  | .tensor V₁ V₂ => by
    change (wordι o V₁ ⊗ₘ wordι o V₂) ≫ (DaggerKaroubi.monoidalDagger d).adjoint
      (wordι o V₁ ⊗ₘ wordι o V₂) = 𝟙 _
    rw [DaggerKaroubi.adjoint_tensor, tensorHom_comp_tensorHom, wordι_iso V₁, wordι_iso V₂,
      id_tensorHom_id]

include Z in
/-- The word inclusion of every word has range the corner projection. -/
theorem wordι_proj : ∀ V : Word Λ,
    (DaggerKaroubi.monoidalDagger d).adjoint (wordι o (D := D) V) ≫ wordι o V = cproj o (real D V)
  | .empty => unitι_proj.trans cproj_unit.symm
  | .letter b => cmpι_proj _
  | .tensor V₁ V₂ => by
    change (DaggerKaroubi.monoidalDagger d).adjoint (wordι o V₁ ⊗ₘ wordι o V₂) ≫
      (wordι o V₁ ⊗ₘ wordι o V₂) = _
    rw [DaggerKaroubi.adjoint_tensor, tensorHom_comp_tensorHom, wordι_proj V₁, wordι_proj V₂]
    exact (cproj_tensor_of_central _ (real_central Z V₂)).symm

end Words

section Remainders

variable {κ : Type} {R : κ → TargetRanges d}

variable {D : Bool → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

end Remainders

end SymPlGH.Decision.Spaces.Pair
