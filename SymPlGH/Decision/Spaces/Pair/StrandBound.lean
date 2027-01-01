module

public import SymPlGH.Decision.Spaces.Pair.StrandRange
public import SymPlGH.Decision.Compile.Bal.CornerShape

/-!
# The realized size of the detector range of the strand

See Sections 44 and 43 (`Z_P = F(Z)`
with `Z ⊂ A A`). A realized isometry bounds sizes (`card_le_of_isometry`). The compression of an
isometry from a range into a product of two ranges, the second acted on equally from both sides by
`o`, is an isometry of the corner (`cmp₁₂_isometry`). Hence the compressed detector range of the strand,
included isometrically onto the grade-zero pairs, has realized size at most the square of the realized
size of the compressed strand (`strand_letter_card_le`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile.Bal

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

section Size

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **A realized isometry bounds sizes.** -/
theorem card_le_of_isometry {Z Y : C} (j : Z ⟶ Y) (hj : j ≫ d.adjoint j = 𝟙 Z) :
    Fintype.card (G.obj Z).bim.ι ≤ Fintype.card (G.obj Y).bim.ι := by
  refine card_le_of_mul_eq_one (mat (G.map (d.adjoint j))) (mat (G.map j)) ?_
  rw [← mat_comp, ← G.map_comp, hj, G.map_id, mat_id]

/-- **An isometry into a product bounds the size by the product of the sizes.** -/
theorem card_le_of_isometry_tensor {Z Y W : C} (j : Z ⟶ Y ⊗ W) (hj : j ≫ d.adjoint j = 𝟙 Z) :
    Fintype.card (G.obj Z).bim.ι ≤ Fintype.card (G.obj Y).bim.ι * Fintype.card (G.obj W).bim.ι := by
  refine (card_le_of_isometry G j hj).trans ?_
  rw [← card_eq_of_iso (G.μ Y W)]
  exact card_tensor_le _ _

end Size

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

variable (o) in
/-- The compression of a map from a range into a product of two ranges. -/
def cmp₁₂ {X Y W : TargetRanges d} (f : X ⟶ Y ⊗ W) : cmp o X ⟶ cmp o Y ⊗ cmp o W :=
  ObjectProperty.homMk (cmpι o X ≫ f ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y ⊗ₘ cmpι o W))

/-- **The compression of an isometry into a product is an isometry** when `o` acts equally on both
sides of the second factor. -/
theorem cmp₁₂_isometry {X Y W : TargetRanges d} {f : X ⟶ Y ⊗ W}
    (hW : lact (unitK d o) W = ract (unitK d o) W)
    (hf : f ≫ (DaggerKaroubi.monoidalDagger d).adjoint f = 𝟙 X) :
    cmp₁₂ o f ≫ (Corner.dagger (d := d) (o := o)).adjoint (cmp₁₂ o f) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  change (cmpι o X ≫ f ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y ⊗ₘ cmpι o W)) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint
      (cmpι o X ≫ f ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y ⊗ₘ cmpι o W)) = 𝟙 _
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_adjoint]
  simp only [Category.assoc]
  rw [← Category.assoc ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y ⊗ₘ cmpι o W)),
    cmpι_tensor_proj Y hW, ← Category.assoc f, ← cproj_natural, Category.assoc, ← Category.assoc (cmpι o X) (cproj o X),
    cmpι_cproj, ← Category.assoc f, hf, Category.id_comp, cmpι_iso]

end Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}

/-- **The compressed detector range of the strand is at most the square of the compressed strand**
in any realization of the corner (Section 44). -/
theorem strand_letter_card_le (R : DetectorRanges Xs gens)
    {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)}
    [Fact (UnitProj (tcDagger Xs gens) o)]
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor (Corner.dagger (d := tcDagger Xs gens) (o := o)) F)
    {P : TargetRanges (tcDagger Xs gens)} {x₀ : Ξ} (ι : R.letter x₀ ⟶ P ⊗ P)
    (iso : ι ≫ (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)).adjoint ι = 𝟙 _)
    (hP : lact (unitK (tcDagger Xs gens) o) P = ract (unitK (tcDagger Xs gens) o) P) {p : ℕ}
    (hp : Fintype.card (G.obj (cmp o P)).bim.ι ≤ p) :
    Fintype.card (G.obj (cmp o (R.letter x₀))).bim.ι ≤ p * p :=
  (card_le_of_isometry_tensor G (cmp₁₂ o ι) (cmp₁₂_isometry hP iso)).trans (Nat.mul_le_mul hp hp)

end SymPlGH.Decision.Spaces.Pair
