module

public import SymPlGH.Decision.Spaces.Pair.BimCorner
public import SymPlGH.Decision.Spaces.Pair.NaturalComponent
public import SymPlGH.Evaluation.Odd.Chains.BimUnitEnd

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realization of a simple-unit corner of the odd component

See Section 43. A self-adjoint idempotent `o` of the unit of a
category realized in the bimodules over a star algebra `A` of matrices is realized as left
multiplication by a central self-adjoint idempotent `z` of `A` (`BimCat.exists_central_projection`);
orthonormal coordinates `V` of `z` (`exists_cornerData`) give the link (`exists_cornerLink`). The
corner of `o` is then realized over the corner of the reference, and strictified into the balanced
word category of that corner (`exists_corner_wordFunctor`). For the component `Tc` of the natural
category of the odd branch, realized by its inclusion into the bimodules, this needs no hypothesis
beyond the datum (`odd_corner_wordFunctor`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine

universe u v

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  {F : RefFrobenius A}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The link of a unit projection with a central projection of the reference.** -/
theorem exists_cornerLink (G : BimFunctor d F) (o : 𝟙_ C ⟶ 𝟙_ C) [ho : Fact (UnitProj d o)] :
    ∃ (r : ℕ) (V : Matrix X (Fin r) ℂ) (_ : CornerData A V) (hp : V * Vᴴ ∈ A),
      CornerLink G o hp := by
  have idem : (G.ε.hom ≫ G.map o ≫ G.ε.inv) ≫ (G.ε.hom ≫ G.map o ≫ G.ε.inv) =
      G.ε.hom ≫ G.map o ≫ G.ε.inv := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (G.map o), ← G.map_comp, ho.out.idem]
  have sa : adj (G.ε.hom ≫ G.map o ≫ G.ε.inv) = G.ε.hom ≫ G.map o ≫ G.ε.inv := by
    rw [BimWordRealization.adj_comp, BimWordRealization.adj_comp, ← G.map_adjoint, ho.out.sa,
      show adj G.ε.inv = G.ε.hom by rw [← G.ε_unitary, BimWordRealization.adj_adj], G.ε_unitary,
      Category.assoc]
  obtain ⟨z, hz, hzs, hzz, hzc⟩ := exists_central_projection F _ idem sa
  obtain ⟨r, V, hV, h_vv⟩ := exists_cornerData (A := A) (p := (z : Matrix X X ℂ))
    (congrArg Subtype.val hzz) (by rw [← star_eq_conjTranspose]; exact congrArg Subtype.val hzs)
    (fun T hT => congrArg Subtype.val (hzc ⟨T, hT⟩))
  have hp : V * Vᴴ ∈ A := by rw [h_vv]; exact z.2
  refine ⟨r, V, hV, hp, ⟨?_⟩⟩
  rw [hz]
  congr 1
  exact Subtype.ext h_vv.symm

end General

/-- **The component of the odd branch realized in the bimodules**: its inclusion. -/
def tcBim {Ξ : Type} (Xs : Ξ → DetectorPassage (bimMonoidalDagger (F := F)))
    (gens : Set (NaturalCat Xs)) : BimFunctor (tcDagger Xs gens) F :=
  ((bimId F).toNatural Xs).restrictFull (tcObj Xs gens)

end SymPlGH.Decision.Spaces.Pair
