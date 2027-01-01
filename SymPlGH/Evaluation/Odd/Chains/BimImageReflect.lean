module

public import SymPlGH.Evaluation.Odd.Chains.MonoidalReflect
public import SymPlGH.Evaluation.Odd.Chains.BimImage

/-!
# Structures of the bimodules read in the image category (Lemma 15.16)

See Lemma 15.16 (the opened objects `W = F(V)`, `N = F(A_L)`, `calA = F(D_L)` are
bimodules over the reference, and a product `XY` of opened objects is `X ⊗_K Y`) and Section 43.
The forgetful functor of the image category `BimImage G` to the bimodules over the reference is
full, faithful and strong monoidal with the unitary tensorators of `G`, and it preserves adjoints
(`BimImage.dagger_embedding`). So a special dagger Frobenius algebra or a unitary passage of
bimodules on the images of objects of `BimImage G` is one of `BimImage G`
(`BimImage.ofBimFrobenius`, `BimImage.ofBimPassage`, with their product and unit squares).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Spaces.Pair
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {d : MonoidalDagger C} {F : RefFrobenius K}

namespace BimImage

variable (G : BimFunctor d F)

/-- `forget G` is a full functor. -/
instance forget_full : (forget G).Full where
  map_surjective f := ⟨f, rfl⟩

/-- `forget G` is a monoidal functor. -/
instance forget_monoidal : (forget G).Monoidal :=
  Monoidal.fromInducedMonoidal (forget G) (inducing G)

/-- The tensorator of the forgetful functor from the image category is the tensorator of the
    realization. -/
theorem forget_μ (X Y : BimImage G) : μ (forget G) X Y = (G.μ X.obj Y.obj).hom := rfl

/-- The inverse tensorator of the forgetful functor is the inverse tensorator of the realization. -/
theorem forget_δ (X Y : BimImage G) : δ (forget G) X Y = (G.μ X.obj Y.obj).inv := rfl

/-- The unit comparison of the forgetful functor is that of the realization. -/
theorem forget_ε : ε (forget G) = G.ε.hom := rfl

/-- The inverse unit comparison of the forgetful functor is that of the realization. -/
theorem forget_η : η (forget G) = G.ε.inv := rfl

/-- **The image category embeds in the bimodules** as a full monoidal dagger subcategory. -/
theorem dagger_embedding : DaggerEmbedding (dagger G) (BimCat.bimMonoidalDagger (F := F)) (forget G) where
  map_adjoint _ := rfl
  adjoint_μ X Y := by
    rw [forget_μ, forget_δ]
    exact G.μ_unitary X.obj Y.obj
  adjoint_ε := G.ε_unitary

variable {G}

end BimImage

end SymPlGH.Evaluation.Odd.Chains
