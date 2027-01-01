module

public import SymPlGH.Evaluation.Odd.Chains.BimEnd
public import SymPlGH.Evaluation.Odd.Chains.ChainR

/-!
# The wire of the chains in the bimodule category (Section 44)

Lemmas 15.16 and 13.19 (`W := F(V)` and its genuine dual `Wᵛ := F(Vᵛ)`; the seed `v : K → W` is the opening of
the state `U w / |U w|` of `V`, an isometry of
`K`-bimodules). For a bimodule `W` over the reference and an isometric seed `v : K → W`,
`BimCat.wireDataOf W v` is the wire of the chains: the genuine dual `Wᵛ`, the cup `ev^*` and the cap
`coev^*` with their two snakes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory EndAlgebra.FrobeniusProbe

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

/-- **The wire of the chains** over a bimodule `W` with an isometric seed (Lemma 15.16). -/
def wireDataOf (W : BimCat F) (seed : 𝟙_ (BimCat F) ⟶ W)
    (seed_iso : seed ≫ bimMonoidalDagger.adjoint seed = 𝟙 (𝟙_ (BimCat F))) :
    WireData (bimMonoidalDagger (F := F)) where
  W := W
  Wd := dualObj W
  cup := bimMonoidalDagger.adjoint W.dualEv
  cap := bimMonoidalDagger.adjoint W.dualCoev
  snake_W := W.dual_snake_cup
  snake_Wd := W.dual_snake_cupD
  seed := seed
  seed_iso := seed_iso

end BimCat

end SymPlGH.Evaluation.Odd.Chains
