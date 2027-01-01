module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Words
public import SymPlGH.Decision.Spaces.Pair.EnvelopeRealization

/-!
# The realization of the words over an alphabet and of their ambient (Section 44)

Section 44 (sums and ranges are formal; a target is closed under
sums and orthogonal ranges of its projections).

A realization `G` of the opened category in the bimodules over a reference realizes the words over an alphabet read in
the opened category (`aWordsRealization`): a word goes to the realization of its reading and a map to its realization.
The tensor product of two words is read as the tensor product of their readings, so the tensorators and the unit
comparison are those of `G`, and the reading is a strict monoidal functor. The ambient, the finite orthogonal sums of
words, is realized by the orthogonal sums of bimodules (`aAmbientRealization`, through `BimFunctor.envelope`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}

/-- **The realization of the words over an alphabet** by a realization of the opened category: a word goes to the
realization of its reading, with the tensorators and the unit comparison of the realization. -/
def aWordsRealization (G : BimFunctor d F) (f : L → C) : BimFunctor (AWords.dagger d f) F where
  obj X := G.obj (aread f X)
  map :=
    { toFun := fun g => G.map g.hom
      map_add' := fun g h => map_add G.map g.hom h.hom
      map_smul' := fun c g => map_smul G.map c g.hom }
  injective h := InducedCategory.hom_ext (G.injective h)
  map_id X := G.map_id (aread f X)
  map_comp g h := G.map_comp g.hom h.hom
  map_adjoint g := G.map_adjoint g.hom
  μ X Y := G.μ (aread f X) (aread f Y)
  μ_unitary X Y := G.μ_unitary (aread f X) (aread f Y)
  ε := G.ε
  ε_unitary := G.ε_unitary
  map_tensor g h := G.map_tensor g.hom h.hom
  map_associator X Y Z := G.map_associator (aread f X) (aread f Y) (aread f Z)
  map_leftUnitor X := G.map_leftUnitor (aread f X)
  map_rightUnitor X := G.map_rightUnitor (aread f X)

/-- **The realization of the ambient** (Section 44): the finite orthogonal sums of words by the orthogonal sums of the
realizations of their summands. -/
def aAmbientRealization (G : BimFunctor d F) (f : L → C) : BimFunctor (aAmbientDagger d f) F :=
  (aWordsRealization G f).envelope

end SymPlGH.Evaluation.Odd.Detectors.Alpha
