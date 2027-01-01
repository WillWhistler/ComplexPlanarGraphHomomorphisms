module

public import SymPlGH.Decision.Spaces.Pair.BimFunctorComp
public import SymPlGH.Evaluation.Odd.Detectors.PassNatural
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso

@[expose] public section

attribute [local simp] Function.swap

/-!
# Passages in a realization by bimodules (Section 44)

See Section 44. A unitary
monoidal functor `G` into the bimodules carries a unitary passage of an object through another to a unitary passage of
the realized objects, through the tensorators (`BimFunctor.realizePassage`), and a map natural for two passages to a
map natural for the realized passages (`BimFunctor.realizePassage_natural`). The passages of a detector are an instance
(`BimFunctor.realizedPassage`, `BimFunctor.realizedPassage_natural`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair.BimFunctor

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The realized passage** (Theorems 44.4 and 43.9): the realization of a unitary passage of `Xo` through `Y` between
the tensorators, a unitary passage of the realized `Xo` through the realized `Y`. -/
def realizePassage {Xo Y : C} (p : SymPlGH.Evaluation.Odd.Structure.Passage d Xo Y) :
    SymPlGH.Evaluation.Odd.Structure.Passage BimCat.bimMonoidalDagger (G.obj Xo) (G.obj Y) where
  map := (G.μ Xo Y).hom ≫ G.map p.map ≫ (G.μ Y Xo).inv
  unitary_left := by
    change ((G.μ Xo Y).hom ≫ G.map p.map ≫ (G.μ Y Xo).inv) ≫
      adj ((G.μ Xo Y).hom ≫ G.map p.map ≫ (G.μ Y Xo).inv) = 𝟙 _
    have e : adj (G.μ Y Xo).inv = (G.μ Y Xo).hom := by rw [← G.μ_unitary, adj_adj_host]
    rw [adj_comp_bim', adj_comp_bim', e, G.μ_unitary, ← G.map_adjoint]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have h2 : G.map p.map ≫ G.map (d.adjoint p.map) = 𝟙 _ := by
      rw [← G.map_comp, p.unitary_left, G.map_id]
    rw [reassoc_of% h2, Iso.hom_inv_id]
  unitary_right := by
    change adj ((G.μ Xo Y).hom ≫ G.map p.map ≫ (G.μ Y Xo).inv) ≫
      ((G.μ Xo Y).hom ≫ G.map p.map ≫ (G.μ Y Xo).inv) = 𝟙 _
    have e : adj (G.μ Y Xo).inv = (G.μ Y Xo).hom := by rw [← G.μ_unitary, adj_adj_host]
    rw [adj_comp_bim', adj_comp_bim', e, G.μ_unitary, ← G.map_adjoint]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have h2 : G.map (d.adjoint p.map) ≫ G.map p.map = 𝟙 _ := by
      rw [← G.map_comp, p.unitary_right, G.map_id]
    rw [reassoc_of% h2, Iso.hom_inv_id]

/-- **A map natural for two passages is natural for the realized passages** (Section 44 through the realization):
`(1 ⊗ G f) r'_{GY'} = r_{GY} (G f ⊗ 1)`. -/
theorem realizePassage_natural {Xo Y Y' : C} {p : SymPlGH.Evaluation.Odd.Structure.Passage d Xo Y}
    {p' : SymPlGH.Evaluation.Odd.Structure.Passage d Xo Y'} {f : Y ⟶ Y'}
    (hf : SymPlGH.Evaluation.Odd.Detectors.PassNatural p p' f) :
    SymPlGH.Evaluation.Odd.Detectors.PassNatural (G.realizePassage p) (G.realizePassage p') (G.map f) := by
  unfold SymPlGH.Evaluation.Odd.Detectors.PassNatural at *
  change G.obj Xo ◁ G.map f ≫ (G.μ Xo Y').hom ≫ G.map p'.map ≫ (G.μ Y' Xo).inv =
    ((G.μ Xo Y).hom ≫ G.map p.map ≫ (G.μ Y Xo).inv) ≫ G.map f ▷ G.obj Xo
  have h2 : G.map (Xo ◁ f) ≫ G.map p'.map = G.map p.map ≫ G.map (f ▷ Xo) := by
    rw [← G.map_comp, ← G.map_comp, hf]
  rw [G.map_whiskerLeft', G.map_whiskerRight'] at h2
  have h3 := congrArg (fun t => (G.μ Xo Y).hom ≫ t ≫ (G.μ Y' Xo).inv) h2
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h3

end SymPlGH.Decision.Spaces.Pair.BimFunctor
