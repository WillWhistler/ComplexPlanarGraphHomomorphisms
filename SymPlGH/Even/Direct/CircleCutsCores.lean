module

public import SymPlGH.Even.Direct.CircleCutsPetals
public import SymPlGH.Even.Direct.CircleCutsAssembly

/-!
# The circle cuts of the replay at the route, from the cores of the five tags

Lemmas 14.23, 14.34 and 14.37.

The cores of tags 0, 1 and 2 add no circle cut, the core of tag 3 adds at most `tag3CircleBound` and the core of tag 4
at most `tag4CircleBound` (`routeCircleHalf_tag0`, `routeCircleHalf_tag1`, `routeCircleHalf_tag2`,
`routeCircleHalf_tag3`, `routeCircleHalf_tag4`), bounds polynomial in the size of the input. So when the seed has
polynomially many circle cuts, the circle cuts of the replay at the route are polynomially many
(`routeCircleCutsPolynomial_cores`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner
open scoped NumberField BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record.Direct
