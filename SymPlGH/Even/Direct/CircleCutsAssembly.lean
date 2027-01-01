module

public import SymPlGH.Even.Direct.CircleCutsTag3Route
public import SymPlGH.Even.Direct.CircleCutsTag0
public import SymPlGH.Even.Direct.Replay.ReplayPolynomial

/-!
# The circle cuts of the replay at the route, from the circle halves of the five tags

Lemmas 14.23, 14.34 and 14.37.

A core that adds at most `B x` circle cuts adds at most `B' x` for every larger `B'` (`RouteCircleHalf.mono`). The cores
of tags 0 and 1 add none (`routeCircleHalf_tag0`, `routeCircleHalf_tag1`) and the core of tag 3 at most
`tag3CircleBound` (`routeCircleHalf_tag3`), a bound polynomial in the size of the input, since the measure of the input,
the length of the schedule and the measure of the seed are (`polynomiallyBounded_inputMeasure`,
`polynomiallyBounded_traceLength`, `polynomiallyBounded_seed`). So when the cores of tags 2 and 4 add at most
polynomially many circle cuts and the seed has polynomially many, the circle cuts of the replay at the route are
polynomially many (`routeCircleCutsPolynomial_halves`).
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

/-- **The measure of the input is polynomial** in its size: its size and the darts of its live map. -/
theorem polynomiallyBounded_inputMeasure {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} (shoreBit : Input D → ℕ → Bool) :
    PolynomiallyBoundedBy (inputMeasure shoreBit) (InputBits D).size :=
  (polynomiallyBoundedBy_refl _).add (polynomiallyBounded_inputDarts shoreBit)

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

/-- **A circle half for a bound is a circle half for every larger bound.** -/
theorem RouteCircleHalf.mono {Λ c : ℕ} {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    {B B' : Input D → ℕ} {t : Fin 5} (h : RouteCircleHalf X Λ c design B t) (hle : ∀ x, B x ≤ B' x) :
    RouteCircleHalf X Λ c design B' t :=
  fun x clock active cut tag s good den => (h x clock active cut tag s good den).trans (Nat.add_le_add_left (hle x) _)

end SymPlGH.Record.Direct
