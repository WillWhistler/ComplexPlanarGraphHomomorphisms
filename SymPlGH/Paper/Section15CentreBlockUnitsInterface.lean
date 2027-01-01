module

public import SymPlGH.Paper.Section15CentreCutCopiesAt

/-!
# The block units of the vacuum from the copies of the centre: the statements

At a cut with a vacuum `W` (product `k (e ⊗ e) μ e`, unit `k' η`, `k k' = 1`) and states `c_i` of the host, the
candidate block units of the vacuum are `p_i = k⁻¹ c_i`, so that `k p_i = c_i` (the state `posState` of the block
unit). The facts of the block units that are not read off the copies directly:

* `CopyUnitsAdj`: the left multiplications `Q_i` of the vacuum by the `p_i` are self-adjoint;
* `CopyUnitsNorm`: `p_i η_B^* = d_B`;
* `CopyUnitsCentre`: the centre projection is `Z = Σ_i d_B⁻¹ p_i^* p_i`;
* `CopyUnitsZQ`, `CopyUnitsQZQ`: `Q_i Z = Z Q_i` and `Q_i Z Q_i = d_B⁻¹ (η_B Q_i)^* (η_B Q_i)`.

At the cut of a cell refined by the numbered centre (`RNatCell.centreCut`), with its copies, these are
`RNatCell.CentreCutAdj`, `RNatCell.CentreCutNorm`, `RNatCell.CentreCutCentre`, `RNatCell.CentreCutZQ`,
`RNatCell.CentreCutQZQ`.

Paper: Lemma 15.17(b), Section 15.12, Step 4 and (5a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

section Abstract

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}
  {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr) {ι : Type} [Fintype ι]
  (c : ι → (𝟙_ C ⟶ K.hostObj))

/-- The candidate block unit `p_i = k⁻¹ c_i` of the vacuum. -/
def copyUnit (i : ι) : 𝟙_ C ⟶ K.hostObj := ((W.k : ℂ))⁻¹ • c i

/-- The left multiplications of the vacuum by the candidate block units are self-adjoint. -/
def CopyUnitsAdj : Prop :=
  ∀ i, D.adjoint (stateLMul W.V.mul (copyUnit W c i)) = stateLMul W.V.mul (copyUnit W c i)

/-- The candidate block units have the norm `d_B` against the unit of the vacuum: `p_i η_B^* = d_B`. -/
def CopyUnitsNorm : Prop :=
  ∀ i, copyUnit W c i ≫ D.adjoint W.V.unit = (W.V.dB : ℂ) • 𝟙 (𝟙_ C)

/-- The centre projection of the vacuum is `Σ_i d_B⁻¹ p_i^* p_i`. -/
def CopyUnitsCentre : Prop :=
  sepMorW D W.V.mul W.V.unit W.V.self = ∑ i, ((W.V.dB : ℂ))⁻¹ • (D.adjoint (copyUnit W c i) ≫ copyUnit W c i)

/-- The cuts by the candidate block units commute with the centre projection: `Q_i Z = Z Q_i`. -/
def CopyUnitsZQ : Prop :=
  ∀ i, stateLMul W.V.mul (copyUnit W c i) ≫ sepMorW D W.V.mul W.V.unit W.V.self =
    sepMorW D W.V.mul W.V.unit W.V.self ≫ stateLMul W.V.mul (copyUnit W c i)

/-- The centre projection cut by a candidate block unit: `Q_i Z Q_i = d_B⁻¹ (η_B Q_i)^* (η_B Q_i)`. -/
def CopyUnitsQZQ : Prop :=
  ∀ i, stateLMul W.V.mul (copyUnit W c i) ≫ sepMorW D W.V.mul W.V.unit W.V.self ≫
      stateLMul W.V.mul (copyUnit W c i) =
    ((W.V.dB : ℂ))⁻¹ • (D.adjoint (W.V.unit ≫ stateLMul W.V.mul (copyUnit W c i)) ≫ W.V.unit ≫
      stateLMul W.V.mul (copyUnit W c i))

end Abstract

namespace RNatCell

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

/-- **The cut of the cell refined by the numbered centre**, with the summand states as its copies. -/
abbrev centreCut : CentreRefinedCut Yc.jFineCut.R :=
  (FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
    ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
    (FineCut.summandBalanced Yc.jFineCut)

/-- At the refined cut of the cell: the cuts by the block units `k⁻¹ c_i` are self-adjoint. -/
abbrev CentreCutAdj : Prop := CopyUnitsAdj (centreCut Yc).W (centreCut Yc).copy

/-- At the refined cut of the cell: `p_i η_B^* = d_B` for `p_i = k⁻¹ c_i`. -/
abbrev CentreCutNorm : Prop := CopyUnitsNorm (centreCut Yc).W (centreCut Yc).copy

/-- At the refined cut of the cell: `Z = Σ_i d_B⁻¹ p_i^* p_i`. -/
abbrev CentreCutCentre : Prop := CopyUnitsCentre (centreCut Yc).W (centreCut Yc).copy

/-- At the refined cut of the cell: `Q_i Z = Z Q_i`. -/
abbrev CentreCutZQ : Prop := CopyUnitsZQ (centreCut Yc).W (centreCut Yc).copy

/-- At the refined cut of the cell: `Q_i Z Q_i = d_B⁻¹ (η_B Q_i)^* (η_B Q_i)`. -/
abbrev CentreCutQZQ : Prop := CopyUnitsQZQ (centreCut Yc).W (centreCut Yc).copy

end RNatCell

end SymPlGH.Paper.Section15
