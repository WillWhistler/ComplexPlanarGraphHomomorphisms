module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartCup
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartPinStar
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The two `*`-laws of the chart of the host letters on the wire twin, as maps of words (Lemma 15.17)

See Section 15.

The intertwinings of the chart `φ` of the host letters on the pad (`jHostPad_cup_intertwine`,
`jHostPad_cup_intertwine_mirror`) lift to the words over the alphabet of the cell: with the nested cup `Ω` of `W Wᵛ`
and the cup `ĉ = η_C μ_C†` of the host letters,

* `jHostChartL_cup`, `jHostChartL_cup_mirror`: on the probe letters, `Ω (W Wᵛ ◁ χ†) = ĉ (χ ▷ C)` and
  `Ω (χ† ▷ W Wᵛ) = ĉ (C ◁ χ)`;
* `jHostChartW_cup`, `jHostChartW_cup_mirror`: on the wire twin `X` of the probes, read through the realization `ι` of
  the probes, with the cup `ĉ (ι ⊗ ι)` of `X` (`cup_intertwine_conj`, `cup_intertwine_conj_mirror`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

section Conj

universe u v

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] (d : MonoidalDagger 𝒞)

/-- **A cup intertwining read through an isometry of the source**: from `Ω (A ◁ χ_L†) = c (χ_L ▷ P)` with
`χ_L = ι χ` and `χ = ι† χ_L`, `Ω (A ◁ χ†) = c (ι ⊗ ι) (χ ▷ X)`. -/
theorem cup_intertwine_conj {A P X : 𝒞} (Ω : 𝟙_ 𝒞 ⟶ A ⊗ A) (c : 𝟙_ 𝒞 ⟶ P ⊗ P) (χL : P ⟶ A) (χ : X ⟶ A)
    (ι : P ⟶ X) (hL : χL = ι ≫ χ) (hχ : χ = d.adjoint ι ≫ χL) (h : Ω ≫ (A ◁ d.adjoint χL) = c ≫ (χL ▷ P)) :
    Ω ≫ (A ◁ d.adjoint χ) = (c ≫ (ι ⊗ₘ ι)) ≫ (χ ▷ X) := by
  have e1 : d.adjoint χ = d.adjoint χL ≫ ι := by rw [hχ, d.adjoint_comp, d.adjoint_adjoint]
  calc Ω ≫ (A ◁ d.adjoint χ) = (Ω ≫ (A ◁ d.adjoint χL)) ≫ (A ◁ ι) := by
        rw [e1, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = c ≫ (P ◁ ι) ≫ (χL ▷ X) := by rw [h, Category.assoc, ← MonoidalCategory.whisker_exchange]
    _ = (c ≫ (ι ⊗ₘ ι)) ≫ (χ ▷ X) := by
        rw [hL, MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_def']
        simp only [Category.assoc]

/-- **The mirror cup intertwining read through an isometry of the source**: from
`Ω (χ_L† ▷ A) = c (P ◁ χ_L)`, `Ω (χ† ▷ A) = c (ι ⊗ ι) (X ◁ χ)`. -/
theorem cup_intertwine_conj_mirror {A P X : 𝒞} (Ω : 𝟙_ 𝒞 ⟶ A ⊗ A) (c : 𝟙_ 𝒞 ⟶ P ⊗ P) (χL : P ⟶ A)
    (χ : X ⟶ A) (ι : P ⟶ X) (hL : χL = ι ≫ χ) (hχ : χ = d.adjoint ι ≫ χL)
    (h : Ω ≫ (d.adjoint χL ▷ A) = c ≫ (P ◁ χL)) :
    Ω ≫ (d.adjoint χ ▷ A) = (c ≫ (ι ⊗ₘ ι)) ≫ (X ◁ χ) := by
  have e1 : d.adjoint χ = d.adjoint χL ≫ ι := by rw [hχ, d.adjoint_comp, d.adjoint_adjoint]
  calc Ω ≫ (d.adjoint χ ▷ A) = (Ω ≫ (d.adjoint χL ▷ A)) ≫ (ι ▷ A) := by
        rw [e1, MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = c ≫ (ι ▷ P) ≫ (X ◁ χL) := by rw [h, Category.assoc, MonoidalCategory.whisker_exchange]
    _ = (c ≫ (ι ⊗ₘ ι)) ≫ (X ◁ χ) := by
        rw [hL, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]

end Conj

open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2
  Notation.YB Notation.CBaseY Notation.posY Notation.EDagY Notation.URealY_2 Notation.LiftsY_2 Notation.FixY_2
  Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2 Notation.sY Notation.dB Notation.AWY Notation.CrossEY
  Notation.MuCY Notation.UReal Notation.inclTF SymPlGH.Evaluation.Odd.Record.Notation.padInclY Notation.probeLetters
  Notation.XW Notation.U₀Y

/-- **The realization of the two probes in their wire twin**, as a map of words. -/
abbrev probeRealW : (probeLetters) ⟶ (XW) := InducedCategory.homMk (inclTF)

/-- **The cup `η_C μ_C†` of the host letters** on the probe letters, as a map of words. -/
def cellJCupL : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (probeLetters) ⊗ (probeLetters) :=
  InducedCategory.homMk (InducedCategory.homMk ((U₀Y) ≫ (dB).adjoint (MuCY).hom))

/-- **The cup of the host letters on the wire twin of the probes**: `ĉ (ι ⊗ ι)`. -/
def cellJCupW : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (XW) ⊗ (XW) :=
  Y.cellJCupL ≫ (Y.probeRealW ⊗ₘ Y.probeRealW)

set_option maxHeartbeats 1600000 in
/-- **The `*`-law of the chart of the host letters on the probe letters**: `Ω (W Wᵛ ◁ χ†) = ĉ (χ ▷ C)`. -/
theorem jHostChartL_cup :
    cellNestAW Y ≫ ((cellW Y ⊗ cellWv Y) ◁ (AWY).adjoint Y.jHostChartL) =
      Y.cellJCupL ≫ (Y.jHostChartL ▷ (probeLetters)) := by
  apply InducedCategory.hom_ext; apply InducedCategory.hom_ext
  have h := Y.jHostPad_cup_intertwine
  have e1 := cellNestAW_hom Y
  exact ((congrArg (fun a => a ≫ (((WY) ⊗ BimCat.dualObj (WY)) ◁ (dB).adjoint (Y.jHostChart ≫ (padIncl)))) e1).trans
    ((Category.assoc _ _ _).trans h)).trans (Category.assoc _ _ _).symm

set_option maxHeartbeats 1600000 in
/-- **The mirror `*`-law of the chart of the host letters on the probe letters**: `Ω (χ† ▷ W Wᵛ) = ĉ (C ◁ χ)`. -/
theorem jHostChartL_cup_mirror :
    cellNestAW Y ≫ ((AWY).adjoint Y.jHostChartL ▷ (cellW Y ⊗ cellWv Y)) =
      Y.cellJCupL ≫ ((probeLetters) ◁ Y.jHostChartL) := by
  apply InducedCategory.hom_ext; apply InducedCategory.hom_ext
  have h := Y.jHostPad_cup_intertwine_mirror
  have e1 := cellNestAW_hom Y
  exact ((congrArg (fun a => a ≫ ((dB).adjoint (Y.jHostChart ≫ (padIncl)) ▷ ((WY) ⊗ BimCat.dualObj (WY)))) e1).trans
    ((Category.assoc _ _ _).trans h)).trans (Category.assoc _ _ _).symm

/-- The chart on the probe letters is the realization of the probes followed by the chart on the wire twin. -/
theorem jHostChartL_eq_comp : Y.jHostChartL = Y.probeRealW ≫ Y.jHostChartW :=
  InducedCategory.hom_ext (jHostChartL_eq Y)

set_option maxHeartbeats 1600000 in
/-- **The `*`-law of the chart of the host letters on the wire twin**: `Ω (W Wᵛ ◁ χ†) = ĉ_X (χ ▷ X)`. -/
theorem jHostChartW_cup :
    cellNestAW Y ≫ ((cellW Y ⊗ cellWv Y) ◁ (AWY).adjoint Y.jHostChartW) =
      Y.cellJCupW ≫ (Y.jHostChartW ▷ (XW)) :=
  cup_intertwine_conj (AWY) (cellNestAW Y) Y.cellJCupL Y.jHostChartL Y.jHostChartW Y.probeRealW
    Y.jHostChartL_eq_comp (jHostChartW_eq_adjoint_comp Y) Y.jHostChartL_cup

set_option maxHeartbeats 1600000 in
/-- **The mirror `*`-law of the chart of the host letters on the wire twin**: `Ω (χ† ▷ W Wᵛ) = ĉ_X (X ◁ χ)`. -/
theorem jHostChartW_cup_mirror :
    cellNestAW Y ≫ ((AWY).adjoint Y.jHostChartW ▷ (cellW Y ⊗ cellWv Y)) =
      Y.cellJCupW ≫ ((XW) ◁ Y.jHostChartW) :=
  cup_intertwine_conj_mirror (AWY) (cellNestAW Y) Y.cellJCupL Y.jHostChartL Y.jHostChartW Y.probeRealW
    Y.jHostChartL_eq_comp (jHostChartW_eq_adjoint_comp Y) Y.jHostChartL_cup_mirror

end RNatCell

end SymPlGH.Evaluation.Odd.Record
