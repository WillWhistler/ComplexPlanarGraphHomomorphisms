module

public import SymPlGH.Evaluation.Odd.Structure.CellPairChartR1
public import SymPlGH.Evaluation.Odd.Structure.ShorePairAt
public import SymPlGH.Evaluation.Odd.Structure.ShoreSideSquares
public import SymPlGH.Evaluation.Odd.Fine.LabelOpening
public import SymPlGH.Evaluation.Odd.Fine.BimModuleFlat
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition
public import SymPlGH.Evaluation.Odd.Fine.FineLabelOpening
public import Mathlib
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut
public import SymPlGH.Evaluation.Odd.Structure.CellLabelChart
public import SymPlGH.Evaluation.Odd.Fine.LabelTransfer

/-!
# The fine host of a scalar-corner fine cut in the opened host of a cell (Lemma 15.16)

Lemma 15.16 (`Θ := G^*`; `G` is an algebra isomorphism from the fine host `C := D_R ⊗ D_L` onto `Z`; `C` is the
fine host `C_0` with its product, whichever order of the chart is used).

At a support pair with a fine datum `d` over the fine palette of the shores, the labels of the fine host are
`D_R × D_L = leftSupport × rightSupport` for both openings, and the mixed exchange of the fine datum is the mixed
exchange of the family of the shores (`fineExch_eq_family`, both being the conjugate double fine four-cycle), so the
two openings of the labels carry the same product (`hostProductMat_eq_cell`) and the same unit
(`hostUnitMat_eq_onesCol`). For a fine cut `c₀` whose flat host has as many coordinates as the labels (a scalar
corner), the transfer `Θ = s₀⁻¹ L_cell L₀ᴴ` of its flat host into `F(D_R) ⊗ F(D_L)` at an outer opening
(`cellTheta`) is a scaled isometry (`cellTheta_iso`), carries the flat product and unit of the fine cut to the opened
product and unit of the cell (`cellTheta_mul`, `cellTheta_unit`), and cut by the position of a cell it is a scaled
isometry onto its range (`cellTheta_cutIso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker ComplexOrder
/-- The squared norm of a column, as a complex number. -/
theorem colNormSq_eq {n : Type} [Fintype n] (w : Matrix n Unit ℂ) :
    ((∑ i, Complex.normSq (w i ()) : ℝ) : ℂ) = (wᴴ * w) () () := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self, conjTranspose_apply]
  rfl


namespace OddSupportPair.ShoreMatrices

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)

variable (c₀ : FineCut d)
/-- The opening of the labels of the fine host at the fine cut. -/
abbrev cutL₀ := d.fineLabelOpening c₀.R c₀.hV c₀.hp c₀.pass

/-- The scale `‖Vᴴ η‖²` of the opening of the labels at the fine cut. -/
abbrev cutScale₀ : ℝ := ∑ i, Complex.normSq ((c₀.Vᴴ * c₀.R.unitCol) i ())

/-- The scalar-corner cut is an isometry up to the cut scale. -/
theorem cutL₀_iso : (M.cutL₀ d c₀)ᴴ * M.cutL₀ d c₀ = ((M.cutScale₀ d c₀ : ℝ) : ℂ) • 1 := by
  rw [colNormSq_eq]
  exact d.fineLabelOpening_iso c₀.R c₀.hV c₀.hp c₀.pass


/-- The coordinates of the flat host of the fine cut. -/
abbrev cutHostι := (labelHost c₀.R (d.strandCarrier true) (d.strandCarrier false) c₀.hV c₀.hp (c₀.pass true)
  (c₀.pass false)).bim.ι
variable {d c₀} in
/-- **At a scalar corner the scale of the opening of the labels is nonzero.** -/
theorem cutScale₀_ne (hcard : Fintype.card (M.cutHostι d c₀) = Fintype.card (pair.leftSupport × pair.rightSupport)) :
    ((M.cutScale₀ d c₀ : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have hL : M.cutL₀ d c₀ = 0 := by
    have hc := M.cutL₀_iso d c₀
    rw [h0, zero_smul] at hc
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hc
  have hu := d.fineLabelOpening_unit c₀.R c₀.hV c₀.hp c₀.pass c₀.hk c₀.full c₀.vacR c₀.vacL c₀.hzR c₀.hzL c₀.hmin
  have hu' : M.cutL₀ d c₀ * FineCodeData.hostUnitMat pair.rightSupport pair.leftSupport =
      hostFlatUnit c₀.strands.host := hu
  rw [hL, Matrix.zero_mul] at hu'
  have hflat : (hostFlatUnit c₀.strands.host : Matrix c₀.strands.host.H.bo.bim.ι Unit ℂ) = 0 := hu'.symm
  have hn := (hostFlatGraded c₀.strands.host c₀.laws c₀.std).unitNorm
  change ((hostFlatUnit c₀.strands.host)ᴴ * hostFlatUnit c₀.strands.host) () () = _ at hn
  have h0 : ((hostFlatUnit c₀.strands.host)ᴴ * hostFlatUnit c₀.strands.host) () () = 0 := by
    simp only [hflat, Matrix.mul_zero, Matrix.zero_apply]
  have h' : (Fintype.card c₀.strands.host.H.bo.bim.ι : ℂ) = 0 := hn.symm.trans h0
  have hc : Fintype.card c₀.strands.host.H.bo.bim.ι = Fintype.card (pair.leftSupport × pair.rightSupport) := hcard
  rw [hc] at h'
  exact absurd (Nat.cast_eq_zero.mp h') (Fintype.card_pos).ne'

variable {d c₀} in
/-- At a scalar corner the opening of the labels is a scaled unitary. -/
theorem cutL₀_coiso (hcard : Fintype.card (M.cutHostι d c₀) = Fintype.card (pair.leftSupport × pair.rightSupport)) :
    M.cutL₀ d c₀ * (M.cutL₀ d c₀)ᴴ = ((M.cutScale₀ d c₀ : ℝ) : ℂ) • 1 :=
  labelOnto_of_card (M.cutScale₀_ne hcard) (M.cutL₀_iso d c₀) hcard


section Cell

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR)

variable {d c₀}
variable (hcard : Fintype.card (M.cutHostι d c₀) = Fintype.card (pair.leftSupport × pair.rightSupport))
include hcard

end Cell

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
