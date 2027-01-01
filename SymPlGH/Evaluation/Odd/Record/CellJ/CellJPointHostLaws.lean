module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPointLaws
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPointNatural
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJInclNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The host point of the comparison code: the scaled diagonal of the centre (Lemma 15.17)

See Lemma 15.17.

For the comparison code `jFrob` of the cell on the range `J′`:

* `jHostPoint`: **the host point**, the diagonal of the centre scaled by `d_B k² / m` (`m` the scale of the product of
  the code, `d_B`, `k` the scales of the vacuum of the fine cut), and `jHostShift`, the multiple of `1 ⊗ η^* η` taking
  it to the unit;
* `jHostPoint_laws`: it lies in the range, is central and idempotent, and the unit is the point followed by the shift;
* `jHostPoint_wordNat`, `jHostShift_wordNat`: its pull-back to the lift word and the pulled shift are natural for the
  lift detectors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.RawY Notation.InclY Notation.PLiftY Notation.UReal Notation.HutY_2 Notation.PFixY
  Notation.PLawY Notation.PSymmY Notation.PairW Notation.PLL Notation.HY

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

open scoped Notation.DgY SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.etaY Notation.CoY

/-- The product of the scales of the vacuum of a fine cut, `d_B k²`. -/
abbrev jHostR : ℂ := (c₀.vacuum.V.dB : ℂ) * (c₀.vacuum.k : ℂ) ^ 2

/-- The scale of the unit of the comparison code, `n^(1/2) k⁻² d_B⁻¹`. -/
abbrev jUnitScale : ℂ := ((Real.sqrt n : ℝ) : ℂ) * ((cellJk Y.M Y.d)⁻¹ ^ 2 * ((dBY : ℝ) : ℂ)⁻¹)

/-- **The host point** (Lemma 15.17): the diagonal of the centre scaled by `d_B k² / m`. -/
def jHostPoint : 𝟙_ _ ⟶ (CoY) ⊗ (CoY) := (Y.jHostR c₀ / Y.jScale n) • (DgY)

/-- **The shift from the host point to the unit**: a multiple of `1 ⊗ η^* η`. -/
def jHostShift : (CoY) ⊗ (CoY) ⟶ (CoY) ⊗ (CoY) :=
  (Y.jUnitScale n * Y.jScale n / Y.jHostR c₀) • ((CoY) ◁ ((EDagY).adjoint (etaY) ≫ (etaY)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
