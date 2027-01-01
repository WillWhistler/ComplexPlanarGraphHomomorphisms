module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitTensorRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidActProduct
public import SymPlGH.Evaluation.Odd.Codes.CoordMidSupportUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompUnitCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The unit law of the slices of an action at the copied pair, for a code on two words (Lemma 15.17)

Lemma 15.17 (the unit `ι ⊗ ι` of `J`), Lemma 15.17.

At the cell of a support pair (`RNatCell`), for a code on `X₁ X₂` with unit `λ⁻¹ (f₁ ⊗ f₂)` and an action of the
coordinates of its opened word supported at the copied point pair `t₀`, `A_((t, a), b) = δ_(t t₀) R_a ⊗ L_b` with the
left leg `L = cellMidL l` of an actual `l : X₂ W → W`: the slices sum to the identity under the unit of the code
(`CellWordCode.coordMidSlice_unit_pair`) when the passage passes the unit literally, the blocks of the identity of `X₂`
are orthogonal projections, and the legs are unital up to inverse scalars at the factors of the unit read at `t₀`
(`Σ_a b (B_(t₀ t₀) f₁(t₀))(a) R_a = r_R`, `Σ_b f₂(t₀)(b) L_b = r_L`, `r_R r_L = 1`). The factors at the other pins are
killed by the left leg (`cellMidL_unitLegL_kill`). For the comparison code, `X₁ = X₂ = P_t P_f`, `f₁ = f₂ = ι` the
unit of the host on the probe letters, and the blocks of the identity of the host letters are pin cuts when the probes
separate the points (`jWordCode_coordMidSlice_unit`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {B M : Type} [Fintype B] [Fintype M] [DecidableEq M]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY

/-- **The left leg at the copied pair kills the second factor of the unit at the other pins** (Lemma 15.17), when the
blocks of the identity of `X₂` are orthogonal projections. -/
theorem cellMidL_unitLegL_kill {X₂ : Detectors.Alpha.AWords (LObjY)}
    {f₂ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₂} {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hf₂ : f₂.hom ∈ (EActY).actual)
    (hl : l.hom ∈ (EActY).actual) (hK : PinCuts (Y.cellIdBlock X₂)) {s : oneSlotPt S} (hs : s ≠ cellPairPt S) :
    ∑ b, unitLegL Y f₂ s b • cellMidL Y l b = 0 := by
  ext x' x
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  exact unitLegL_kill Y hf₂ hl hK hs _ _

namespace CellWordCode

variable {Y} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {e : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂} {mu : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₁ ⊗ X₂} (K : CellWordCode Y (X₁ ⊗ X₂) e mu u)

end CellWordCode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
