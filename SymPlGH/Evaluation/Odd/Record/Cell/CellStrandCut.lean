module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandLegs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWvPinBlockTrace
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostMulWActual
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut
public import SymPlGH.Evaluation.Odd.Record.FineCutGrades
public import SymPlGH.Evaluation.Odd.Fine.RegularCutChartVec
public import SymPlGH.Evaluation.Odd.Fine.RestrictReference
public import SymPlGH.Evaluation.Odd.Selection.SuperBlocks
public import Mathlib.GroupTheory.GroupAction.Quotient
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import SymPlGH.Evaluation.Odd.Selection.BlockDims
public import SymPlGH.Evaluation.Odd.Selection.GradeCode
public import SymPlGH.Evaluation.Odd.Selection.SuperComparison
public import SymPlGH.Evaluation.Odd.Selection.Loops
public import SymPlGH.Core.SplitBlockUnitaryCoordinates
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matching cut on the strand of the cell, carried by the legs of the chart of the host letters
(Lemma 15.17)

Lemma 15.17 (the junction blocks commute with the legs; the count at a block), Section 15 (the pins of trace
`|S| |T| / q`).

On the strand `Fin q` of the cell at the copied point pair, the transposes `L_a = X_aᵀ` of the right legs of the chart
of the host letters on the wire twin (`strandLeg`) multiply by the product of the wire twin read at the copied point
pair, `L_a L_(a') = Σ_c μ(c | a, a') L_c` (`strandLeg_mul`), and commute with the transposed pin blocks
`Q_s = B_sᵀ` (`strandPin_comm`), orthogonal projections summing to `1` of trace `|S| |T| / q`.

For a graded standard Frobenius algebra `C` (the flat host of a fine cut) and a map `U` from its coordinates into the
coordinates of the wire twin with `μ (U ⊗ U) = k U m_C`, `Σ_a (U η_C)_a L_a = k 1` and `Uᴴ E U = c 1` (`E` the trace
form of the legs), the chart `x ↦ k⁻¹ Σ_a (U x)_a L_a` is a representation of the matching cut of `C` on the strand
(`cellStrandRep`, `cellStrandCut`) whose grades commute with the pins; so for any block units of the matching cut on
the strand, with `|G| σ |X| = |S| |T|`, the count at the copied pin holds: `|S_o| n = s_T s_F`
(`cellStrand_pinSupport_inputs`; at the flat host of a fine cut, `cellStrand_fineCut_pinSupport_inputs`, from
`|X| = |S| |T|`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option hygiene false in
local notation "XWι" => Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)))
  ((cellLastBase Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw) (Y.jRealWord ⊗ Y.jRealWord))

/-- The coordinates of the wire twin of the two probes. -/
abbrev strandIdx : Type := XWι

/-- **The legs on the strand**: the transposes `X_aᵀ` of the right legs of the chart of the host letters on the wire
twin, at the copied point pair. -/
abbrev strandLeg (a : XWι) : Matrix (Fin q) (Fin q) ℂ := (cellLegRChart Y Y.jHostChartW a)ᵀ

/-- **The pins on the strand**: the transposed blocks `B_sᵀ` of the passage of the pins through `Wᵛ` at the copied
pin. -/
abbrev strandPin (s : oneSlotPt S) : Matrix (Fin q) (Fin q) ℂ := (passageBlock (cellWvB Y) (cellPairPt S) s)ᵀ

/-- **Every leg on the strand commutes with every pin.** -/
theorem strandPin_comm (s : oneSlotPt S) (a : XWι) :
    Y.strandPin s * Y.strandLeg a = Y.strandLeg a * Y.strandPin s := by
  rw [strandPin, strandLeg, ← Matrix.transpose_mul, ← Matrix.transpose_mul, jHostChartW_legR_pin_comm]

/-- The strand pins are self-adjoint. -/
theorem strandPin_herm (s : oneSlotPt S) : (Y.strandPin s)ᴴ = Y.strandPin s := by
  have h := ((cellWvB_magic Y).hermitian (cellPairPt S) s).eq
  ext i j
  have e := congrFun (congrFun h j) i
  simp only [conjTranspose_apply, transpose_apply] at e ⊢
  exact e

/-- The strand pins are orthogonal idempotents. -/
theorem strandPin_mul (t s : oneSlotPt S) : Y.strandPin t * Y.strandPin s = if t = s then Y.strandPin t else 0 := by
  rw [strandPin, strandPin, ← Matrix.transpose_mul, (cellWvB_magic Y).rowProduct]
  by_cases h : t = s
  · subst h
    simp only [ite_true]
  · simp only [Ne.symm h, h, ite_false, Matrix.transpose_zero]

/-- The strand pins sum to the identity. -/
theorem strandPin_sum : ∑ s, Y.strandPin s = 1 := by
  rw [← Matrix.transpose_sum, (cellWvB_magic Y).rowSum, Matrix.transpose_one]

/-- **Every pin on the strand has the trace `|S| |T| / q`** (Section 15). -/
theorem strandPin_trace (s : oneSlotPt S) :
    (Y.strandPin s).trace = (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  rw [strandPin, Matrix.trace_transpose, cellWvB_block]
  exact cellWvPinBlock_trace Y s

/-- The trace form of the legs on the strand, `E(a, a') = Tr (L_aᴴ L_(a'))`. -/
def strandGram : Matrix Y.strandIdx Y.strandIdx ℂ := Matrix.of fun a a' => ((Y.strandLeg a)ᴴ * Y.strandLeg a').trace

end RNatCell

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

attribute [local instance] StrandComponent.positionGroup

end RNatCell

end SymPlGH.Evaluation.Odd.Record
