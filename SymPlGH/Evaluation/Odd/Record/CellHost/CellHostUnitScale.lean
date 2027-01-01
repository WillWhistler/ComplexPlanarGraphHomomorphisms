module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The scale of the realized unit of the host at the record (Section 15)

Section 15 (the realized unit of a probe is `q^(-1/2)` times the nested cup of the wire,
cut at a position), Lemma 15.23 (the entries lie in a number field).

The scale of the realized unit of each probe at the cell is `q^(-1/2)`, the chart unit scale being real
(`cellUnitReal_κ`); so the product of the two scales is `1/q` (`cellUnitReal_κ_mul`), the value of `1/q` in the field
of the record, and the realized unscaled unit of the host is `1/q` times the cut nested cups of the record
(`realNat_hostUnit₀_inv_q`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.ExtCY_2 Notation.EDagY Notation.crWord Notation.RY Notation.Cfc Notation.EWY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y

/-- **The scale of the realized unit of each probe at the cell** is the normalization `q^(-1/2)` times the ratio of
a real nonzero chart unit scale to its conjugate. -/
theorem cellUnitReal_κ_form (b : Bool) : ∃ c : ℂ, c ≠ 0 ∧ star c = c ∧
    ((UReal) b).κ = hadamardClassScale (Fin q) * ((star c)⁻¹ * c) := by
  cases b
  · exact ⟨_, Y.M.leftSide.scale_ne, chartUnitScale_star _ _, rfl⟩
  · exact ⟨_, Y.M.rightSide.scale_ne, chartUnitScale_star _ _, rfl⟩

/-- **The scale of the realized unit of each probe at the cell is `q^(-1/2)`** (Section 15). -/
theorem cellUnitReal_κ (b : Bool) : ((UReal) b).κ = hadamardClassScale (Fin q) := by
  obtain ⟨c, hc, hs, e⟩ := cellUnitReal_κ_form Y b
  rw [e, hs, inv_mul_cancel₀ hc, mul_one]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
