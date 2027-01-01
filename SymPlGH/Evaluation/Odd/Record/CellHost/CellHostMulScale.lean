module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeMidCaps
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMulRecordNat
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The scale of the realized product of the probes of the cell (Lemma 15.17)

Section 15 (the probe realized in `Wᵛ W Wᵛ W`; its product read by the middle caps),
Lemma 15.17.

* `chartScale_ratio_mul`: a nonzero real scale `c` gives `c c̄⁻¹ h = h`;
* `cellMidK_eq`: the middle caps of the cell are the middle caps of the words of its chain datum;
* `cellHost_hmul`: **the middle caps realize the product of the probe of each side of the cell at the scale
  `|q|^(-1/2)`**;
* `invRootOf`, `invRootOf_emb`: the inverse of a square root of `q` in the field of the presentation, read in a
  field of the record, has the complex value `|q|^(-1/2)`.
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
  SymPlGH.Evaluation.Odd.Detectors
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- A nonzero self-conjugate scale `c` gives `c c̄⁻¹ h = h`. -/
theorem chartScale_ratio_mul {c : ℂ} (hc : c ≠ 0) (hs : star c = c) (h : ℂ) : c * (star c)⁻¹ * h = h := by
  rw [hs, mul_inv_cancel₀ hc, one_mul]

section InvRoot

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σS : Type} [Fintype σS] [DecidableEq σS] {slotsS : σS → ℕ} {kS : ℕ}
  {FrS : ResolvedFrame (SlotPerm slotsS) kS} {LtS : ResolvedLetters FrS (2 * period) (fun _ => qP)}
  {lsS : Fin (2 * period) → σS}
  {lrdS : (a : Fin (2 * period)) → Fin (slotsS (lsS a)) → Matrix (Fin kS × Fin qP) (Fin kS × Fin qP) ℂ}
  (X : ResolvedChargedData D period FrS LtS lsS lrdS)

end InvRoot

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.UReal

/-- **The middle caps realize the product of the probe of each side of the cell at the scale `|q|^(-1/2)`**
(Section 15): the chart unit scale `c` of each side is real and nonzero, so `c c̄⁻¹ |q|^(-1/2) = |q|^(-1/2)`. -/
theorem cellHost_hmul (x : Bool) :
    (((UReal) x).incl ⊗ₘ ((UReal) x).incl) ≫ cellMidK Y =
      hadamardClassScale (Fin q) • (((ExtCY).side x).probe.mul ≫ ((UReal) x).incl) := by
  cases x
  · have h := cellLeft_hmul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    exact h.trans (congrArg (· • _) (chartScale_ratio_mul Y.M.leftSide.scale_ne (chartUnitScale_star _ _) _))
  · have h := cellRight_hmul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    exact h.trans (congrArg (· • _) (chartScale_ratio_mul Y.M.rightSide.scale_ne (chartUnitScale_star _ _) _))

include Y in
/-- The scale of the product of the probes of the cell is nonzero. -/
theorem cellHost_scale_ne : hadamardClassScale (Fin q) ≠ 0 := by
  have : Nonempty (Fin q) := ⟨⟨0, Y.positive⟩⟩
  exact hadamardClassScale_ne_zero' (Fin q)

/-- **The square root of `q` of the cell.** -/
def cellRoot : D.presentation.field.K := Classical.choose (Y.roots q le_rfl)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
