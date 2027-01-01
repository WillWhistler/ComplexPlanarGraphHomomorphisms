module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.OverlapAssembly
public import SymPlGH.Evaluation.Odd.Overlap.Programs.PinChainLaws
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ConditionedMarginal

/-!
# The inputs of Steps 2–3 from the pin-chain and fullness units

Theorem 15.22 (for every site an available resolution in the pin
convention with the largest number of terms; fullness after conditioning; the ranks in an
available resolution are equal).

The maximal resolutions (`exists_maximalResolutions`), the transfer of availability between pin
chains (`Available.transfer`), resolutions over an overfield (`IsResolution.map`), equal traces
(`Refine.tr_eq_of_resolution`) and fullness after conditioning (`condMarginal_eq_smul`) discharge five
inputs of `Resolved.resolvedStep_of`; `overlapProgramsExist_of_witness` leaves Step 1, the terminal
case, the records as pin evaluations and the support witness.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

/-- The maximality input of the resolved step holds. -/
theorem hyp_maximal : HypMaximal := by
  intro L S conj C
  exact exists_maximalResolutions C

/-- The transfer input of the resolved step holds. -/
theorem hyp_transfer : HypTransfer := by
  intro L S conj C L' conj' ι C' t k h hav
  obtain ⟨L₂, conj₂, ι₂, C₂, h₂, r, hr⟩ := hav
  exact Available.transfer h h₂ hr

/-- The resolution map input of the resolved step holds. -/
theorem hyp_res_map : HypResMap := by
  intro L S conj C L' ι conj' hι hconj' t m r hr
  exact IsResolution.map ι conj' hι hconj' hr

/-- The trace input of the resolved step holds. -/
theorem hyp_trace : HypTrace := by
  intro L S conj C m r hr t
  exact Refine.tr_eq_of_resolution hr t

/-- The conditioning input of the resolved step holds. -/
theorem hyp_cond : HypCond := by
  intro L S conj C m r hmax spinors hsp hfull k i z
  exact condMarginal_eq_smul hmax spinors hsp hfull k i z

end Resolved

/-- **(Theorem 15.22) as programs** from Step 1, the terminal case, the records as pin evaluations and the
support witness of the records. -/
theorem overlapProgramsExist_of_witness (h1 : Step1Reduction) (ht : TerminalCase)
    (hmem : Resolved.HypMember) (hwit : Resolved.HypWitness) : OverlapProgramsExist :=
  overlapProgramsExist_of_steps h1 ht Resolved.hyp_maximal Resolved.hyp_transfer Resolved.hyp_res_map
    Resolved.hyp_trace Resolved.hyp_cond hmem hwit

end SymPlGH.Evaluation.Odd.Overlap
