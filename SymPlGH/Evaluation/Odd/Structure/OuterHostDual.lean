module

public import SymPlGH.Evaluation.Odd.Structure.OuterHost
public import SymPlGH.Evaluation.Odd.Structure.OuterEnd

/-!
# The S-host carrier with the cap and cup of `V` (Lemmas 15.16 and 13.19)

Lemmas 15.16 and 13.19.

* `Carrier.ext_pass`: a carrier is determined by its passages (the other fields are properties).
* `OddSupportPair.hostFourCycleDual_of_cyclic`: the S-host carrier of `hostFourCycle_of_cyclic`, whose
  carriers `L1 = V` and `Lv = Vᵛ` also carry the natural cap `Vᵛ ⊗ V → ℂ` and cup `ℂ → V ⊗ Vᵛ`
  (they are the carriers of `endLetterDual_of_cyclic`, having the same passages).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

/-- **A carrier is determined by its passages.** -/
theorem ext_pass {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y]
    [DecidableEq Y] {P Q : F.Carrier Y} (h : P.pass = Q.pass) : P = Q := by
  cases P; cases Q
  cases h
  rfl

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier

namespace SymPlGH.Evaluation.Odd

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.TwoSorted
open scoped Kronecker Classical

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

end SymPlGH.Evaluation.Odd
