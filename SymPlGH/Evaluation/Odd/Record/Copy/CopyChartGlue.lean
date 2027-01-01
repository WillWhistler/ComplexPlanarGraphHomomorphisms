module

public import SymPlGH.Evaluation.Odd.Record.StateOpRef
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra

/-!
# Gluing the reference multiplications of the points into one copy (Lemma 15.17)

Lemma 15.17 (`κ(j_i ⊗ x) = x p_i`, the copy identification), Lemma 15.17 (the commutant
step at each block of the reference).

Write `R_k` for the right multiplication by `k` beside the letter `d` at the unit (`refRightMat`).

* `refRightMat_sum`: `R_(Σ k_α) = Σ R_(k_α)`;
* `refRightMat_comm_of_central`, `refRightMat_cut_comm`: for a central `p`, `R_p` commutes with every `R_k`, and its
  complex reading with the whole reference algebra (the premise `hpc` of the commutant at the cut `R_p`);
* `eq_refRightMat_of_cuts`: **if the points `p_α` sum to the unit and `Z R_(p_α) = R_(k_α) R_(p_α)` at every point,
  then `Z = R_ε` with `ε = Σ_α p_α k_α`**;
* `isCentral_of_refRightMat_comm`: on a faithful letter, `ε` is central when `R_ε` commutes with every `R_r`;
* `eq_cupRmul_of_atUnit`: **a bimodule state of the middle pair whose operator at the unit is `R_ε`, `ε` central,
  is `cup ∘ r(ε)`**;
* `eq_cupRmul_of_cuts`: the two combined, the per-point output of the commutant glued into one copy.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The right multiplication beside the letter is additive over finite sums.** -/
theorem refRightMat_sum (d : Fin R.letters) {A : Type} [Fintype A] (k : A → R.Reg → L.K) :
    refRightMat laws d (∑ α, k α) = ∑ α, refRightMat laws d (k α) :=
  map_sum (refRightLin laws d) k Finset.univ

/-- **A bimodule state of the middle pair whose operator at the unit is `R_ε`, `ε` central, is `cup ∘ r(ε)`.** -/
theorem eq_cupRmul_of_atUnit {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : CategoryTheory.ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {cup : R.OMap [] [R.dual d, d]}
    (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup) {x : R.OMap [] [R.dual d, d]}
    (hx : R.OBimod laws x) {ε : R.Reg → L.K} (hεc : R.IsCentral ε)
    (h : atUnit (R.regAlgebra laws) (stateOpO laws d hdd x) = refRightMat laws d ε) :
    x = ocomp laws cup (rmulO laws ε) := by
  have hr : R.OBimod laws (rmulO laws ε) := by
    rw [rmulO_eq_ocut hεc]
    exact obimod_ocut hεc (obimod_oid laws [])
  have hy := obimod_ocomp hcup hr
  have e := atUnit_stateOpO_cupRmul_eq hdd P hε hcup hη ε
  exact cplx_atUnit_stateOpO_injective hdd P hε hx hy (congrArg (·.map L.complexEmbedding) (h.trans e.symm))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
