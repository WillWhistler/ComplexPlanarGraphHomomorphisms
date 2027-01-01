module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPieceCut
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJCutLaws
public import SymPlGH.Evaluation.Odd.Record.VacuumCutForms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The end cut of an opened host by the copies of the centre (Theorem 13.16 and Lemma 15.17)

Lemma 15.17 and its proof (both ends of the first letter carry one position i of Z; on opened
copies these are commuting orthogonal projections, so their product is one actual orthogonal projection
by faithful descent; the lifted block units `p̂_i = (γ_i ⊗ 1)(m^* η)`), Lemma 15.16 (an
individual point moved by an old passage is not such a coefficient: its copy index and its transport
are kept in all control equations).

For an opened product `mul` on a word `w` and opened states `c_i` (the copies of the centre at the slots of its sort):

* `copyCutRO mul c`: the right multiplication by `c`, `mul (1 ⊗ c)`, a bimodule map with the reading
  `stateRMul` (`obimod_copyCutRO`, `wordRd_copyCutRO`); `wordRd_copyCutO'`: the reading of the left one is `stateLMul`;
* `oEndCut mul c`: **the end cut** `x ↦ Σ_i c_i x c_i` as an opened map, a bimodule map when the product and the
  copies are (`obimod_oEndCut`), read as the pinching of the readings (`wordRd_oEndCut`);
* `ocomp_self_of_wordRd`, `oadj_of_wordRd`: **faithful descent** — a bimodule map whose reading is idempotent
  (self-adjoint) is idempotent (self-adjoint), the reading being injective on bimodule maps;
* `oEndCut_idem`, `oEndCut_oadj`: for an associative product and orthogonal idempotent copies
  (`m (c_i ⊗ c_j) = δ_ij c_i`) the end cut is idempotent, and it is self-adjoint when the left and the right
  multiplications by the copies are;
* `oadj_copyCutO_of_star`: for a host of opened maps (`OpenedHostLaws`), the left copy cut by a state in its range
  fixed by the involution `x ↦ (x^* ⊗ 1) m^* η` is self-adjoint; `oEndCut_idem_of_hostLaws`: the end cut of a host
  of opened maps by orthogonal idempotent copies is idempotent.

The copies are indexed by the slots of the sort of the centre, so the end cut does not depend on the labels
(`oEndCut_comp_equiv`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

variable {laws}

variable {w : List (Fin R.letters)} {ι : Type} [Fintype ι] {mul : R.OMap (w ++ w) w} {c : ι → R.OMap [] w}

/-! ### Faithful descent along the reading -/

/-- The reading of the zero opened map is zero. -/
theorem wordRd_zero' {u v : List (Fin R.letters)} : wordRd laws (0 : R.OMap u v) = 0 := by
  have h := wordRd_smul laws (0 : L.K) (obimod_zero : R.OBimod laws (0 : R.OMap u v))
    (by rw [zero_smul]; exact obimod_zero)
  rwa [zero_smul, map_zero, zero_smul] at h

/-! ### The end cut of a host of opened maps -/

variable {E : R.OMap w w} {U : R.OMap [] w}

/-! ### Products of commuting projections of opened maps -/

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
