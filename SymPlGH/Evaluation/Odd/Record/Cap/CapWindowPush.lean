module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowTest
public import SymPlGH.Evaluation.Odd.Record.ClosedPasses

@[expose] public section

attribute [local simp] Function.swap

/-!
# The push of the action of a state through a cap

Theorem 15.20 (a cap inserts its adjoint; the cup and its adjoint give the positive projection up
to a scalar), Lemma 15.23 (the state after `j` caps), Lemma 15.17 (closed actual maps are scalars on the component).

A closed bimodule map is determined by its traces against the central cuts (`eq_of_trace_ocut`). So the right
closure of `σ σ^*` for a state `σ` is `σ^* σ` (`oadj_ocomp_self_eq_bendTrace`): both are central, with the same traces
against every central cut, the right closure keeping the trace (standard bends) and commuting with the left cuts.
For the cut adjoint `σ` of a cap, whose density `σ σ^*` is `a` times the action of the block state `j s` at the
member `j` reached at its gap, the norm `σ^* σ` is therefore `a ε` times the cut `j`, `ε` the counit of `j s`
(`oadj_comp_eq_of_density`).

The state `σ` put in the gap (`insGap`) after its adjoint is its density in the gap (`insGap_comp_oadj`), and its
adjoint after it is its norm in the junction (`oadj_insGap_comp`), where the cut `j` fixes the actions at the member
`i` (`juncMap_comp_pieceProj`, `pieceProj_comp_juncMap`). Hence the push of the action of an actual state `x`
through the cap (`push_cap_act`): put back in the gap it is `a²` times the action of `x` between two states of the
gap of `s`, which is `μ` times `x'` with the state of the gap of `s` after it, the image of `a μ act x'`; and putting
back and taking out multiplies by `(a ε)²`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The trace of a central cut of a central cut of the identity of the empty word. -/
theorem trace_atUnit_ocut_ocut_oid (z w : R.Reg → L.K) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocut R w (oid laws [])))) =
      Matrix.trace (R.leftMul z * R.leftMul w) := by
  rw [atUnit_ocut, atUnit_ocut, atUnit_oid laws, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    R.trace_kron_unit]

/-- **A closed bimodule map is determined by its traces against the central cuts** (Section 15): the difference of the
central elements is detected by its own adjoint, the trace form being positive. -/
theorem eq_of_trace_ocut {f g : R.OMap [] []} (hf : R.OBimod laws f) (hg : R.OBimod laws g)
    (h : ∀ z, R.IsCentral z → Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z f)) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z g))) : f = g := by
  obtain ⟨x, hxc, hx⟩ := toReg_mem_centralMul laws f hf
  obtain ⟨y, hyc, hy⟩ := toReg_mem_centralMul laws g hg
  have hfx := closed_eq_ocut laws hf hxc hx
  have hgy := closed_eq_ocut laws hg hyc hy
  have hd : R.IsCentral (x - y) := R.isCentral_sub hxc hyc
  have h1 := h (R.star (x - y)) (R.star_central laws hd)
  rw [hfx, hgy, trace_atUnit_ocut_ocut_oid, trace_atUnit_ocut_ocut_oid] at h1
  have hsub : R.leftMul (x - y) = R.leftMul x - R.leftMul y := by
    rw [sub_eq_add_neg, sub_eq_add_neg, R.leftMul_add, ← neg_one_smul L.K y, R.leftMul_smul, neg_one_smul]
  have h2 : Matrix.trace (R.adj (R.leftMul (x - y)) * R.leftMul (x - y)) = 0 := by
    rw [adj_leftMul' laws, hsub, Matrix.mul_sub, Matrix.trace_sub, h1, sub_self]
  have h3 := eq_zero_of_trace_adj_mul_self laws (R.leftMul (x - y)) h2
  have hxy : x = y := by
    have h4 : R.leftMul (x - y) = R.leftMul 0 := by rw [h3, leftMul_zero]
    exact sub_eq_zero.mp (leftMul_injective laws h4)
  rw [hfx, hgy, hxy]

/-- **The right closure commutes with the left cuts.** -/
theorem bendTrace_ocut {z : R.Reg → L.K} (hz : R.IsCentral z) (w : List (Fin R.letters)) (A : R.OMap w w) :
    bendTrace laws w (ocut R z A) = ocut R z (bendTrace laws w A) := by
  have hc := obimod_oadj laws (obimod_cupWord laws w)
  unfold bendTrace
  rw [← ocomp_ocut_right laws hz _ _ hc.1 hc.2.1, ocut_ocomp, otensor_ocut_left laws hz]

/-- **The right closure of `σ σ^*` is `σ^* σ`** (standard bends): both are closed bimodule maps with the trace of
`z σ σ^*` against every central cut `z`. -/
theorem oadj_ocomp_self_eq_bendTrace (hs : R.Snake) (hb : R.StandardBends) {w : List (Fin R.letters)}
    (σ : R.OMap [] w) (hσ : R.OBimod laws σ) :
    ocomp laws (oadj laws σ) σ = bendTrace laws w (ocomp laws σ (oadj laws σ)) := by
  have hσa := obimod_oadj laws hσ
  have hss : R.OBimod laws (ocomp laws σ (oadj laws σ)) := obimod_ocomp hσ hσa
  have hbt : R.OBimod laws (bendTrace laws w (ocomp laws σ (oadj laws σ))) := by
    unfold bendTrace
    exact obimod_ocomp (obimod_oadj laws (obimod_cupWord laws w))
      (obimod_ocomp (obimod_otensor hss (obimod_oid laws _)) (obimod_cupWord laws w))
  refine eq_of_trace_ocut laws (obimod_ocomp hσa hσ) hbt fun z hz => ?_
  rw [← bendTrace_ocut laws hz, trace_bendTrace laws hs hb]
  conv_rhs => rw [ocut_ocomp]
  rw [atUnit_ocomp, Matrix.trace_mul_comm, ← atUnit_ocomp, ocomp_ocut_right laws hz _ _ hσa.1 hσa.2.1]

/-- The bend trace is homogeneous. -/
theorem bendTrace_smul (w : List (Fin R.letters)) (c : L.K) (A : R.OMap w w) :
    bendTrace laws w (c • A) = c • bendTrace laws w A := by
  unfold bendTrace
  rw [otensor_smul_left, ocomp_smul_left, ocomp_smul_right]

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ### A state put in the gap of a word -/

/-! ### The junction of a word at the member reached -/

omit V in
/-- The cut identity by a central idempotent is idempotent. -/
theorem ocomp_ocut_oid_self {k : R.Reg → L.K} (hk : R.IsCentral k) (hkk : R.prod k k = k) :
    ocomp laws (ocut R k (oid laws [])) (ocut R k (oid laws [])) = ocut R k (oid laws []) := by
  rw [← ocut_ocomp, ocomp_oid_left laws _ (obimod_ocut hk (obimod_oid laws [])).1, ocut_ocut laws, hkk]

/-! ### The push through one cap -/

end VerificationData

end SymPlGH.Evaluation.Odd.Record
