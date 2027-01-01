module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNode
public import SymPlGH.Evaluation.Odd.Record.PhysicalActionMulStep
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.Reflection

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rank of the corner projection

Lemma 15.24 (the underlying dimension of a neutral object of verifying dimension `l` over
`e` is `l dim(e R)`, by Lemma 15.17: the left dimension is `l` at every block `α ≤ e`; so the ordinary dimension of
`D_I T_I` is polynomial).

* `trace_eq_rank_of_idem`: the trace of an idempotent matrix over a field is its rank.
* `rank_stateMat_corner`: **`rank 𝔇 = rank ω(D) · dim(e R)`** for the corner projection `D` of a class map: the rank of
  the idempotent `𝔇` is its trace, the trace of an action is the counit (`trace_act`, Lemma 15.17), the counit of an
  actual state is a scalar multiple of the unit cut (`unit_scalar`, Lemma 15.17), the scalar is read by `ω` as the
  Hilbert–Schmidt product of the identity with the class average, its trace, and the unit cut has trace
  `tr L_e = dim (e R)`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open scoped BigOperators

/-- **The trace of an idempotent matrix is its rank.** -/
theorem trace_eq_rank_of_idem {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n K)
    (h : P * P = P) : P.trace = (P.rank : K) := by
  have hi : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace, ← Matrix.finrank_range_mulVecLin]
  rfl

namespace VerificationData
open VerShared (classAverageOp classAverageOp_idem opCoords opCoords_one siteAdj_opCoords_mul)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The rank of the corner projection** (Section 15): `rank 𝔇 = rank ω(D) · dim (e R)`,
`dim (e R)` being the rank of the left multiplication by `e`. -/
theorem rank_stateMat_corner (snake : R.Snake) (hb : R.StandardBends) (U : List (Fin V.pieces)) {C : Type}
    [Fintype C] [DecidableEq C] (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : V.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    (V.stateMat U D).rank = (V.classAverageOp U cls).rank * (R.leftMul V.comp).rank := by
  have hU : V.LiveWord U := liveWord_of_corner hcls hD
  -- the counit of `D` is a scalar multiple of the unit cut
  obtain ⟨c, hc⟩ := V.unit_scalar _ ((V.unitState U).adj.comp D).2
  -- the trace of `𝔇` in the record field
  have hidem := stateMat_corner_idem (V.actMul snake) cls hcls D hD
  have htr : ((V.stateMat U D).rank : L.K) = c * (R.leftMul V.comp).trace := by
    rw [← trace_eq_rank_of_idem _ hidem]
    simp only [stateMat]
    rw [V.trace_act snake hb D.1 D.2, ← V.unitState_adj_comp D.1 D.2]
    change Matrix.trace (atUnit (R.regAlgebra laws) ((V.unitState U).adj.comp D).1) = _
    rw [hc, atUnit_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    change Matrix.trace (atUnit (R.regAlgebra laws) (ocut R V.comp (oid laws []))) = _
    rw [atUnit_ocut, atUnit_oid_one laws, Matrix.mul_one, Matrix.trace_kronecker, Matrix.trace_one]
    simp
  -- the scalar read by `ω`
  have hω : L.complexEmbedding c = (V.classAverageOp U cls).trace := by
    have h1 : ((V.unitState U).adj.comp D).ω = L.complexEmbedding c • (1 : SiteMatrix ℂ _ [] []) := by
      change V.omega [] [] (cplx ((V.unitState U).adj.comp D).1) = _
      rw [hc, cplx_smul, map_smul]
      exact congrArg _ (V.omega_id [] (VerComp.liveWord_nil _))
    have h2 := congrFun (congrFun h1 ()) ()
    rw [NMor.ω_comp, NMor.ω_adj, V.ω_unitState U hU, ← opCoords_one, hD, siteAdj_opCoords_mul] at h2
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
    rw [← h2, Matrix.trace]
    simp [Matrix.one_apply]
  -- combine
  have hLe : (R.leftMul V.comp).trace = ((R.leftMul V.comp).rank : L.K) :=
    trace_eq_rank_of_idem _ (by rw [R.leftMul_mul_leftMul laws, V.comp_idem])
  have hC := congrArg L.complexEmbedding htr
  rw [map_mul, hω, hLe, map_natCast, map_natCast,
    trace_eq_rank_of_idem _ (classAverageOp_idem U cls hcls)] at hC
  exact_mod_cast hC

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

variable (V) in
/-- **The fibre bound of Lemma 15.24** (statement): the class average of a class map on a word of length `N` whose
letters have spin dimension at most `d` has rank at most `(2 (N + 1)^d)^{|C|}`. -/
def FibreRankBound : Prop :=
  ∀ (U : List (Fin V.pieces)) (C : Type) [Fintype C] [DecidableEq C] (cls : Fin U.length → C) (d : ℕ),
    (∀ i j, cls i = cls j → U.get i = U.get j) → (∀ i, V.spin (U.get i) ≤ d) →
      (V.classAverageOp U cls).rank ≤ (2 * (U.length + 1) ^ d) ^ Fintype.card C

end VerShared

namespace VerificationData

open VerShared (classAverageOp classAverageOp_idem opCoords opCoords_one siteAdj_opCoords_mul)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The rank of the corner is polynomial in the length of the word** (Section 15), from the fibre bound:
`rank 𝔇 ≤ (2 (N + 1)^d)^{|C|} · dim (e R)`. -/
theorem rank_stateMat_corner_le (snake : R.Snake) (hb : R.StandardBends) (hfib : V.FibreRankBound)
    (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : V.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) (d : ℕ) (hd : ∀ i, V.spin (U.get i) ≤ d) :
    (V.stateMat U D).rank ≤ (2 * (U.length + 1) ^ d) ^ Fintype.card C * (R.leftMul V.comp).rank := by
  rw [rank_stateMat_corner snake hb U cls hcls D hD]
  exact Nat.mul_le_mul_right _ (hfib U C cls d hcls hd)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
