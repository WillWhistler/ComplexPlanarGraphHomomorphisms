module

public import SymPlGH.Evaluation.Odd.Record.FibreRank
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNodeAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerMemberAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rank of the corner projection at a member

Lemma 15.24 (the underlying dimension of a neutral object of verifying dimension `l`
over `e` is `l dim(e R)`, by Lemma 15.17: the left dimension is `l` at every block `α ≤ e`; so the ordinary
dimension of `D_I T_I` is polynomial), Lemma 15.17.

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.act_eq_zero_of_readers`: **on a word whose readers the member cuts to zero every action vanishes** (the
  action of a state is fixed by the readers of its word and by the cut of the member).
* `PhaseComp.rank_stateMat_corner`: **`rank 𝔇 = rank ω(D) · dim(e R)`** for the corner projection `D` of a class map on
  a word of read pieces whose readers the member does not cut to zero: the rank of the idempotent `𝔇` is its trace,
  the trace of an action is the counit `tr(u^* D)` (`ActionLaws.act_trace`, Lemma 15.17), the counit of an actual state
  is a multiple of the cut unit (`unit_scalar`, Lemma 15.17), the multiple is read by `ω` as the Hilbert–Schmidt
  product
  of the identity with the class average, its trace, and the cut unit has trace `dim(e R)`.
* `PhaseComp.rank_stateMat_corner_poly`: **`rank 𝔇 ≤ (2 (N + 1)^d)^{|C|} dim(e R)`** on every word of read pieces, by
  the fibre bound of Lemma 15.24 (`VerShared.fibreRankBound`), and `𝔇 = 0` where the readers are cut to
  zero.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerShared (opCoords classAverageOp classAverageOp_idem)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **On a word whose readers the member cuts to zero, the action of every state vanishes** (Lemma 15.17): the action of
a state is fixed by the readers of its word (`readerWord_act`) and by the cut of the member (`act_ocut`). -/
theorem act_eq_zero_of_readers (hA : A.Laws) {U : List (Fin V.pieces)} (p : C.NMor [] U)
    (hΘ : ocut R C.comp (readerWord laws V.reader U) = 0) : A.act U p.1 = 0 := by
  have hb := C.actual_bimodule p.1 p.2
  have h1 : A.act U p.1 = ocut R C.comp (A.act U p.1) := by
    rw [← hA.act_ocut U C.comp_central, C.actual_cut [] U p.1 p.2]
  rw [h1, ← hA.readerWord_act U p.1 hb, ocut_ocomp, hΘ]
  exact LinearMap.map_zero₂ (ocompL laws) _

/-- **On a word whose readers the member cuts to zero, the action of every state is zero at the unit.** -/
theorem stateMat_eq_zero_of_readers (hA : A.Laws) {U : List (Fin V.pieces)} (p : C.NMor [] U)
    (hΘ : ocut R C.comp (readerWord laws V.reader U) = 0) : stateMat U p = 0 := by
  show atUnit (R.regAlgebra laws) (A.act U p.1) = 0
  rw [act_eq_zero_of_readers hA p hΘ]
  ext x y
  simp [atUnit]

/-- **The counit of a state read against the cut unit word is the counit against the unit state**: the cut by the member
moves onto the state, which it fixes. -/
theorem atUnit_unitWord_adj_comp (hA : A.Laws) {U : List (Fin V.pieces)} (p : C.NMor [] U) :
    atUnit (R.regAlgebra laws) ((NMor.unitWord C U).adj.comp p).1 =
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (A.unitState U)) p.1) := by
  have hp : ocut R C.comp p.1 = p.1 := C.actual_cut [] U p.1 p.2
  change atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (NMor.unitWord C U).1) p.1) = _
  rw [unitWord_val hA C U]
  unfold ocomp
  rw [atUnit_compNode, atUnit_compNode, atUnit_oadj, atUnit_oadj, atUnit_ocut, adj_mul, R.adj_kronecker,
    R.adj_leftMul' laws, C.comp_star, R.adj_one, Matrix.mul_assoc, ← atUnit_ocut, hp]

/-- The trace at the unit of a cut unit of the empty word, along an equality of words. -/
theorem trace_atUnit_ocut_ocast_oid {w : List (Fin R.letters)} (hw : [] = w) (z : R.Reg → L.K) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocast R hw hw (oid laws [])))) = (R.leftMul z).trace := by
  subst hw
  change Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (oid laws []))) = _
  rw [atUnit_ocut, atUnit_oid_one laws, Matrix.mul_one, Matrix.trace_kronecker, Matrix.trace_one]
  simp

/-- **The rank of the corner projection at a member** (Section 15): on a word of read pieces
whose readers the member does not cut to zero, `rank 𝔇 = rank ω(D) · dim (e R)`, `dim (e R)` being the rank of the
left multiplication by `e`. -/
theorem rank_stateMat_corner (hA : A.Laws) (hAL : C.ActionLaws) (U : List (Fin V.pieces)) (hU : C.LiveWord U)
    (hΘ : ocut R C.comp (readerWord laws V.reader U) ≠ 0) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    (stateMat U D).rank = (V.classAverageOp U cls).rank * (R.leftMul C.comp).rank := by
  -- the counit of `D` is a multiple of the cut unit
  obtain ⟨c, hc⟩ := C.unit_scalar _ ((NMor.unitWord C U).adj.comp D).2
  -- the trace of `𝔇` in the record field
  have hidem := stateMat_corner_idem hAL hU cls hcls D hD
  have htr : ((stateMat U D).rank : L.K) = c * (R.leftMul C.comp).trace := by
    rw [← trace_eq_rank_of_idem _ hidem]
    show Matrix.trace (atUnit (R.regAlgebra laws) (A.act U D.1)) = _
    rw [hAL.act_trace U D hΘ, ← atUnit_unitWord_adj_comp hA D, hc, atUnit_smul, Matrix.trace_smul, smul_eq_mul,
      hA.projWord_nil, trace_atUnit_ocut_ocast_oid]
  -- the multiple read by `ω`
  have hω : L.complexEmbedding c = (V.classAverageOp U cls).trace := by
    have h1 : ((NMor.unitWord C U).adj.comp D).ω = L.complexEmbedding c • (1 : SiteMatrix ℂ _ [] []) := by
      change C.omega [] [] (cplx ((NMor.unitWord C U).adj.comp D).1) = _
      rw [hc, cplx_smul, map_smul]
      exact congrArg _ (C.omega_id [] C.liveWord_nil)
    have h2 := congrFun (congrFun h1 ()) ()
    rw [NMor.ω_comp, NMor.ω_adj, NMor.ω_unitWord_eq U hU, hD, VerShared.siteAdj_opCoords_mul] at h2
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
    rw [← h2, Matrix.trace]
    simp [Matrix.one_apply]
  -- combine
  have hLe : (R.leftMul C.comp).trace = ((R.leftMul C.comp).rank : L.K) :=
    trace_eq_rank_of_idem _ (by rw [R.leftMul_mul_leftMul laws, C.comp_idem])
  have hC := congrArg L.complexEmbedding htr
  rw [map_mul, hω, hLe, map_natCast, map_natCast,
    trace_eq_rank_of_idem _ (classAverageOp_idem U cls hcls)] at hC
  exact_mod_cast hC

/-- **The rank of the corner is polynomial in the length of the word** (Section 15), on a word of read pieces:
`rank 𝔇 ≤ (2 (N + 1)^d)^{|C|} · dim (e R)`, by the fibre bound where the readers are not cut to zero, and `𝔇 = 0` where
they are. -/
theorem rank_stateMat_corner_poly (hA : A.Laws) (hAL : C.ActionLaws) (U : List (Fin V.pieces)) (hU : C.LiveWord U)
    {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) (d : ℕ) (hd : ∀ i, V.spin (U.get i) ≤ d) :
    (stateMat U D).rank ≤ (2 * (U.length + 1) ^ d) ^ Fintype.card Cl * (R.leftMul C.comp).rank := by
  by_cases hΘ : ocut R C.comp (readerWord laws V.reader U) = 0
  · rw [stateMat_eq_zero_of_readers hA D hΘ, Matrix.rank_zero]
    exact Nat.zero_le _
  · rw [rank_stateMat_corner hA hAL U hU hΘ cls hcls D hD]
    exact Nat.mul_le_mul_right _ (VerShared.fibreRankBound U Cl cls d hcls hd)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
