module

public import SymPlGH.Evaluation.Odd.Record.NeutralElemLawsAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerRankAt
public import SymPlGH.Evaluation.Odd.Record.BlockMarginal

/-!
# The rank of the corner projection of the neutral representation

Lemma 15.24 (the compressed neutral objects `C_I = D_I H_I D_I`; the rank of the corner, from the fibre
bound), Lemma 15.17 (the underlying dimension of a neutral object of verifying dimension `l` over `e` is
`l dim(e R)`).

At a member `C`, the corner projection `X ↦ D X D` of the neutral representation by an actual state `D` is the matrix
at the unit of the actual map `P_D = m ∘ (D ⊗ (m ∘ (1 ⊗ D)))` (`PhaseComp.corMor`, `PhaseComp.cor_eq_atUnit_corMor`).
In site coordinates its fibre is the product of the fibres of the left and the right multiplication by `D`
(`PhaseComp.lmulMor`, `PhaseComp.rmulMor`), which are the left and the right multiplication by the operator `X` of `D`
(`PhaseComp.ω_lmulMor`, `PhaseComp.ω_rmulMor`, `PhaseComp.ω_corMor`): the left multiplication sends the coordinates of
`M` to those of `X M`, the right multiplication to those of `M X` (`VerificationData.leftMulMat_mul_opCoordsOf`,
`VerificationData.rightMulMat_mul_opCoordsOf`). For an idempotent `X` the map `P_D` is idempotent
(`PhaseComp.corMor_idem`) and its fibre has trace `(tr X)²` (`VerificationData.trace_leftMulMat_mul_rightMulMat`),
hence rank `(rank X)²`. With the rank of an idempotent actual endomorphism of a neutral word, `rank ω(P) · dim(e R)`,
the corner projection by the corner state of a class map has rank `(rank X)² dim(e R)`
(`PhaseComp.rank_cor_corner`), polynomial in the length of the word by the fibre bound
(`PhaseComp.rank_cor_corner_poly`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron sgn WordSiteIdx)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The two multiplications in site coordinates -/

namespace VerificationData

section SiteMul

variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2}

/-- **Left multiplication in site coordinates sends the coordinates of `M` to those of `X M`.** -/
theorem leftMulMat_mul_opCoordsOf (U : List (Fin np)) (X M : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) :
    leftMulMat (parity := parity) U X * opCoordsOf parity U M = opCoordsOf parity U (X * M) := by
  classical
  ext z u
  rw [Matrix.mul_apply, ← (siteIdxEquiv (parity := parity) U).symm.sum_comp, Fintype.sum_prod_type]
  simp only [siteIdxEquiv, Equiv.coe_fn_symm_mk, leftMulMat_apply]
  unfold opCoordsOf
  simp only [Matrix.of_apply, Matrix.mul_apply, opOf_siteUnitVec, rowOf_siteIdx, colOf_siteIdx, mul_ite, mul_zero]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine (Finset.sum_congr rfl fun r _ => ?_).trans (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_eq_single (spinorDensity.colOf z)]
  · have hset : (Finset.univ.filter fun s => s = r ∧ spinorDensity.colOf z = spinorDensity.colOf z) = {r} := by
      ext s
      simp
    rw [hset, Finset.sum_singleton]
    calc _ = sgn ℂ (spinorDensity.signExp z) * (X (spinorDensity.rowOf z) r * M r (spinorDensity.colOf z)) *
          (sgn ℂ (spinorDensity.signExp (siteIdx (parity := parity) r (spinorDensity.colOf z))) *
            sgn ℂ (spinorDensity.signExp (siteIdx (parity := parity) r (spinorDensity.colOf z)))) := by ring
      _ = _ := by rw [sgn_mul_self_one, mul_one]
  · intro c _ hc
    have hempty : (Finset.univ.filter fun s => s = r ∧ spinorDensity.colOf z = c) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      exact fun _ h => hc h.symm
    rw [hempty, Finset.sum_empty, mul_zero, zero_mul]
  · simp


/-- The entries of right multiplication in site coordinates: the column at `x` is the coordinate vector of `E_x Z`. -/
theorem rightMulMat_apply' (U : List (Fin np)) (Z : Matrix (WordIdx spin U) (WordIdx spin U) ℂ)
    (y x : WordSiteIdx (pieceSites spin parity) U) :
    rightMulMat (parity := parity) U Z y x = opCoordsOf parity U (opOf U (siteUnitVec U x) * Z) y () :=
  rightMulMat_apply U Z y x

/-- **Right multiplication in site coordinates sends the coordinates of `M` to those of `M Z`.** -/
theorem rightMulMat_mul_opCoordsOf (U : List (Fin np)) (Z M : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) :
    rightMulMat (parity := parity) U Z * opCoordsOf parity U M = opCoordsOf parity U (M * Z) := by
  classical
  ext y u
  rw [Matrix.mul_apply, ← (siteIdxEquiv (parity := parity) U).symm.sum_comp, Fintype.sum_prod_type]
  simp only [siteIdxEquiv, Equiv.coe_fn_symm_mk, rightMulMat_apply']
  unfold opCoordsOf
  simp only [Matrix.of_apply, Matrix.mul_apply, opOf_siteUnitVec, rowOf_siteIdx, colOf_siteIdx, ite_mul, zero_mul]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (spinorDensity.rowOf y)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hset : (Finset.univ.filter fun s => spinorDensity.rowOf y = spinorDensity.rowOf y ∧ s = c) = {c} := by
      ext s
      simp
    rw [hset, Finset.sum_singleton]
    calc _ = sgn ℂ (spinorDensity.signExp y) * (M (spinorDensity.rowOf y) c * Z c (spinorDensity.colOf y)) *
          (sgn ℂ (spinorDensity.signExp (siteIdx (parity := parity) (spinorDensity.rowOf y) c)) *
            sgn ℂ (spinorDensity.signExp (siteIdx (parity := parity) (spinorDensity.rowOf y) c))) := by ring
      _ = _ := by rw [sgn_mul_self_one, mul_one]
  · intro r _ hr
    refine Finset.sum_eq_zero fun c _ => ?_
    have hempty : (Finset.univ.filter fun s => spinorDensity.rowOf y = r ∧ s = c) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      exact fun h _ => hr h.symm
    rw [hempty, Finset.sum_empty, mul_zero, zero_mul]
  · simp

/-- **Two site matrices agreeing on the coordinates of all operators are equal.** -/
theorem siteMatrix_ext_opCoordsOf (U : List (Fin np))
    {Q Q' : SiteMatrix ℂ (pieceSites spin parity) U U}
    (h : ∀ M : Matrix (WordIdx spin U) (WordIdx spin U) ℂ,
      Q * opCoordsOf parity U M = Q' * opCoordsOf parity U M) : Q = Q' := by
  classical
  ext y x
  have hx := congrFun (congrFun (h (opOf U (siteUnitVec U x))) y) ()
  rw [opCoordsOf_opOf] at hx
  simpa [siteUnitVec, Matrix.mul_apply] using hx

/-- **The product of the two multiplications by an idempotent is idempotent** in site coordinates. -/
theorem leftMulMat_mul_rightMulMat_idem (U : List (Fin np)) (X : Matrix (WordIdx spin U) (WordIdx spin U) ℂ)
    (hX : X * X = X) :
    leftMulMat (parity := parity) U X * rightMulMat U X * (leftMulMat U X * rightMulMat U X) =
      leftMulMat U X * rightMulMat U X := by
  refine siteMatrix_ext_opCoordsOf U fun M => ?_
  simp only [Matrix.mul_assoc]
  rw [rightMulMat_mul_opCoordsOf, leftMulMat_mul_opCoordsOf, rightMulMat_mul_opCoordsOf, leftMulMat_mul_opCoordsOf]
  congr 1
  calc X * (X * (M * X) * X) = (X * X) * M * (X * X) := by simp only [Matrix.mul_assoc]
    _ = X * (M * X) := by rw [hX, Matrix.mul_assoc]

/-- **The product of the two multiplications by `X` has trace `(tr X)²`** in site coordinates: on the coordinate of
`E_{s s'}` it is the coordinate of `X E_{s s'} X`, whose diagonal entry is `X(s, s) X(s', s')`. -/
theorem trace_leftMulMat_mul_rightMulMat (U : List (Fin np)) (X : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) :
    Matrix.trace (leftMulMat (parity := parity) U X * rightMulMat U X :
      SiteMatrix ℂ (pieceSites spin parity) U U) = X.trace ^ 2 := by
  classical
  have hcol : ∀ x, (leftMulMat (parity := parity) U X * rightMulMat U X :
      SiteMatrix ℂ (pieceSites spin parity) U U) x x =
      opCoordsOf parity U (X * (opOf U (siteUnitVec U x) * X)) x () := by
    intro x
    have h : (leftMulMat (parity := parity) U X * rightMulMat U X : SiteMatrix ℂ (pieceSites spin parity) U U) *
        opCoordsOf parity U (opOf U (siteUnitVec U x)) = opCoordsOf parity U (X * (opOf U (siteUnitVec U x) * X)) := by
      rw [Matrix.mul_assoc, rightMulMat_mul_opCoordsOf, leftMulMat_mul_opCoordsOf]
    have h' := congrFun (congrFun h x) ()
    rw [← h', opCoordsOf_opOf]
    simp [siteUnitVec, Matrix.mul_apply]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hcol]
  rw [← (siteIdxEquiv (parity := parity) U).symm.sum_comp, Fintype.sum_prod_type]
  simp only [siteIdxEquiv, Equiv.coe_fn_symm_mk]
  unfold opCoordsOf
  simp only [Matrix.of_apply, Matrix.mul_apply, opOf_siteUnitVec, rowOf_siteIdx, colOf_siteIdx, ite_mul, zero_mul]
  rw [Matrix.trace, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  set σ := sgn ℂ (spinorDensity.signExp (siteIdx (parity := parity) r c))
  have hin : ∀ x, (∑ x₁, if x = r ∧ x₁ = c then σ * X x₁ c else 0) = if x = r then σ * X c c else 0 := by
    intro x
    by_cases hx : x = r
    · subst hx
      simp
    · simp [hx]
  simp only [hin, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.diag_apply]
  calc σ * (X r r * (σ * X c c)) = X r r * X c c * (σ * σ) := by ring
    _ = X r r * X c c := by rw [sgn_mul_self_one, mul_one]

end SiteMul

end VerificationData


/-! ## The corner projection as an actual endomorphism -/

namespace PhaseComp

open VerificationData (leftMulMat rightMulMat leftMulMat_mul_rightMulMat_idem trace_leftMulMat_mul_rightMulMat)
open VerShared (opCoords classAverageOp classAverageOp_idem)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- The fibre of the left multiplication by a state with operator `X` is the left multiplication by `X` in site
coordinates. -/
theorem ω_lmulMor {U : List (Fin V.pieces)} (hU : C.LiveWord U) (p : C.NMor [] U)
    {X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hp : p.ω = opCoords U X) :
    (lmulMor C U p).ω = leftMulMat (parity := V.parity) U X := by
  show ((NMor.wordMul C U).comp (p.tensor (NMor.id C U))).ω = _
  rw [NMor.ω_comp, NMor.ω_tensor, hp, NMor.ω_id U hU, NMor.ω_wordMul_eq U hU]
  ext y x
  rfl

/-- The fibre of the right multiplication by a state with operator `X` is the right multiplication by `X` in site
coordinates. -/
theorem ω_rmulMor {U : List (Fin V.pieces)} (hU : C.LiveWord U) (p : C.NMor [] U)
    {X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hp : p.ω = opCoords U X) :
    (rmulMor C U p).ω = rightMulMat (parity := V.parity) U X := by
  unfold rmulMor
  rw [NMor.ω_castSrc, NMor.ω_comp, NMor.ω_tensor, hp, NMor.ω_id U hU, NMor.ω_wordMul_eq U hU]
  ext y x
  simp only [Matrix.submatrix_apply, _root_.id, rightMulMat, Matrix.of_apply]
  rw [cast_site_append_nil_symm (S := pieceSites V.spin V.parity) U _ x]
  rfl

/-- **The fibre of `P_D` is the product of the left and the right multiplication by the operator of `D`.** -/
theorem ω_corMor {U : List (Fin V.pieces)} (hU : C.LiveWord U) (D : C.NMor [] U)
    {X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hD : D.ω = opCoords U X) :
    (corMor C U D).ω = leftMulMat (parity := V.parity) U X * rightMulMat U X := by
  have hl : (lmulMor C U D).ω =
      (NMor.wordMul C U).ω * siteKron D.ω (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) U U) := by
    show ((NMor.wordMul C U).comp (D.tensor (NMor.id C U))).ω = _
    rw [NMor.ω_comp, NMor.ω_tensor, NMor.ω_id U hU]
  have hc : (corMor C U D).ω = (NMor.wordMul C U).ω * siteKron D.ω (rmulMor C U D).ω := by
    show ((NMor.wordMul C U).comp (D.tensor (rmulMor C U D))).ω = _
    rw [NMor.ω_comp, NMor.ω_tensor]
  rw [← ω_lmulMor hU D hD, ← ω_rmulMor hU D hD]
  calc (corMor C U D).ω = (NMor.wordMul C U).ω * siteKron D.ω (rmulMor C U D).ω := hc
    _ = (NMor.wordMul C U).ω * (siteKron D.ω (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) U U) *
          siteKron (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) [] []) (rmulMor C U D).ω) := by
        rw [siteKron_mul_siteKron_gen, Matrix.mul_one, Matrix.one_mul]
    _ = (NMor.wordMul C U).ω * siteKron D.ω (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) U U) *
          siteKron (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) [] []) (rmulMor C U D).ω :=
        (Matrix.mul_assoc _ _ _).symm
    _ = (lmulMor C U D).ω * (rmulMor C U D).ω := by
        rw [hl, VerificationData.siteKron_one_nil_left]

/-- **`P_D` is idempotent for an idempotent operator of `D`**, by the faithfulness of `ω` on actual maps. -/
theorem corMor_idem {U : List (Fin V.pieces)} (hU : C.LiveWord U) (D : C.NMor [] U)
    {X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hD : D.ω = opCoords U X) (hX : X * X = X) :
    (corMor C U D).comp (corMor C U D) = corMor C U D :=
  NMor.ω_injective (by rw [NMor.ω_comp, ω_corMor hU D hD]; exact leftMulMat_mul_rightMulMat_idem U X hX)

/-- **The fibre of `P_D` has rank `(rank X)²`** for an idempotent operator `X` of `D`: its trace is `(tr X)²`. -/
theorem rank_ω_corMor {U : List (Fin V.pieces)} (hU : C.LiveWord U) (D : C.NMor [] U)
    {X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hD : D.ω = opCoords U X) (hX : X * X = X) :
    (corMor C U D).ω.rank = X.rank ^ 2 := by
  classical
  have h1 := trace_eq_rank_of_idem _ (leftMulMat_mul_rightMulMat_idem (parity := V.parity) U X hX)
  have h2 := trace_eq_rank_of_idem X hX
  rw [trace_leftMulMat_mul_rightMulMat, h2] at h1
  rw [ω_corMor hU D hD]
  exact_mod_cast h1.symm

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

omit [Fintype Cl] in
/-- **The rank of the corner projection of the neutral representation** (Section 15): for the corner
state `D` of a class map on a word of read pieces, given the rank of the idempotent actual endomorphisms of neutral
words (`rank (atUnit P) = rank ω(P) · dim (e R)`), the corner
projection `X ↦ D X D` has rank `(rank X)² · dim (e R)` for the class average `X`. -/
theorem rank_cor_corner (hA : A.Laws)
    (hNR : ∀ {U : List (Fin V.pieces)}, C.LiveWord U →
      ∀ P : C.NMor U U, P.comp P = P → (atUnit (R.regAlgebra laws) P.1).rank = P.ω.rank * (R.leftMul C.comp).rank)
    {U : List (Fin V.pieces)} (hU : C.LiveWord U)
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    ((neutralRep C).cor U D.1).rank = (V.classAverageOp U cls).rank ^ 2 * (R.leftMul C.comp).rank := by
  calc ((neutralRep C).cor U D.1).rank = (atUnit (R.regAlgebra laws) (corMor C U D).1).rank :=
        congrArg Matrix.rank (cor_eq_atUnit_corMor hA U D)
    _ = (corMor C U D).ω.rank * (R.leftMul C.comp).rank :=
        hNR hU _ (corMor_idem hU D hD (classAverageOp_idem U cls hcls))
    _ = _ := by rw [rank_ω_corMor hU D hD (classAverageOp_idem U cls hcls)]

/-- **The rank of the corner projection of the neutral representation is polynomial in the length of the word**
(Lemma 15.24): `rank ≤ ((2 (|U| + 1)^d)^{|C|})² dim (e R)`, by the fibre bound. -/
theorem rank_cor_corner_poly (hA : A.Laws)
    (hNR : ∀ {U : List (Fin V.pieces)}, C.LiveWord U →
      ∀ P : C.NMor U U, P.comp P = P → (atUnit (R.regAlgebra laws) P.1).rank = P.ω.rank * (R.leftMul C.comp).rank)
    {U : List (Fin V.pieces)} (hU : C.LiveWord U)
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) (d : ℕ) (hd : ∀ i, V.spin (U.get i) ≤ d) :
    ((neutralRep C).cor U D.1).rank ≤ ((2 * (U.length + 1) ^ d) ^ Fintype.card Cl) ^ 2 * (R.leftMul C.comp).rank := by
  rw [rank_cor_corner hA hNR hU cls hcls D hD]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (VerShared.fibreRankBound U Cl cls d hcls hd) 2)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
