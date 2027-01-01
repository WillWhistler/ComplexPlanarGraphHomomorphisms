module

public import SymPlGH.Evaluation.Odd.Record.LegsX.Fuse

/-!
# The adjoint expressions of the coupons of the fused datum

Lemma 15.23 (the norms and kernels are doubled diagrams: a term with its adjoint),
Lemma 15.23.

Every coupon of the fused datum (the fused leg-expanded datum closed under adjoints) has its adjoint as a coupon:
the first-block coupon `iota_out k iota_in^*` and the second-block coupon `iota_in k^* iota_out^*` are adjoint to each
other, and the fusion reads both on the same fused words. So every coupon `k` of the datum with rotations of the
fused datum that is a coupon of the fused datum has an expression with the adjoint value: the partner coupon
(`Grouping.fusedAdjoint`, `value_fusedAdjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Bend
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace Grouping

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : R.LegExpansion} (G : Grouping X)

/-- The coupon of the expanded datum adjoint to a coupon. -/
def partnerE (j : Fin (R.expandAdj X).coupons) : Fin (R.expandAdj X).coupons :=
  if h : j.val < R.signature.coupons then ⟨j.val + R.signature.coupons, expandAdj_lt' X ⟨j.val, h⟩⟩
  else ⟨j.val - R.signature.coupons, by
    have := j.2; change j.val < R.signature.coupons + R.signature.coupons at this; omega⟩

theorem partnerE_heq (hconj : ∀ z, R.conj (R.conj z) = z) (j : Fin (R.expandAdj X).coupons) :
    HEq ((R.expandAdj X).coupon (partnerE j)) (R.adj ((R.expandAdj X).coupon j)) := by
  obtain ⟨jv, hjv⟩ := j
  by_cases h : jv < R.signature.coupons
  · have hp : partnerE ⟨jv, hjv⟩ = ⟨jv + R.signature.coupons, expandAdj_lt' X ⟨jv, h⟩⟩ := by
      simp [partnerE, h]
    rw [hp]
    exact expandAdj_heq_adj X ⟨jv, h⟩
  · have hjv' : jv < R.signature.coupons + R.signature.coupons := hjv
    obtain ⟨m, rfl⟩ : ∃ m, jv = m + R.signature.coupons := ⟨jv - R.signature.coupons, by omega⟩
    have hm : m < R.signature.coupons := by omega
    have hp : partnerE ⟨m + R.signature.coupons, hjv⟩ = ⟨m, expandAdj_lt X ⟨m, hm⟩⟩ := by
      simp [partnerE, h]
    rw [hp]
    exact expandAdj_heq_adj' X hconj ⟨m, hm⟩

theorem partnerE_fuseIn (j : Fin (R.expandAdj X).coupons) :
    G.fuseData.couponIn (partnerE j) = G.fuseData.couponOut j := by
  obtain ⟨jv, hjv⟩ := j
  have hjv' : jv < R.signature.coupons + R.signature.coupons := hjv
  by_cases h : jv < R.signature.coupons
  · have h' : ¬ (jv + R.signature.coupons < R.signature.coupons) := by omega
    simp [partnerE, fuseData, h, h']
  · have h' : jv - R.signature.coupons < R.signature.coupons := by omega
    simp [partnerE, fuseData, h, h']

theorem partnerE_fuseOut (j : Fin (R.expandAdj X).coupons) :
    G.fuseData.couponOut (partnerE j) = G.fuseData.couponIn j := by
  obtain ⟨jv, hjv⟩ := j
  have hjv' : jv < R.signature.coupons + R.signature.coupons := hjv
  by_cases h : jv < R.signature.coupons
  · have h' : ¬ (jv + R.signature.coupons < R.signature.coupons) := by omega
    simp [partnerE, fuseData, h, h']
  · have h' : jv - R.signature.coupons < R.signature.coupons := by omega
    simp [partnerE, fuseData, h, h']

include G in
theorem partnerE_couponOut (j : Fin (R.expandAdj X).coupons) :
    (R.expandAdj X).couponOut (partnerE j) = (R.expandAdj X).couponIn j :=
  (FuseData.couponOut_flat G.fuseData _).symm.trans ((congrArg (flatWords G.fw) (G.partnerE_fuseOut j)).trans
    (FuseData.couponIn_flat G.fuseData j))

include G in
theorem partnerE_couponIn (j : Fin (R.expandAdj X).coupons) :
    (R.expandAdj X).couponIn (partnerE j) = (R.expandAdj X).couponOut j :=
  (FuseData.couponIn_flat G.fuseData _).symm.trans ((congrArg (flatWords G.fw) (G.partnerE_fuseIn j)).trans
    (FuseData.couponOut_flat G.fuseData j))

set_option backward.proofsInPublic true in
/-- The partner of a coupon of the fused datum, as a coupon of the signature of its datum with rotations. -/
def partnerIdx (k : Fin (G.fused.bendDatum G.fused_dual_dual).signature.coupons) (hk : k.val < G.fused.coupons) :
    Fin (G.fused.bendDatum G.fused_dual_dual).signature.coupons :=
  ⟨(partnerE ⟨k.val, hk⟩).val, by
    have := (partnerE (X := X) ⟨k.val, hk⟩).2
    show _ < (R.expandAdj X).coupons + (R.expandAdj X).coupons + G.n + G.n
    omega⟩

theorem partnerIdx_lt (k : Fin (G.fused.bendDatum G.fused_dual_dual).signature.coupons) (hk : k.val < G.fused.coupons) :
    (G.partnerIdx k hk).val < G.fused.coupons := (partnerE (X := X) ⟨k.val, hk⟩).2

theorem bend_couponIn_lt (j : Fin (G.fused.bendDatum G.fused_dual_dual).signature.coupons) (hj : j.val < G.fused.coupons) :
    (G.fused.bendDatum G.fused_dual_dual).signature.input j = G.fuseData.couponIn ⟨j.val, hj⟩ := by
  rw [signature_input_lt j (show j.val < (G.fused.bendDatum G.fused_dual_dual).coupons by
    show j.val < G.fused.coupons + G.fused.coupons; omega)]
  simp only [bendDatum, hj, dite_true]

theorem bend_couponOut_lt (j : Fin (G.fused.bendDatum G.fused_dual_dual).signature.coupons) (hj : j.val < G.fused.coupons) :
    (G.fused.bendDatum G.fused_dual_dual).signature.output j = G.fuseData.couponOut ⟨j.val, hj⟩ := by
  rw [signature_output_lt j (show j.val < (G.fused.bendDatum G.fused_dual_dual).coupons by
    show j.val < G.fused.coupons + G.fused.coupons; omega)]
  simp only [bendDatum, hj, dite_true]

/-- The entries of a coupon of the fused datum in the signature of its datum with rotations. -/
theorem bend_signatureMat_lt (j : Fin (G.fused.bendDatum G.fused_dual_dual).signature.coupons)
    (hj : j.val < G.fused.coupons)
    (y : WordIdx G.fuseData.dim ((G.fused.bendDatum G.fused_dual_dual).signature.output j))
    (x : WordIdx G.fuseData.dim ((G.fused.bendDatum G.fused_dual_dual).signature.input j)) :
    (G.fused.bendDatum G.fused_dual_dual).signatureMat j y x =
      (R.expandAdj X).coupon ⟨j.val, hj⟩
        (G.fuseData.couponOutIdx ⟨j.val, hj⟩ (cast (congrArg (WordIdx G.fuseData.dim) (G.bend_couponOut_lt j hj)) y))
        (G.fuseData.couponInIdx ⟨j.val, hj⟩ (cast (congrArg (WordIdx G.fuseData.dim) (G.bend_couponIn_lt j hj)) x)) := by
  have hj2 : j.val < (G.fused.bendDatum G.fused_dual_dual).coupons := by
    show j.val < G.fused.coupons + G.fused.coupons; omega
  refine (signatureMat_lt_apply (R := G.fused.bendDatum G.fused_dual_dual) j hj2 y x).trans ?_
  refine (entry_of_heq (G.fused.bendDatum_coupon_heq_lt G.fused_dual_dual ⟨j.val, hj2⟩ hj)
    (congrArg (WordIdx G.fuseData.dim) (by simp [bendDatum, hj]))
    (congrArg (WordIdx G.fuseData.dim) (by simp [bendDatum, hj])) _ _).trans ?_
  change (R.expandAdj X).coupon ⟨j.val, hj⟩ (G.fuseData.couponOutIdx ⟨j.val, hj⟩ _)
    (G.fuseData.couponInIdx ⟨j.val, hj⟩ _) = _
  congr 2 <;> exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))

/-- **The expression with the adjoint value of a coupon of the fused datum**: its partner coupon. -/
def fusedAdjoint (k : Fin (G.fused.bendDatum G.fused_dual_dual).signature.coupons) (hk : k.val < G.fused.coupons) :
    Expr (G.fused.bendDatum G.fused_dual_dual).signature ((G.fused.bendDatum G.fused_dual_dual).signature.output k)
      ((G.fused.bendDatum G.fused_dual_dual).signature.input k) :=
  castExpr ((G.bend_couponIn_lt _ (G.partnerIdx_lt k hk)).trans
      ((G.partnerE_fuseIn ⟨k.val, hk⟩).trans (G.bend_couponOut_lt k hk).symm))
    ((G.bend_couponOut_lt _ (G.partnerIdx_lt k hk)).trans
      ((G.partnerE_fuseOut ⟨k.val, hk⟩).trans (G.bend_couponIn_lt k hk).symm))
    (Expr.coupon (G.partnerIdx k hk))

theorem idx_symm_heq {W W' : List (Fin G.n)} (h : W = W') {a : WordIdx G.fuseData.dim W}
    {b : WordIdx G.fuseData.dim W'} (hab : HEq a b) :
    HEq ((G.fuseData.idx W).symm a) ((G.fuseData.idx W').symm b) := by
  subst h; cases hab; rfl

/-- **The partner coupon has the adjoint value** (Section 15). -/
theorem value_fusedAdjoint (hconj : ∀ z, R.conj (R.conj z) = z)
    (k : Fin (G.fused.bendDatum G.fused_dual_dual).signature.coupons) (hk : k.val < G.fused.coupons) :
    Expr.value G.fuseData.dim (G.fused.bendDatum G.fused_dual_dual).signatureMat (G.fusedAdjoint k hk) =
      (G.fused.bendDatum G.fused_dual_dual).adj ((G.fused.bendDatum G.fused_dual_dual).signatureMat k) := by
  ext y x
  unfold fusedAdjoint
  erw [value_castExpr]
  change (G.fused.bendDatum G.fused_dual_dual).signatureMat (G.partnerIdx k hk) _ _ = R.conj _
  erw [G.bend_signatureMat_lt _ (G.partnerIdx_lt k hk)]
  refine Eq.trans ?_ (congrArg R.conj (G.bend_signatureMat_lt k hk x y)).symm
  refine (entry_of_heq (partnerE_heq hconj ⟨k.val, hk⟩)
    (congrArg (WordIdx (R.expandAdj X).letterDim) (partnerE_couponOut G ⟨k.val, hk⟩))
    (congrArg (WordIdx (R.expandAdj X).letterDim) (partnerE_couponIn G ⟨k.val, hk⟩)) _ _).trans ?_
  have hOut : ∀ (c : Fin (R.expandAdj X).coupons) (z : WordIdx G.fuseData.dim (G.fuseData.couponOut c)),
      HEq (G.fuseData.couponOutIdx c z) ((G.fuseData.idx (G.fuseData.couponOut c)).symm z) :=
    fun _ _ => cast_heq _ _
  have hIn : ∀ (c : Fin (R.expandAdj X).coupons) (z : WordIdx G.fuseData.dim (G.fuseData.couponIn c)),
      HEq (G.fuseData.couponInIdx c z) ((G.fuseData.idx (G.fuseData.couponIn c)).symm z) :=
    fun _ _ => cast_heq _ _
  show R.conj _ = R.conj _
  congr 1
  congr 1
  · refine eq_of_heq ((cast_heq _ _).trans ((hOut _ _).trans ?_))
    refine HEq.trans ?_ (hIn _ _).symm
    refine G.idx_symm_heq (G.partnerE_fuseOut ⟨k.val, hk⟩) ?_
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
  · refine eq_of_heq ((cast_heq _ _).trans ((hIn _ _).trans ?_))
    refine HEq.trans ?_ (hOut _ _).symm
    refine G.idx_symm_heq (G.partnerE_fuseIn ⟨k.val, hk⟩) ?_
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)

end Grouping

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
