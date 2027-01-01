module

public import SymPlGH.Core.HermitianCutoffProjection

/-!
# Normalizing a Gram by its positive component cap

The normalized eigenvalues of a positive Gram lie in the unit
interval. Its cutoff at one is the original orthogonal projector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core.GramComponentRowSumChart

open scoped Classical Matrix ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] {H : Matrix X X ℂ}
    (C : GramComponentRowSumChart H I) {G : Matrix X X ℂ}

omit [DecidableEq X] in
/-- Undo the cap at the eigenvalue one. -/
theorem atOne_iff_atCap (scale : H = (C.cap : ℂ) • G) (v : X → ℂ) :
    G.mulVec v = v ↔ H.mulVec v = (C.cap : ℂ) • v := by
  have nonzero : (C.cap : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr C.positiveCap.ne'
  have actions : H.mulVec v = (C.cap : ℂ) • G.mulVec v :=
    (congrArg (fun M : Matrix X X ℂ => M.mulVec v) scale).trans (Matrix.smul_mulVec _ _ _)
  constructor
  · intro eigen
    exact actions.trans (congrArg ((C.cap : ℂ) • ·) eigen)
  · intro eigen
    have equal := actions.symm.trans eigen
    funext x
    exact mul_left_cancel₀ nonzero (congrFun equal x)

/-- The normalized eigenvalues are at most one. -/
theorem normalized_eigenvalues_le_one (scale : H = (C.cap : ℂ) • G)
    (psd : G.PosSemidef) (i : X) : psd.isHermitian.eigenvalues i ≤ 1 := by
  let h := psd.isHermitian
  let v : X → ℂ := ⇑(h.eigenvectorBasis i)
  have live : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)
  have eigen : G.mulVec v = (h.eigenvalues i : ℂ) • v := by
    exact (h.mulVec_eigenvectorBasis i).trans
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (h.eigenvalues i) v)
  have lifted : H.mulVec v = ((C.cap * h.eigenvalues i : ℝ) : ℂ) • v := by
    calc
      _ = ((C.cap : ℂ) • G).mulVec v := congrArg (fun M : Matrix X X ℂ => M.mulVec v) scale
      _ = _ := by rw [Matrix.smul_mulVec,eigen,smul_smul,Complex.ofReal_mul]
  have bound := C.norm_eigenvalue_le _ v live lifted
  rw [Complex.norm_of_nonneg (mul_nonneg C.positiveCap.le (psd.eigenvalues_nonneg i))] at bound
  by_contra! above
  have greater := mul_lt_mul_of_pos_left above C.positiveCap
  rw [mul_one] at greater
  exact (not_lt_of_ge bound) greater

/-- The cutoff projection at eigenvalue one is the weighted top projection. -/
theorem unitCutoff_eq_weightedTop (scale : H = (C.cap : ℂ) • G) (h : G.IsHermitian) :
    SymPlGH.hermitianCutoffProjection h 1 = C.weightedTopProjection := by
  apply C.weightedTopProjection_unique _ (SymPlGH.hermitianCutoffProjection_adjoint h 1)
  · intro v
    apply (C.atOne_iff_atCap scale _).mp
    simpa only [Complex.ofReal_one,one_smul] using SymPlGH.hermitianCutoffProjection_range h 1 v
  · intro v eigen
    apply SymPlGH.hermitianCutoffProjection_fix h 1
    simpa only [Complex.ofReal_one,one_smul] using (C.atOne_iff_atCap scale v).mpr eigen

end SymPlGH.Core.GramComponentRowSumChart
