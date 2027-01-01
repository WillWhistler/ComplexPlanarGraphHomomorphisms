module

public import SymPlGH.Algebra.SuperStar.CentreColumn

/-!
# The trace of the separability operator counts the graded blocks (Lemma 15.17)

See Lemma 15.17.

For a special finite `*`-superalgebra `A` (`m mᴴ = 1`) with its graded blocks `z_l` (`EvenBlocks`), the separability
operator is a projection onto the even centre (`sep_evenCentral`, `sep_mulVec_evenCentral`), and the even centre is
spanned by the block units, which are linearly independent (`EvenBlocks.linearIndependent`). So the separability
operator is a projection onto the span of the block units (`EvenBlocks.isProj_sep`), and its trace is the number of
blocks (`EvenBlocks.trace_sep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open _root_.Matrix

variable {A : FinSuperStarAlgebra}

namespace EvenBlocks

variable (Z : A.EvenBlocks)

/-- **The block units are linearly independent**: they are nonzero orthogonal idempotents. -/
theorem linearIndependent : LinearIndependent ℂ Z.z := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h := congrArg (A.mul (Z.z k)) hc
  rw [mul_sum] at h
  simp only [mul_smul, Z.orth, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [mul_zero] at h
  by_contra hne
  exact Z.ne k (by simpa [hne] using h)

variable (hsp : A.m * A.mᴴ = 1)
include hsp

/-- **The separability operator is a projection onto the span of the block units.** -/
theorem isProj_sep : LinearMap.IsProj (Submodule.span ℂ (Set.range Z.z)) (Matrix.toLin' A.sep) where
  map_mem x := by
    obtain ⟨c, hc⟩ := Z.span _ (sep_evenCentral x)
    rw [Matrix.toLin'_apply, hc]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  map_id x hx := by
    rw [Matrix.toLin'_apply]
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact sep_mulVec_evenCentral hsp (Z.central l)
    | zero => exact mulVec_zero _
    | add y y' _ _ hy hy' => rw [mulVec_add, hy, hy']
    | smul a y _ hy => rw [mulVec_smul, hy]

/-- **The trace of the separability operator is the number of graded blocks** (Lemma 15.17). -/
theorem trace_sep : A.sep.trace = (Z.r : ℂ) := by
  rw [← Matrix.trace_toLin'_eq, (Z.isProj_sep hsp).trace, finrank_span_eq_card Z.linearIndependent,
    Fintype.card_fin]

end EvenBlocks

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
