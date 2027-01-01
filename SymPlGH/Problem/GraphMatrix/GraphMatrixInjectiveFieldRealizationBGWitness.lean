module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricSupportBGWitness

/-!
# Graph-matrix block conditions under an exact field realization

An injective field map preserves zero entries, hence support paths and
bipartiteness. A rank-two minor over the target field pulls back to a
nonzero minor over the source field. This lets a real numerical witness
be used with a supplied exact number-field presentation.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical

/-- A pointwise injective realization leaves the support component
of every root unchanged. -/
theorem symmetricSupportComponent_injectiveRealization
    {d : ℕ} {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (hf : Function.Injective f)
    (M : Fin d → Fin d → K) (N : Fin d → Fin d → L)
    (hmap : ∀ i j, f (M i j) = N i j)
    (root : Fin d) :
    symmetricSupportComponent N root =
      symmetricSupportComponent M root := by
  have hzero (i j : Fin d) : N i j = 0 ↔ M i j = 0 := by
    constructor
    · intro h
      apply hf
      simpa only [hmap i j, map_zero] using h
    · intro h
      simpa only [← hmap i j, h, map_zero]
  have hadj : SymmetricSupportAdj N =
      SymmetricSupportAdj M := by
    funext i j
    exact propext (not_congr (hzero i j))
  ext i
  change Relation.ReflTransGen
    (SymmetricSupportAdj N) root i ↔
    Relation.ReflTransGen (SymmetricSupportAdj M) root i
  rw [hadj]

end SymPlGH.Problem.GraphMatrix
