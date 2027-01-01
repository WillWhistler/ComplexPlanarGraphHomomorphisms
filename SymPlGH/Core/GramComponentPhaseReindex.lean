module

public import SymPlGH.Core.GramComponentReindex
public import SymPlGH.Core.GramComponentTopProjector

/-!
# Changing the colour numbering of a unit Gram chart
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core.GramComponentPhaseChart

open scoped Classical Matrix

variable {X X' I : Type} [Fintype X] [Fintype X'] {H : Matrix X X ℂ}
    (C : GramComponentPhaseChart H I) (e : X' ≃ X)

/-- The unit chart in another physical colour numbering. -/
def reindex : GramComponentPhaseChart (H.submatrix e e) I where
  component := C.component ∘ e
  onto := C.onto.comp e.surjective
  phase := C.phase ∘ e
  unitPhase x := C.unitPhase (e x)
  phased x y := C.phased (e x) (e y)
  support x y := C.support (e x) (e y)
  cap := C.cap
  positiveCap := C.positiveCap
  rowCap x := (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans (C.rowCap (e x))

omit [Fintype X'] in
/-- The component top projection is unchanged by rewriting the Gram matrix. -/
theorem componentTopProjection_transport {H' : Matrix X X ℂ} (changeGram : H = H') :
    (changeGram ▸ C : GramComponentPhaseChart H' I).componentTopProjection =
      C.componentTopProjection := by
  subst H'
  rfl

/-- The top projection of a reindexed component phase chart is the top projection of the original
    chart reindexed by `e`. -/
theorem reindex_topProjection {H' : Matrix X' X' ℂ} (relabel : H.submatrix e e = H') :
    (relabel ▸ C.reindex e : GramComponentPhaseChart H' I).componentTopProjection =
      C.componentTopProjection.submatrix e e := by
  subst H'
  rw [(C.reindex e).componentTopProjection_eq_weighted,C.componentTopProjection_eq_weighted]
  exact C.rowSumChart.reindex_weightedTopProjection e

end SymPlGH.Core.GramComponentPhaseChart
