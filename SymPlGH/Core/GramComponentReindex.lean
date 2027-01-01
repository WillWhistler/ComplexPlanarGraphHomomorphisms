module

public import SymPlGH.Core.GramComponentWeightedProjector

/-!
# Reindexing weighted Gram charts

The component gauges and the top spectral projector are unchanged
under simultaneous row and column renumbering.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core.GramComponentRowSumChart

open scoped Classical Matrix

/-- Changing the numbering of the physical domain preserves the cap
and uses the same component set. -/
def reindex {X X' I : Type} [Fintype X] [Fintype X'] {H : Matrix X X ℂ}
    (C : GramComponentRowSumChart H I) (e : X' ≃ X) :
    GramComponentRowSumChart (H.submatrix e e) I where
  component := C.component ∘ e
  onto := C.onto.comp e.surjective
  gauge := C.gauge ∘ e
  gaugeLive x := C.gaugeLive (e x)
  kernel := C.kernel.submatrix e e
  nonnegative x y := C.nonnegative (e x) (e y)
  support x y := C.support (e x) (e y)
  read x y := C.read (e x) (e y)
  cap := C.cap
  positiveCap := C.positiveCap
  rowCap x := (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans (C.rowCap (e x))

variable {X X' I : Type} [Fintype X] [Fintype X'] {H : Matrix X X ℂ}
    (C : GramComponentRowSumChart H I) (e : X' ≃ X)

/-- Reindexing keeps the component energies. -/
theorem reindex_energy (i : I) : (C.reindex e).energy i = C.energy i := by
  unfold energy fibre
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Fintype.sum_equiv e
  intro x
  rfl

/-- Reindexing by `e` reindexes the weighted top projection by `e` on both sides. -/
theorem reindex_weightedTopProjection :
    (C.reindex e).weightedTopProjection = C.weightedTopProjection.submatrix e e := by
  ext x y
  change (if C.component (e y) = C.component (e x) then
      C.gauge (e x) * star (C.gauge (e y)) / ((C.reindex e).energy (C.component (e x)) : ℂ) else 0) =
    if C.component (e y) = C.component (e x) then
      C.gauge (e x) * star (C.gauge (e y)) / (C.energy (C.component (e x)) : ℂ) else 0
  rw [C.reindex_energy e]

end SymPlGH.Core.GramComponentRowSumChart
