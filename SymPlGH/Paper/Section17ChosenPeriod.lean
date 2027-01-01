module

public import SymPlGH.Paper.OpeningPeriod

/-! Select an arbitrary full period on the same lift. -/

@[expose] public section

noncomputable section

namespace SymPlGH.Assembly

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D) {ℓ : ℕ}
  (h : L.toPeriodicLift.IsPeriod ℓ)

/-- Keep the complete lift data and take the specified common period. -/
def OrdinaryLift.atFullPeriod (h : L.toPeriodicLift.IsPeriod ℓ) : OrdinaryLift D := by
  refine { L with fullPeriod := some ⟨ℓ, ?_, h.even, h.rowPhase_pow, h.colPhase_pow, h.core_pow⟩ }
  obtain ⟨k, hk⟩ := h.even
  have := h.pos
  omega

@[simp] theorem OrdinaryLift.atFullPeriod_period (h : L.toPeriodicLift.IsPeriod ℓ) :
    (L.atFullPeriod h).period = ℓ := rfl

/-- The presentation, dimension, classes, phases and matrix are unchanged. -/
theorem OrdinaryLift.atFullPeriod_data (h : L.toPeriodicLift.IsPeriod ℓ) :
    (L.atFullPeriod h).scale = L.scale ∧ (L.atFullPeriod h).order = L.order ∧
    (L.atFullPeriod h).rowSize = L.rowSize ∧ (L.atFullPeriod h).colSize = L.colSize ∧
    (L.atFullPeriod h).rowPhase = L.rowPhase ∧ (L.atFullPeriod h).colPhase = L.colPhase ∧
    (L.atFullPeriod h).rowClass = L.rowClass ∧ (L.atFullPeriod h).colClass = L.colClass ∧
    (L.atFullPeriod h).core = L.core :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SymPlGH.Assembly

