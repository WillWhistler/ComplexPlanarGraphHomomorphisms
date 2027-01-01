module

public import SymPlGH.Structure.Primary.SheetRays
public import SymPlGH.Paper.OpeningPeriod

/-!
# Finite type gives finitely many lines at any period

Lemma 9.1 at any period. Let `B` be a bipartite twinned
Hadamard matrix of finite type, read through a periodic lift `L`, and let `D`
be the dephased completion data of the lift at an exponent `h`. The library
proves that the normalized completed palette of `D` has finitely many
unmarked rays at every boundary word when `h` is a multiple of the full
period of the lift (`finite_unmarkedNormalizedRays_of_lift`).

The proof uses of `h` only that the core entries of the lift are `h`th roots
of unity and that `h ≥ 2`. Both hold at every period of the presentation
(`PeriodicLift.IsPeriod`: even, positive, killing every phase and every core
entry), so the conclusion holds at every period
(`finite_unmarkedNormalizedRays_of_lift_of_isPeriod`). Every positive multiple
of the full period is a period (`PeriodicLift.isPeriod_of_period_dvd`), so the
library statement is the special case.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Structure.Primary
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r : ℕ}

/-- Every positive multiple of the full period of a lift is a period. -/
theorem _root_.SymPlGH.Assembly.PeriodicLift.isPeriod_of_period_dvd {D : Fin l → Fin r → ℂ}
    (L : SymPlGH.Assembly.PeriodicLift D) {h : ℕ} (hpos : 0 < h) (hdiv : L.period ∣ h) :
    L.IsPeriod h where
  pos := hpos
  even := even_iff_two_dvd.mpr (L.isPeriod_period.even.two_dvd.trans hdiv)
  rowPhase_pow x := L.period_dvd_rowPhase x hdiv
  colPhase_pow y := by
    obtain ⟨k, rfl⟩ := hdiv
    rw [pow_mul, L.colPhase_pow_period, one_pow]
  core_pow a b := by
    obtain ⟨k, rfl⟩ := hdiv
    rw [pow_mul, L.core_pow_period, one_pow]

/-- **Finite type gives finitely many lines, at any period.** For a sorted
edge `B` of finite raw type with a periodic lift `L`, and any period `h` of
the lift (even, positive, every phase and core entry an `h`th root of unity),
let `D` be completion data with period and coupon exponent `h`, the classes of
the lift, `B = κ · (leftPhase · core · rightPhase)` with `κ ≠ 0`, and a core
that is the lift core up to `h`th roots of unity on the rows and the columns.
Then at every boundary word the unmarked rays of the normalized completed
palette are finite. -/
theorem finite_unmarkedNormalizedRays_of_lift_of_isPeriod {B : Fin l → Fin r → F.K}
    (L : SymPlGH.Assembly.PeriodicLift fun x y => F.complexEmbedding (B x y))
    (frt : SortedFRT (Matrix.of B)) {h : ℕ} (hper : L.IsPeriod h)
    (D : TwinPhaseCompletionData F l r L.order L.order) (κ : F.K)
    (period : D.period = h) (coupon : D.couponExponent = h)
    (left : D.leftClass = L.rowClass) (right : D.rightClass = L.colClass) (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    (gauge : ∃ ρ σ : Fin L.order → ℂ, (∀ a, ρ a ^ h = 1) ∧ (∀ b, σ b ^ h = 1) ∧
      ∀ a b, F.complexEmbedding (D.core a b) = ρ a * L.core a b * σ b)
    {n : ℕ} (word : Fin n → Bool) :
    (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite := by
  obtain ⟨ρ, σ, hρ, hσ, read⟩ := gauge
  obtain ⟨periodic, rows, columns⟩ :=
    coreLaws_of_gauge hper.pos D.core L.core L.hadamard hper.core_pow ρ σ hρ hσ read
  have wide : 2 ≤ h := hper.two_le
  subst period
  exact D.finite_unmarkedNormalizedRays_of_sortedFRT live scaled frt coupon wide L.order_pos
    L.rowSize_pos L.colSize_pos (fun i => by rw [left]; exact L.row_card i)
    (fun j => by rw [right]; exact L.col_card j) periodic rows columns word

/-- The library statement at a multiple of the full period, recovered from
the statement at any period. -/
example {B : Fin l → Fin r → F.K}
    (L : SymPlGH.Assembly.PeriodicLift fun x y => F.complexEmbedding (B x y))
    (frt : SortedFRT (Matrix.of B)) {h : ℕ} (hpos : 0 < h) (hdiv : L.period ∣ h)
    (D : TwinPhaseCompletionData F l r L.order L.order) (κ : F.K)
    (period : D.period = h) (coupon : D.couponExponent = h)
    (left : D.leftClass = L.rowClass) (right : D.rightClass = L.colClass) (live : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    (gauge : ∃ ρ σ : Fin L.order → ℂ, (∀ a, ρ a ^ h = 1) ∧ (∀ b, σ b ^ h = 1) ∧
      ∀ a b, F.complexEmbedding (D.core a b) = ρ a * L.core a b * σ b)
    {n : ℕ} (word : Fin n → Bool) :
    (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite :=
  finite_unmarkedNormalizedRays_of_lift_of_isPeriod L frt (L.isPeriod_of_period_dvd hpos hdiv)
    D κ period coupon left right live scaled gauge word

end SymPlGH.TwoSorted.TwinPhaseCompletionData
