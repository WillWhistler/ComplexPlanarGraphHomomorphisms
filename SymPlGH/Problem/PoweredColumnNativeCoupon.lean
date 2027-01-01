module

public import SymPlGH.Problem.PoweredColumnCycle

/-!
# Native coupon for a powered column class

The two terminal degrees and both private centre degrees equal the
power times the common period. The coupon therefore uses empty field
words. Its exact-field table is a fixed scalar times the class indicator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open scoped Classical Matrix

/-- The powered-column square as a literal neutral return on the
shore of its two exposed terminals. -/
def poweredColumnNativeCoupon {q r : ℕ} (P : Presentation r q)
    (R : ResiduePalette P) (power period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period) :
    NativeNeutralReturn P R true where
  Private := PoweredColumnCyclePrivate
  Edges := (Fin (power * (period - 1)) ⊕ Fin power) ⊕ (Fin power ⊕ Fin (power * (period - 1)))
  privateFinite := inferInstance
  edgeFinite := inferInstance
  graph := poweredColumnCycle power period
  typed := poweredColumnCycleTyped power period
  planar := poweredColumnCycle_planarEdgeGadget power period
  left := fun _ => []
  right := fun _ => []
  neutral := (poweredColumnCycle_residue R power period positive leftPeriod rightPeriod).1
  legal := (poweredColumnCycle_residue R power period positive leftPeriod rightPeriod).2

/-- The native table has the class indicator with its exact scalar
in the original presentation field. The powered-column pairings
are taken on the full, physically present colour sets. -/
theorem poweredColumnNativeCoupon_table {q r : ℕ} {W : Type} (P : Presentation r q)
    (R : ResiduePalette P) (power period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (H : Matrix (Fin q) (Fin r) ℂ)
    (read : ∀ i x, P.field.complexEmbedding (P.block x i) = H i x)
    (torsion : ∀ i x, H i x ^ period = 1)
    (classOf : Fin r → W)
    (proportional : ∀ x y, classOf x = classOf y →
      ∃ u : ℂ, u ∈ unitary ℂ ∧ ∀ i, H i y ^ power = u * H i x ^ power)
    (orthogonal : ∀ x y, classOf x ≠ classOf y → poweredColumnPairing H power x y = 0)
    (x y : Fin r) :
    (poweredColumnNativeCoupon P R power period positive leftPeriod rightPeriod).table x y =
      if classOf x = classOf y then (q : P.field.K) ^ 2 else 0 := by
  let A : Matrix (Fin q) (Fin r) P.field.K := fun i x => P.block x i
  have physical : (poweredColumnNativeCoupon P R power period positive leftPeriod rightPeriod).table x y =
      (poweredColumnCycleTyped power period).privateMarkedPhysicalSum A (fun _ _ => 1)
        (.inr x) (.inr y) := by
    have weight : ShoreTyped.privateMarkWeight P
        (fun _ : PoweredColumnCyclePrivate => []) (fun _ => []) = (fun _ _ => 1) := by
      funext v a
      cases a <;> rfl
    change (poweredColumnCycleTyped power period).privateMarkedPhysicalSum A
      (ShoreTyped.privateMarkWeight P (fun _ : PoweredColumnCyclePrivate => []) (fun _ => []))
      (.inr x) (.inr y) = _
    rw [weight]
  apply P.field.complexEmbedding.injective
  rw [physical]
  have image := poweredColumnCycle_embed_eq_classIndicator P.field.complexEmbedding A H read
    power period positive torsion classOf proportional orthogonal x y
  rw [image, Fintype.card_fin]
  by_cases same : classOf x = classOf y
  · rw [ite_eq_left same, ite_eq_left same, map_pow, map_natCast]
  · rw [ite_eq_right same, ite_eq_right same, map_zero]

end SymPlGH.TwoSorted
