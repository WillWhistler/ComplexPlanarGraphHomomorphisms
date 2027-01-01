module

public import SymPlGH.Problem.PinnedTwinMoments
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryClosedValue

/-!
# A discarded fibre at an interior or a terminal

A legal interior word leaves (m) discarded colours. At a terminal
the pin selects one physical colour and retains the residual phase
of its original degree.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open

open scoped Classical BigOperators

noncomputable section

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The residual gauge of a colour: its gauge divided by the phase of its retained colour. -/
def residualGauge (side : Bool) (i : Fin q) : P.field.K :=
  D.gauge side i / D.phase side (D.retained side i)

/-- Residual gauges are nonzero. -/
theorem residualGauge_ne_zero (side : Bool) (i : Fin q) : residualGauge D side i ≠ 0 := by
  apply div_ne_zero _ (D.phase_ne_zero side (D.retained side i))
  intro zero
  have root := (D.powered.onShore side).leftRoot i
  change D.gauge side i ^ D.period.twoPeriod = 1 at root
  rw [zero,zero_pow D.period.twoPeriod_pos.ne'] at root
  exact zero_ne_one root

include D in
/-- The discarded count is nonzero in the field. -/
theorem discardedCount_ne_zero : (m : P.field.K) ≠ 0 := by
  intro zero
  have vanished : (m : ℂ) = 0 :=
    by simpa only [map_natCast,map_zero] using congrArg P.field.complexEmbedding zero
  exact Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (D.reference false).isLt).ne' vanished

/-- The scale at a pinned vertex: the residual gauge to the degree divided by `m`, and one when
    unpinned. -/
def pinScale (side : Bool) (degree : ℕ) (pin : Option (Fin q)) : P.field.K :=
  (pin.map (fun i => residualGauge D side i ^ degree / (m : P.field.K))).getD 1

private theorem gauge_power (side : Bool) (colour : Fin q) (degree : ℕ) :
    D.gauge side colour ^ degree =
      D.phase side (D.retained side colour) ^ degree * residualGauge D side colour ^ degree := by
  rw [← mul_pow,residualGauge,mul_div_cancel₀]
  exact D.phase_ne_zero side (D.retained side colour)

/-- The numerator at a terminal is the residual gauge. The denominator
only compensates the common factor (m) inserted at all host vertices. -/
theorem fibre_read (side : Bool) (degree : ℕ) (marks : List (ShoreMark P side))
    (pin : Option (Fin q)) (x : Fin n)
    (legal : pin = none →
      EffectiveProduct.markGrade R side marks ≡ degree [MOD D.projectedOrder side])
    (bare : pin ≠ none → marks = []) :
    (∑ i : Fin q, if D.retained side i = x then
      ((marks.map (fun mark => D.attachedMarkValue side mark i)).prod * pinIndicator pin i) * D.gauge side i ^ degree else 0) =
      ((m : P.field.K) * (D.wordScale side marks : P.field.K) * pinScale D side degree pin) *
        ((D.projectedWordValue side marks x * pinIndicator (pin.map (D.retained side)) x) *
          D.phase side x ^ degree) := by
  cases pin with
  | none =>
    have read (i : Fin q) :
        (marks.map (fun mark => D.attachedMarkValue side mark i)).prod * D.gauge side i ^ degree =
          (D.wordScale side marks : P.field.K) * D.phase side (D.retained side i) ^ degree *
            D.projectedWordValue side marks (D.retained side i) :=
      (mul_comm _ _).trans (D.attached_word_read side marks i degree (legal rfl))
    simp only [pinIndicator,Option.map_none,pinScale,Option.getD_none,mul_one,read]
    rw [sum_retained_fibre (D.powered.onShore side).rowNumber
      (fun y => (D.wordScale side marks : P.field.K) * D.phase side y ^ degree * D.projectedWordValue side marks y)]
    ring
  | some colour =>
    have empty := bare (by simp)
    subst marks
    rw [Finset.sum_eq_single colour]
    · by_cases equal : D.retained side colour = x
      · subst x
        simp only [pinIndicator,ite_true,wordScale,projectedWordValue,
          List.map_nil,List.prod_nil,Nat.cast_one,pinScale,Option.map_some,Option.getD_some,one_mul,mul_one]
        have live := discardedCount_ne_zero D
        rw [mul_div_cancel₀ _ live, gauge_power D]
        ring
      · simp [equal,Ne.symm equal,pinIndicator]
    · intro other _ different
      simp [pinIndicator,different]
    · simp

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open
