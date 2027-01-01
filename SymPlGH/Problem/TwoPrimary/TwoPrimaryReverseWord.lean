module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryInducedPalette
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenFibre

/-!
# The whole-word datum in the two-primary chart

Every occurrence contributes its own support and grade. A source
word shares one odd colour across all its occurrences, so the
supports must intersect before the projected word can be used to
evaluate the original instance.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

noncomputable section

/-- The original unpowered interaction, including its discarded
block and both source gauges. -/
structure TwoPrimaryOriginalBlock {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : TwoPrimaryMarkLift (m := m) (n := n) P R) where
  oddBlock : Fin m → Fin m → P.field.K
  gauge : Bool → Fin q → P.field.K
  entry_read : ∀ i j, P.block i j =
    gauge false i *
      (oddBlock ((D.powered.onShore false).rowNumber i).1 ((D.powered.onShore true).rowNumber j).1 *
        D.powered.core (D.retained false i) (D.retained true j)) *
      gauge true j
  gauge_root : ∀ side i, gauge side i ^ D.period.fullPeriod = 1
  gauge_projection : ∀ side i, gauge side i ^ D.period.power = D.gauge side i

namespace TwoPrimaryMarkLift

open SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open (residualGauge residualGauge_ne_zero)

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The discarded component of a colour on a shore. -/
abbrev discarded (side : Bool) (i : Fin q) : Fin m :=
  ((D.powered.onShore side).rowNumber i).1

/-- The value of a word of marks at a colour: the product of the mark tables. -/
def sourceWordValue (P : Presentation q q) (side : Bool) (word : List (ShoreMark P side)) (i : Fin q) : P.field.K :=
  (word.map (fun mark => numberedMarkTable P side mark i)).prod

/-- The discarded colour must support every occurrence at this
one vertex. An empty word allows every discarded colour. -/
def WordAllows (side : Bool) (word : List (ShoreMark P side)) (a : Fin m) : Prop :=
  ∀ mark ∈ word, a ∈ D.discardedSupport side mark

private theorem mark_power_read (side : Bool) (mark : ShoreMark P side) (i : Fin q) :
    numberedMarkTable P side mark i ^ D.period.power *
      D.gauge side i ^ R.shoreGrade side mark =
        if D.discarded side i ∈ D.discardedSupport side mark then
          D.projectedField side mark (D.retained side i) * D.phase side (D.retained side i) ^ R.shoreGrade side mark
        else 0 := by
  let e := (D.powered.onShore side).rowNumber
  have index : e.symm ((e i).1,(e i).2) = i := e.symm_apply_apply i
  have read := D.fieldRead side mark (e i).1 (e i).2
  change _ ^ _ * D.gauge side (e.symm ((e i).1,(e i).2)) ^ _ = _ at read
  rw [index] at read
  simpa only [e,discarded,retained] using read

private theorem mark_normalized_power_read (side : Bool) (mark : ShoreMark P side) (i : Fin q) :
    numberedMarkTable P side mark i ^ D.period.power *
      residualGauge D side i ^ R.shoreGrade side mark =
        if D.discarded side i ∈ D.discardedSupport side mark then D.projectedField side mark (D.retained side i)
        else 0 := by
  let a := D.phase side (D.retained side i)
  let r := R.shoreGrade side mark
  have phase : a ^ r ≠ 0 := pow_ne_zero _ (D.phase_ne_zero side _)
  unfold residualGauge
  rw [div_pow,← mul_div_assoc,D.mark_power_read]
  by_cases live : D.discarded side i ∈ D.discardedSupport side mark
  · simp only [live,ite_true]
    exact mul_div_cancel_right₀ _ phase
  · simp [live]

/-- The normalized two-primary part of a whole mark word includes the
intersection of its discarded supports. -/
theorem word_normalized_power_read (side : Bool) (word : List (ShoreMark P side)) (i : Fin q) :
    sourceWordValue P side word i ^ D.period.power *
      residualGauge D side i ^ EffectiveProduct.markGrade R side word =
        if D.WordAllows side word (D.discarded side i) then
          D.projectedWordValue side word (D.retained side i)
        else 0 := by
  induction word with
  | nil => simp [sourceWordValue,EffectiveProduct.markGrade,WordAllows,projectedWordValue]
  | cons mark tail ih =>
    have step := D.mark_normalized_power_read side mark i
    have allowed :
        D.WordAllows side (mark :: tail) (D.discarded side i) ↔
          D.discarded side i ∈ D.discardedSupport side mark ∧ D.WordAllows side tail (D.discarded side i) := by
      simp [WordAllows]
    simp only [sourceWordValue,EffectiveProduct.markGrade,projectedWordValue,List.map_cons,
      List.prod_cons,List.sum_cons,mul_pow,pow_add] at ih ⊢
    calc
      _ = (numberedMarkTable P side mark i ^ D.period.power *
          residualGauge D side i ^ R.shoreGrade side mark) *
          (((tail.map (fun mark => numberedMarkTable P side mark i)).prod) ^ D.period.power *
            residualGauge D side i ^ (tail.map (R.shoreGrade side)).sum) := by ring
      _ = _ := by
        first | rw [step,ih] | (rw [step]; dsimp only; rw [ih])
        by_cases head : D.discarded side i ∈ D.discardedSupport side mark <;>
          by_cases rest : D.WordAllows side tail (D.discarded side i) <;> simp [allowed,head,rest]

/-- The exact zero test for the original word at a physical colour. -/
theorem sourceWordValue_zero_iff (side : Bool) (word : List (ShoreMark P side)) (i : Fin q) :
    sourceWordValue P side word i = 0 ↔
      ¬ D.WordAllows side word (D.discarded side i) ∨ D.projectedWordValue side word (D.retained side i) = 0 := by
  have read := D.word_normalized_power_read side word i
  have live := pow_ne_zero (EffectiveProduct.markGrade R side word) (residualGauge_ne_zero D side i)
  have powered := twoPrimaryProjection_zero_iff D.period.power_pos (sourceWordValue P side word i)
  rw [← powered, ← mul_eq_zero_iff_right live, read]
  by_cases allowed : D.WordAllows side word (D.discarded side i) <;> simp [allowed]

/-- The whole source table vanishes exactly when the discarded
supports have empty intersection or the retained product vanishes. -/
theorem sourceWordTable_zero_iff (side : Bool) (word : List (ShoreMark P side)) :
    (∀ i, sourceWordValue P side word i = 0) ↔
      (∀ a, ¬ D.WordAllows side word a) ∨ (∀ x, D.projectedWordValue side word x = 0) := by
  constructor
  · intro zero
    by_cases empty : ∀ a, ¬ D.WordAllows side word a
    · exact Or.inl empty
    · push Not at empty
      obtain ⟨a,allowed⟩ := empty
      right
      intro x
      let e := (D.powered.onShore side).rowNumber
      have read := (D.sourceWordValue_zero_iff side word (e.symm (a,x))).mp (zero _)
      simp only [discarded,retained,e,Equiv.apply_symm_apply] at read
      exact read.resolve_left (not_not_intro allowed)
  · rintro (empty | zero) i
    · exact (D.sourceWordValue_zero_iff side word i).mpr (Or.inl (empty _))
    · exact (D.sourceWordValue_zero_iff side word i).mpr (Or.inr (zero _))

variable {D}

/-- The whole-word datum: the source word value times the gauge raised to the degree. -/
def fullDatum (O : TwoPrimaryOriginalBlock D) (side : Bool) (word : List (ShoreMark P side))
    (degree : ℕ) (i : Fin q) : P.field.K :=
  sourceWordValue P side word i * O.gauge side i ^ degree

end TwoPrimaryMarkLift
end
end SymPlGH.TwoSorted
