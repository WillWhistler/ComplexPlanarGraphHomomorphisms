module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauRatioTwo

/-!
# Exact factor-two projective unary from a scaled-Boolean trace

The ratio statement is retained through the paid original-palette
one-query reduction; its fourth-power escape is a consequence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact

variable {F : Type} [Field F] [CharZero F]

/-- A two-point face gives a projective right unary in the ratio-two case. -/
theorem caiFuActualTwoPoint_projectiveRightUnary_ratioTwo
    (palette : Palette F 2)
    (copyOne : CaiFuNamedLeftCopyOne palette)
    (arity : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (first second : Fin arity → Fin 2)
    (hfull : ∀ port, first port ≠ second port)
    (hsupport : ∀ bits, right.sourceValue bits ≠ 0 →
      bits = first ∨ bits = second)
    (hfirst : right.sourceValue first ≠ 0)
    (hsecond : right.sourceValue second ≠ 0)
    (hdiff : right.sourceValue first ≠
      right.sourceValue second)
    (hratio : CaiFuRatioTwoNonzero right.sourceValue) :
    ∃ (unary : PaletteFormalBoundary palette
        (fun _ : Fin 1 => false)) (a w : F),
      a ≠ 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ^ 4 ≠ 1 ∧
      (w = 2 ∨ 2 * w = 1) ∧
      ∀ state : Fin 2,
        unary.sourceValue ![state] =
          a * (if state = 0 then 1 else w) := by
  obtain ⟨unary, firstState, secondState,
    hstates, hreadFirst, hreadSecond⟩ :=
    caiFuActualTwoPoint_traceToRightUnary palette copyOne
      arity right first second hfull hsupport hfirst hsecond hdiff
  have horient :
      (firstState = 0 ∧ secondState = 1) ∨
        (firstState = 1 ∧ secondState = 0) := by
    fin_cases firstState <;> fin_cases secondState <;> simp_all
  have hpower : right.sourceValue first ^ 4 ≠
      right.sourceValue second ^ 4 :=
    (caiFuRatioTwoNonzero_fourthPowerSeparates
      right.sourceValue hratio) first second hfirst hsecond hdiff
  have hzero : unary.sourceValue ![(0 : Fin 2)] ≠ 0 := by
    rcases horient with ⟨h0, _⟩ | ⟨_, h0⟩
    · rw [h0] at hreadFirst
      rw [hreadFirst]
      exact hfirst
    · rw [h0] at hreadSecond
      rw [hreadSecond]
      exact hsecond
  have hone : unary.sourceValue ![(1 : Fin 2)] ≠ 0 := by
    rcases horient with ⟨_, h1⟩ | ⟨h1, _⟩
    · rw [h1] at hreadSecond
      rw [hreadSecond]
      exact hsecond
    · rw [h1] at hreadFirst
      rw [hreadFirst]
      exact hfirst
  have hdistinct :
      unary.sourceValue ![(0 : Fin 2)] ≠
        unary.sourceValue ![(1 : Fin 2)] := by
    rcases horient with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [h0] at hreadFirst
      rw [h1] at hreadSecond
      rw [hreadFirst, hreadSecond]
      exact hdiff
    · rw [h1] at hreadFirst
      rw [h0] at hreadSecond
      rw [hreadSecond, hreadFirst]
      exact Ne.symm hdiff
  have hfourth :
      unary.sourceValue ![(0 : Fin 2)] ^ 4 ≠
        unary.sourceValue ![(1 : Fin 2)] ^ 4 := by
    rcases horient with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [h0] at hreadFirst
      rw [h1] at hreadSecond
      rw [hreadFirst, hreadSecond]
      exact hpower
    · rw [h1] at hreadFirst
      rw [h0] at hreadSecond
      rw [hreadSecond, hreadFirst]
      exact Ne.symm hpower
  let a := unary.sourceValue ![(0 : Fin 2)]
  let w := unary.sourceValue ![(1 : Fin 2)] / a
  have hwZero : w ≠ 0 := div_ne_zero hone hzero
  have hwOne : w ≠ 1 := by
    intro heq
    exact hdistinct ((div_eq_one_iff_eq hzero).mp heq).symm
  have hwa : unary.sourceValue ![(1 : Fin 2)] = a * w := by
    dsimp [a, w]
    field_simp [hzero]
  have hwFourth : w ^ 4 ≠ 1 := by
    intro heq
    apply hfourth
    rw [hwa, mul_pow, heq, mul_one]
  have hratioUnary :
      unary.sourceValue ![(1 : Fin 2)] =
          2 * unary.sourceValue ![(0 : Fin 2)] ∨
        unary.sourceValue ![(0 : Fin 2)] =
          2 * unary.sourceValue ![(1 : Fin 2)] := by
    rcases hratio first second hfirst hsecond hdiff with h | h
    · rcases horient with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [h0] at hreadFirst
        rw [h1] at hreadSecond
        exact Or.inl (by rw [hreadFirst, hreadSecond]; exact h)
      · rw [h1] at hreadFirst
        rw [h0] at hreadSecond
        exact Or.inr (by rw [hreadFirst, hreadSecond]; exact h)
    · rcases horient with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [h0] at hreadFirst
        rw [h1] at hreadSecond
        exact Or.inr (by rw [hreadFirst, hreadSecond]; exact h)
      · rw [h1] at hreadFirst
        rw [h0] at hreadSecond
        exact Or.inl (by rw [hreadFirst, hreadSecond]; exact h)
  have hwRatio : w = 2 ∨ 2 * w = 1 := by
    rcases hratioUnary with h | h
    · left
      have heq : a * w = a * (2 : F) := by
        rw [← hwa]
        simpa only [a, mul_comm] using h
      exact mul_left_cancel₀ hzero heq
    · right
      have heq : a * (2 * w) = a * 1 := by
        rw [mul_one]
        calc
          a * (2 * w) = 2 * (a * w) := by ring
          _ = a := by rw [← hwa]; exact h.symm
      exact mul_left_cancel₀ hzero heq
  refine ⟨unary, a, w, hzero, hwZero, hwOne,
    hwFourth, hwRatio, ?_⟩
  intro state
  fin_cases state
  · simp [a]
  · exact hwa

end SymPlGH.Bridge
