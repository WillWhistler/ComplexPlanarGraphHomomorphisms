module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDistinctValueTrace
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightUnarySubstitution

/-!
# Paid original-palette query from distinct right values

Minimum-distance zero/one caps leave two complementary nonzero
values. Actual left EQ₁ corollas trace away all but one port. The
result is a scaled projective right unary with weight different from
zero and one; the source-paid gadget substitution removes
that adjoined row by one query to the original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {F : Type} [Field F]

/-- Exact projective normalization of the physical right unary
obtained from a complementary two-point face. -/
theorem caiFuActualTwoPoint_projectiveRightUnary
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
      right.sourceValue second) :
    ∃ (unary : PaletteFormalBoundary palette
        (fun _ : Fin 1 => false)) (a w : F),
      a ≠ 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧
      ∀ state : Fin 2,
        unary.sourceValue ![state] =
          a * (if state = 0 then 1 else w) := by
  obtain ⟨unary, firstState, secondState,
    hstates, hreadFirst, hreadSecond⟩ :=
      caiFuActualTwoPoint_traceToRightUnary palette copyOne
        arity right first second hfull hsupport hfirst hsecond
        hdiff
  have horient :
      (firstState = 0 ∧ secondState = 1) ∨
        (firstState = 1 ∧ secondState = 0) := by
    fin_cases firstState <;> fin_cases secondState <;>
      simp_all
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
  let a := unary.sourceValue ![(0 : Fin 2)]
  let w := unary.sourceValue ![(1 : Fin 2)] / a
  have hwZero : w ≠ 0 := div_ne_zero hone hzero
  have hwOne : w ≠ 1 := by
    intro heq
    exact hdistinct ((div_eq_one_iff_eq hzero).mp heq).symm
  refine ⟨unary, a, w, hzero, hwZero, hwOne, ?_⟩
  intro state
  fin_cases state
  · simp [a]
  · dsimp [a, w]
    field_simp [hzero]

end SymPlGH.Bridge
