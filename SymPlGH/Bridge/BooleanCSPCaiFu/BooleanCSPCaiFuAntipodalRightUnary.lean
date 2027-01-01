module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalTraceRotate

/-!
# Direct right unary from an odd antipodal two-point face

Repeated physical `EQᶜ₂` traces remove equal cyclic adjacent pairs.
Every intermediate boundary remains on the right, has exact two-point
antipodal support, and retains the original two coefficients.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {F : Type} [Field F] {palette : Palette F 2}

/-- An even parity gate turns every right boundary into one with a right unary attached. -/
theorem caiFuActualAntipodal_toRightUnary
    (gate : CaiFuEvenParityGateResource palette 1) :
    ∀ (arity : ℕ)
      (source : PaletteFormalBoundary palette
        (fun _ : Fin arity => false))
      (first second : Fin arity → Fin 2),
      source.sourceValue first ≠ 0 →
      source.sourceValue second ≠ 0 →
      booleanHammingDistance first second % 2 = 1 →
      (∀ port, first port ≠ second port) →
      (∀ bits, source.sourceValue bits ≠ 0 →
        bits = first ∨ bits = second) →
      ∃ (unary : PaletteFormalBoundary palette
          (fun _ : Fin 1 => false))
        (first' second' : Fin 1 → Fin 2),
        unary.sourceValue first' = source.sourceValue first ∧
        unary.sourceValue second' = source.sourceValue second ∧
        unary.sourceValue first' ≠ 0 ∧
        unary.sourceValue second' ≠ 0 ∧
        (∀ port, first' port ≠ second' port) ∧
        (∀ bits, unary.sourceValue bits ≠ 0 →
          bits = first' ∨ bits = second') := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
      intro source first second hfirst hsecond hodd hfull hsupport
      cases arity with
      | zero =>
          have hdistance : booleanHammingDistance first second = 0 := by
            simp [booleanHammingDistance]
          rw [hdistance] at hodd
          simp at hodd
      | succ predecessor =>
          cases predecessor with
          | zero =>
              exact ⟨source, first, second, rfl, rfl,
                hfirst, hsecond, hfull, hsupport⟩
          | succ n =>
              have hpositive : 0 < n := by
                rw [caiFuAntipodal_distance_eq_arity _ _ _ hfull]
                  at hodd
                omega
              obtain ⟨reduced, first', second', hvalueFirst,
                  hvalueSecond, hfirst', hsecond', hodd', hfull',
                  hsupport'⟩ :=
                caiFuActualAntipodal_oddReduceStep n hpositive
                  source gate first second hfirst hsecond hodd
                  hfull hsupport
              obtain ⟨unary, u, v, hu, hv, huNonzero, hvNonzero,
                  huv, hsupportUnary⟩ :=
                ih n (by omega) reduced first' second'
                  hfirst' hsecond' hodd' hfull' hsupport'
              exact ⟨unary, u, v,
                hu.trans hvalueFirst, hv.trans hvalueSecond,
                huNonzero, hvNonzero, huv, hsupportUnary⟩

end SymPlGH.Bridge
