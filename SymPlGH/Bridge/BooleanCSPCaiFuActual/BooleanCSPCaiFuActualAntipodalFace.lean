module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFixedCap
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityRightTrace

/-!
# The closest opposite-parity face is antipodal

The physical capping construction proves two-point support
but its public conclusion omits an invariant established by the
induction: at the terminal face, the two supported words disagree at
every remaining coordinate. We expose that invariant for the direct
right-shore `EQᶜ₂` trace.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {F : Type} [Field F]

/-- The closest mixed pair of the actual gadget family lies on an antipodal face. -/
theorem caiFuActual_closestMixedPair_antipodalFace
    (palette : Palette F 2)
    (zero_pin : CaiFuZeroPinResource palette)
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (scalar : F) (hscalar : scalar ≠ 0)
    (hpin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then scalar else 0) :
    ∀ (arity : ℕ)
      (right : PaletteFormalBoundary palette
        (fun _ : Fin arity => false))
      (first second : Fin arity → Fin 2),
      right.sourceValue first ≠ 0 →
      right.sourceValue second ≠ 0 →
      booleanHammingDistance first second % 2 = 1 →
      (∀ u v, right.sourceValue u ≠ 0 →
        right.sourceValue v ≠ 0 →
        booleanHammingDistance u v % 2 = 1 →
          booleanHammingDistance first second ≤
            booleanHammingDistance u v) →
      ∃ (residualArity : ℕ)
        (residual : PaletteFormalBoundary palette
          (fun _ : Fin residualArity => false))
        (first' second' : Fin residualArity → Fin 2),
        residualArity ≤ arity ∧
        residual.sourceValue first' ≠ 0 ∧
        residual.sourceValue second' ≠ 0 ∧
        booleanHammingDistance first' second' % 2 = 1 ∧
        (∀ port : Fin residualArity,
          first' port ≠ second' port) ∧
        (∀ bits, residual.sourceValue bits ≠ 0 →
          bits = first' ∨ bits = second') := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
      intro right first second hfirst hsecond hodd hminimal
      by_cases hfull : ∀ port : Fin arity,
          first port ≠ second port
      · refine ⟨arity, right, first, second,
          le_refl _, hfirst, hsecond, hodd, hfull, ?_⟩
        intro bits hbits
        by_cases hfirstBits : bits = first
        · exact Or.inl hfirstBits
        by_cases hsecondBits : bits = second
        · exact Or.inr hsecondBits
        have hzero := minimal_mixedParity_face_support
          right.sourceValue first second hfirst hsecond
          hodd hminimal bits
          (by
            intro port hcommon
            exact False.elim (hfull port hcommon))
          hfirstBits hsecondBits
        exact False.elim (hbits hzero)
      · have hport : ∃ port : Fin arity,
            first port = second port := by
          by_contra hnone
          apply hfull
          intro port hcommon
          exact hnone ⟨port, hcommon⟩
        obtain ⟨port, hcommon⟩ := hport
        cases arity with
        | zero =>
            exact port.elim0
        | succ arity =>
          cases arity with
          | zero =>
              have heq : first = second := by
                funext index
                have hindex : index = port := by
                  apply Fin.ext
                  have hi := index.isLt
                  have hp := port.isLt
                  omega
                simpa only [hindex] using hcommon
              rw [heq] at hodd
              simp [booleanHammingDistance] at hodd
          | succ k =>
              let colour := first port
              let capped := caiFuActualFixedCapAfterRotation
                palette k (k + 1 - port.val)
                  right zero_pin onePin colour
              obtain ⟨first', second', hfirst', hsecond',
                hodd', hminimal'⟩ :=
                caiFuActualFixedCap_minimalPair_step
                  palette k right zero_pin onePin scalar hscalar
                  hpin first second hfirst hsecond hodd hminimal
                  port hcommon
              obtain ⟨residualArity, residual, finalFirst,
                finalSecond, hbound, hfinalFirst, hfinalSecond,
                hfinalOdd, hfinalFull, hfinalSupport⟩ :=
                ih (k + 1) (by omega) capped first' second'
                  hfirst' hsecond' hodd' hminimal'
              exact ⟨residualArity, residual, finalFirst,
                finalSecond, by omega, hfinalFirst, hfinalSecond,
                hfinalOdd, hfinalFull, hfinalSupport⟩

end SymPlGH.Bridge
