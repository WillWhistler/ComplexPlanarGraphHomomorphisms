module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDistinctFourthPowerFace
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDistinctValueQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauScaledDescent

/-!
# The literal ratio in a scaled-Boolean all-one trace

The trace of a table with values `0` and `s` has values `0`, `s`,
and `2s`. Distinct nonzero values therefore differ by the exact
factor two, even when `s` is an arbitrary nonzero field element.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

/-- Any two nonzero values of the table have ratio one, two or one half. -/
def CaiFuRatioTwoNonzero {K : Type} [Field K] {n : ℕ}
    (table : (Fin n → Fin 2) → K) : Prop :=
  ∀ first second, table first ≠ 0 → table second ≠ 0 →
    table first ≠ table second →
      table second = 2 * table first ∨
        table first = 2 * table second

/-- A table taking only the values `0`, `scalar` and `2 * scalar` has its nonzero values in ratio
    two. -/
theorem caiFuRatioTwoNonzero_of_threeValues
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin n → Fin 2) → K) (scalar : K)
    (hvalues : ∀ bits, table bits = 0 ∨
      table bits = scalar ∨ table bits = 2 * scalar) :
    CaiFuRatioTwoNonzero table := by
  intro first second hfirst hsecond hdiff
  have hf : table first = scalar ∨
      table first = 2 * scalar := by
    rcases hvalues first with h | h | h
    · exact False.elim (hfirst h)
    · exact Or.inl h
    · exact Or.inr h
  have hs : table second = scalar ∨
      table second = 2 * scalar := by
    rcases hvalues second with h | h | h
    · exact False.elim (hsecond h)
    · exact Or.inl h
    · exact Or.inr h
  rcases hf with hf | hf <;> rcases hs with hs | hs
  · exact False.elim (hdiff (hf.trans hs.symm))
  · exact Or.inl (by rw [hf, hs])
  · exact Or.inr (by rw [hf, hs])
  · exact False.elim (hdiff (hf.trans hs.symm))

/-- A table with a nonzero ratio-two pattern is separated by fourth powers. -/
theorem caiFuRatioTwoNonzero_fourthPowerSeparates
    {K : Type} [Field K] [CharZero K] {n : ℕ}
    (table : (Fin n → Fin 2) → K)
    (hratio : CaiFuRatioTwoNonzero table) :
    CaiFuFourthPowerSeparatesNonzero table := by
  intro first second hfirst hsecond hdiff
  rcases hratio first second hfirst hsecond hdiff with h | h
  · rw [h]
    intro heq
    have hpow : table first ^ 4 ≠ 0 := pow_ne_zero 4 hfirst
    have h16 : (1 : K) = 2 ^ 4 := by
      apply mul_right_cancel₀ hpow
      simpa only [one_mul, mul_pow] using heq
    norm_num at h16
  · rw [h]
    intro heq
    have hpow : table second ^ 4 ≠ 0 := pow_ne_zero 4 hsecond
    have h16 : (2 : K) ^ 4 = 1 := by
      apply mul_right_cancel₀ hpow
      simpa only [one_mul, mul_pow] using heq
    norm_num at h16

/-- The table of the rotated free-fixed cap has nonzero values in ratio two. -/
theorem caiFuActualFreeFixedCap_ratioTwo
    {K : Type} [Field K]
    (palette : Palette K 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar oneScalar : K)
    (hzeroScalar : zeroScalar ≠ 0)
    (honeScalar : oneScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (colour : Fin 2)
    (hratio : CaiFuRatioTwoNonzero right.sourceValue) :
    CaiFuRatioTwoNonzero
      (caiFuActualFreeFixedCapAfterRotation palette k steps
        right zero_pin onePin colour).sourceValue := by
  let factor : K := if colour = 0 then zeroScalar else oneScalar
  have hfactor : factor ≠ 0 := by
    fin_cases colour <;> simp [factor, hzeroScalar, honeScalar]
  let restore (bits : Fin (k + 1) → Fin 2) : Fin (k + 2) → Fin 2 :=
    rotateAssignmentN steps
      (Fin.append (m := k + 1) (n := 1) bits ![colour])
  have hvalue (bits : Fin (k + 1) → Fin 2) :
      (caiFuActualFreeFixedCapAfterRotation palette k steps
        right zero_pin onePin colour).sourceValue bits =
      right.sourceValue (restore bits) * factor := by
    exact caiFuActualFreeFixedCapAfterRotation_value
      palette k steps right zero_pin onePin zeroScalar oneScalar
      hzeroPin honePin colour bits
  intro first second hfirst hsecond hdiff
  have hfirst' : right.sourceValue (restore first) ≠ 0 := by
    rw [hvalue] at hfirst
    exact (mul_ne_zero_iff.mp hfirst).1
  have hsecond' : right.sourceValue (restore second) ≠ 0 := by
    rw [hvalue] at hsecond
    exact (mul_ne_zero_iff.mp hsecond).1
  have hdiff' : right.sourceValue (restore first) ≠
      right.sourceValue (restore second) := by
    intro heq
    apply hdiff
    rw [hvalue, hvalue, heq]
  rcases hratio (restore first) (restore second)
      hfirst' hsecond' hdiff' with h | h
  · exact Or.inl (by rw [hvalue, hvalue, h]; ring)
  · exact Or.inr (by rw [hvalue, hvalue, h]; ring)

/-- With distinct pin values, the minimal distinct pair of the free family gives a two-point face
    in the ratio-two case. -/
theorem caiFuActualFree_minimalDistinctPair_twoPointFace_ratioTwo
    {K : Type} [Field K]
    (palette : Palette K 2)
    (zero_pin onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar oneScalar : K)
    (hzeroScalar : zeroScalar ≠ 0)
    (honeScalar : oneScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0) :
    ∀ (arity : ℕ)
      (right : PaletteFormalBoundary palette
        (fun _ : Fin arity => false))
      (first second : Fin arity → Fin 2),
      right.sourceValue first ≠ 0 →
      right.sourceValue second ≠ 0 →
      right.sourceValue first ≠ right.sourceValue second →
      (∀ u v, right.sourceValue u ≠ 0 →
        right.sourceValue v ≠ 0 →
        right.sourceValue u ≠ right.sourceValue v →
        booleanHammingDistance first second ≤
          booleanHammingDistance u v) →
      CaiFuRatioTwoNonzero right.sourceValue →
      ∃ (residualArity : ℕ)
        (residual : PaletteFormalBoundary palette
          (fun _ : Fin residualArity => false))
        (first' second' : Fin residualArity → Fin 2),
        residualArity ≤ arity ∧
        residual.sourceValue first' ≠ 0 ∧
        residual.sourceValue second' ≠ 0 ∧
        residual.sourceValue first' ≠ residual.sourceValue second' ∧
        (∀ port : Fin residualArity,
          first' port ≠ second' port) ∧
        (∀ bits, residual.sourceValue bits ≠ 0 →
          bits = first' ∨ bits = second') ∧
        CaiFuRatioTwoNonzero residual.sourceValue := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro right first second hfirst hsecond hdiff hminimal hratio
    by_cases hfull : ∀ port : Fin arity,
        first port ≠ second port
    · refine ⟨arity, right, first, second, le_refl _,
        hfirst, hsecond, hdiff, hfull, ?_, hratio⟩
      intro bits hbits
      by_cases hfirstBits : bits = first
      · exact Or.inl hfirstBits
      by_cases hsecondBits : bits = second
      · exact Or.inr hsecondBits
      have hzero := minimal_distinctNonzeroValue_face_support
        right.sourceValue first second hfirst hsecond
        hdiff hminimal bits
        (by intro port hcommon; exact False.elim (hfull port hcommon))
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
      | zero => exact port.elim0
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
          exact False.elim (hdiff (congrArg right.sourceValue heq))
        | succ k =>
          let colour := first port
          let capped := caiFuActualFreeFixedCapAfterRotation
            palette k (k + 1 - port.val)
              right zero_pin onePin colour
          obtain ⟨first', second', hfirst', hsecond',
            hdiff', hminimal'⟩ :=
            caiFuActualFreeFixedCap_minimalDistinctPair_step
              palette k right zero_pin onePin zeroScalar oneScalar
              hzeroScalar honeScalar hzeroPin honePin first second
              hfirst hsecond hdiff hminimal port hcommon
          have hratio' : CaiFuRatioTwoNonzero
              capped.sourceValue :=
            caiFuActualFreeFixedCap_ratioTwo
              palette k (k + 1 - port.val) right zero_pin onePin
              zeroScalar oneScalar hzeroScalar honeScalar
              hzeroPin honePin colour hratio
          obtain ⟨residualArity, residual, finalFirst,
            finalSecond, hbound, hfinalFirst, hfinalSecond,
            hfinalDiff, hfinalFull, hfinalSupport, hfinalRatio⟩ :=
            ih (k + 1) (by omega) capped first' second'
              hfirst' hsecond' hdiff' hminimal' hratio'
          exact ⟨residualArity, residual, finalFirst,
            finalSecond, by omega, hfinalFirst, hfinalSecond,
            hfinalDiff, hfinalFull, hfinalSupport, hfinalRatio⟩

/-- For a scaled-Boolean right table, two distinct nonzero values of its ordered all-one copy trace
    differ by the factor two. -/
theorem caiFuActualOrderedCopyTrace_ratioTwo
    (P : Presentation 2) (k : ℕ)
    (source : PaletteFormalBoundary P.palette
      (fun _ : Fin (k + 2) => false))
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (port : Fin (k + 2))
    (hscaled : CaiFuScaledBooleanTable source.sourceValue) :
    CaiFuRatioTwoNonzero
      (caiFuActualOrderedCopyTrace k source copyOne port).sourceValue := by
  obtain ⟨scalar, _hscalar, hvalues⟩ := hscaled
  apply caiFuRatioTwoNonzero_of_threeValues _ scalar
  intro bits
  rw [caiFuActualOrderedCopyTrace_value]
  rcases hvalues (Fin.insertNth port 0 bits) with h0 | h0 <;>
    rcases hvalues (Fin.insertNth port 1 bits) with h1 | h1
  · rw [h0, h1]
    exact Or.inl (zero_add 0)
  · rw [h0, h1]
    exact Or.inr (Or.inl (zero_add scalar))
  · rw [h0, h1]
    exact Or.inr (Or.inl (add_zero scalar))
  · rw [h0, h1]
    exact Or.inr (Or.inr (by ring))

end SymPlGH.Bridge
