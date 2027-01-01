module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerActualBinary
public import SymPlGH.Bridge.Palette.PaletteUnaryRetainedPrefixSum

/-!
# Physical unary powers from equality corollas

A degree-`k+1` left equality corolla capped on its last `k` ports
by copies of one actual right unary realizes the `k`th pointwise
power on its retained positive port. This is an outer-plane gadget
with scalar one at the contraction step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- The retained port of a literal equality corolla, after `k`
right-unary caps, has the pointwise `k`th power of that unary. -/
theorem caiFuActualUnaryPower_of_copy
    (P : Presentation 2) (k : ℕ)
    (copy : PaletteFormalBoundary P.palette
      (fun _ : Fin (1 + k) => true))
    (rightUnary : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false))
    (hcopy : ∀ (boundary : Fin 1 → Fin 2)
        (internal : Fin k → Fin 2),
      copy.sourceValue (Fin.append boundary internal) =
        if internal = (fun _ => boundary 0) then 1 else 0) :
    unaryBoundaryValue
        (fun state : Fin 2 =>
          (rightUnary.sourceValue ![state]) ^ k) ∈
      actualBoundaryValues P.palette 1 ![true] := by
  let probes : Fin k → Fin 2 → P.K :=
    fun _ state => rightUnary.sourceValue ![state]
  have hprobes : ∀ j : Fin k,
      unaryBoundaryValue (probes j) ∈
        actualBoundaryValues P.palette 1
          ![!(fun _ : Fin (1 + k) => true)
              (retainedSuffixPort 1 k j)] := by
    intro j
    have hprobe : unaryBoundaryValue (probes j) =
        rightUnary.sourceValue := by
      funext bits
      have hbits : bits = ![bits 0] := by
        funext port
        fin_cases port
        rfl
      rw [hbits]
      rfl
    rw [hprobe]
    have hword :
        (![!(fun _ : Fin (1 + k) => true)
            (retainedSuffixPort 1 k j)] : Fin 1 → Bool) =
          (fun _ => false) := by
      funext port
      fin_cases port
      rfl
    rw [hword]
    exact rightUnary.sourceValue_mem
  have hphysical := actualBoundaryValues_retainedPrefixSum
    P.palette 1 k (fun _ : Fin (1 + k) => true)
    copy.sourceValue probes copy.sourceValue_mem hprobes
  have hvalue :
      (fun boundary : Fin 1 → Fin 2 =>
        ∑ internal : Fin k → Fin 2,
          (∏ j : Fin k, probes j (internal j)) *
            copy.sourceValue
              (retainedPrefixFill 1 k boundary internal)) =
      unaryBoundaryValue
        (fun state : Fin 2 =>
          (rightUnary.sourceValue ![state]) ^ k) := by
    funext boundary
    have hsum :
        (∑ internal : Fin k → Fin 2,
          (∏ j : Fin k, probes j (internal j)) *
            copy.sourceValue
              (retainedPrefixFill 1 k boundary internal)) =
        ∏ j : Fin k, probes j (boundary 0) := by
      calc
        _ = (∏ j : Fin k,
              probes j ((fun _ : Fin k => boundary 0) j)) *
            copy.sourceValue
              (retainedPrefixFill 1 k boundary
                (fun _ : Fin k => boundary 0)) := by
          apply Finset.sum_eq_single (fun _ : Fin k => boundary 0)
          · intro internal _ hne
            have hcopyZero :
                copy.sourceValue
                    (retainedPrefixFill 1 k boundary internal) = 0 := by
              simpa [retainedPrefixFill, hne] using
                hcopy boundary internal
            simp [hcopyZero]
          · intro hnotmem
            exact False.elim (hnotmem (Finset.mem_univ _))
        _ = ∏ j : Fin k, probes j (boundary 0) := by
          have hcopyOne := hcopy boundary
            (fun _ : Fin k => boundary 0)
          simp at hcopyOne
          change (∏ j : Fin k, probes j (boundary 0)) *
            copy.sourceValue
              (Fin.append boundary
                (fun _ : Fin k => boundary 0)) = _
          rw [hcopyOne, mul_one]
    rw [hsum]
    simp [probes, unaryBoundaryValue]
  rw [← hvalue]
  have hword :
      (fun j : Fin 1 =>
        (fun _ : Fin (1 + k) => true)
          (retainedPrefixPort 1 k j)) = ![true] := by
    funext j
    fin_cases j
    rfl
  simpa only [hword] using hphysical

/-- A scaled right unary `[s,s·w]` produces the literal power
`[s^k,s^k·w^k]` from a degree-`k+1` equality corolla. -/
theorem caiFuActualProjectivePower_of_copy
    (P : Presentation 2) (k : ℕ)
    (copy : PaletteFormalBoundary P.palette
      (fun _ : Fin (1 + k) => true))
    (rightUnary : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false))
    (hcopy : ∀ (boundary : Fin 1 → Fin 2)
        (internal : Fin k → Fin 2),
      copy.sourceValue (Fin.append boundary internal) =
        if internal = (fun _ => boundary 0) then 1 else 0)
    (scalar weight : P.K)
    (htable : ∀ state : Fin 2,
      rightUnary.sourceValue ![state] =
        scalar * (if state = 0 then 1 else weight)) :
    unaryBoundaryValue
        (fun state : Fin 2 =>
          scalar ^ k *
            (if state = 0 then 1 else weight ^ k)) ∈
      actualBoundaryValues P.palette 1 ![true] := by
  have hvalue :
      (fun state : Fin 2 =>
        (rightUnary.sourceValue ![state]) ^ k) =
      (fun state : Fin 2 =>
        scalar ^ k *
          (if state = 0 then 1 else weight ^ k)) := by
    funext state
    rw [htable state]
    fin_cases state <;> simp [mul_pow]
  rw [← hvalue]
  exact caiFuActualUnaryPower_of_copy P k copy rightUnary hcopy

/-- If the palette supplies literal equality corollas of degrees
one through five, one right unary supplies all five actual powers. -/
theorem caiFuFiveActualPowers_of_copies
    (P : Presentation 2)
    (copy : (index : Fin 5) →
      PaletteFormalBoundary P.palette
        (fun _ : Fin (1 + index.val) => true))
    (hcopy : ∀ (index : Fin 5)
        (boundary : Fin 1 → Fin 2)
        (internal : Fin index.val → Fin 2),
      (copy index).sourceValue (Fin.append boundary internal) =
        if internal = (fun _ => boundary 0) then 1 else 0)
    (rightUnary : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false))
    (scalar weight : P.K)
    (htable : ∀ state : Fin 2,
      rightUnary.sourceValue ![state] =
        scalar * (if state = 0 then 1 else weight)) :
    ∀ index : Fin 5,
      unaryBoundaryValue
          (caiFuPowerUnary (scalar ^ index.val) weight index) ∈
        actualBoundaryValues P.palette 1 ![true] := by
  intro index
  have h := caiFuActualProjectivePower_of_copy
    P index.val (copy index) rightUnary
    (hcopy index) scalar weight htable
  have hvalue :
      (fun state : Fin 2 =>
        scalar ^ index.val *
          (if state = 0 then 1 else weight ^ index.val)) =
      caiFuPowerUnary (scalar ^ index.val) weight index := by
    funext state
    fin_cases state <;> simp [caiFuPowerUnary]
  rw [hvalue] at h
  exact h

end SymPlGH.Bridge
