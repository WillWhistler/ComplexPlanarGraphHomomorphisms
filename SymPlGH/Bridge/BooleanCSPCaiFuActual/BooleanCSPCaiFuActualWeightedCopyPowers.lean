module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeActualMenuBase
public import SymPlGH.Bridge.Palette.PaletteUnaryRetainedPrefixSum

/-!
# Weighted equality wires from equality corollas and unary powers

An actual left equality corolla of degree `k+2`, capped by `k`
copies of one actual right unary, leaves a positive binary equality
wire weighted by the `k`th power. The proof keeps the two surviving
ports in their literal physical order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- A literal copy row and repeated right-unary caps realize an
actual weighted equality wire, including the exact scale power. -/
theorem caiFuActualWeightedCopyPower_of_copy
    (P : Presentation 2) (k : ℕ)
    (copy : PaletteFormalBoundary P.palette
      (fun _ : Fin (2 + k) => true))
    (rightUnary : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false))
    (hcopy : ∀ (boundary : Fin 2 → Fin 2)
        (internal : Fin k → Fin 2),
      copy.sourceValue (Fin.append boundary internal) =
        if boundary 0 = boundary 1 ∧
            internal = (fun _ => boundary 0) then 1 else 0)
    (scalar weight : P.K)
    (htable : ∀ state : Fin 2,
      rightUnary.sourceValue ![state] =
        scalar * (if state = 0 then 1 else weight)) :
    ∃ wire : PaletteFormalBoundary P.palette
        (fun _ : Fin 2 => true),
      ∀ a b : Fin 2,
        wire.sourceValue ![a, b] =
          if a = b then
            scalar ^ k *
              (if a = 0 then 1 else weight ^ k)
          else 0 := by
  let probes : Fin k → Fin 2 → P.K :=
    fun _ state => rightUnary.sourceValue ![state]
  have hprobes : ∀ j : Fin k,
      unaryBoundaryValue (probes j) ∈
        actualBoundaryValues P.palette 1
          ![!(fun _ : Fin (2 + k) => true)
              (retainedSuffixPort 2 k j)] := by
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
        (![!(fun _ : Fin (2 + k) => true)
            (retainedSuffixPort 2 k j)] : Fin 1 → Bool) =
          (fun _ => false) := by
      funext port
      fin_cases port
      rfl
    rw [hword]
    exact rightUnary.sourceValue_mem
  let value : (Fin 2 → Fin 2) → P.K :=
    fun boundary =>
      ∑ internal : Fin k → Fin 2,
        (∏ j : Fin k, probes j (internal j)) *
          copy.sourceValue
            (retainedPrefixFill 2 k boundary internal)
  have hvalue (boundary : Fin 2 → Fin 2) :
      value boundary =
        if boundary 0 = boundary 1 then
          (rightUnary.sourceValue ![boundary 0]) ^ k
        else 0 := by
    by_cases heq : boundary 0 = boundary 1
    · have hsum :
          value boundary =
            ∏ j : Fin k, probes j (boundary 0) := by
        unfold value
        calc
          (∑ internal : Fin k → Fin 2,
              (∏ j : Fin k, probes j (internal j)) *
                copy.sourceValue
                  (retainedPrefixFill 2 k boundary internal)) =
              (∏ j : Fin k,
                probes j ((fun _ : Fin k => boundary 0) j)) *
                copy.sourceValue
                  (retainedPrefixFill 2 k boundary
                    (fun _ : Fin k => boundary 0)) := by
              apply Finset.sum_eq_single
                (fun _ : Fin k => boundary 0)
              · intro internal _ hne
                have hcopyZero :
                    copy.sourceValue
                        (retainedPrefixFill 2 k boundary internal) = 0 := by
                  simpa [retainedPrefixFill, hne] using
                    hcopy boundary internal
                simp [hcopyZero]
              · intro hnotmem
                exact False.elim (hnotmem (Finset.mem_univ _))
          _ = ∏ j : Fin k, probes j (boundary 0) := by
              have hcopyOne := hcopy boundary
                (fun _ : Fin k => boundary 0)
              have hcondition : boundary 0 = boundary 1 ∧
                  (fun _ : Fin k => boundary 0) =
                    (fun _ : Fin k => boundary 0) :=
                ⟨heq, rfl⟩
              rw [ite_eq_left hcondition] at hcopyOne
              change (∏ j : Fin k, probes j (boundary 0)) *
                copy.sourceValue
                  (Fin.append boundary
                    (fun _ : Fin k => boundary 0)) = _
              rw [hcopyOne, mul_one]
      rw [hsum]
      simp [heq, probes]
    · have hzero : value boundary = 0 := by
        unfold value
        apply Finset.sum_eq_zero
        intro internal _
        have hcopyZero :
            copy.sourceValue
                (retainedPrefixFill 2 k boundary internal) = 0 := by
          simpa [retainedPrefixFill, heq] using
            hcopy boundary internal
        simp [hcopyZero]
      simpa [heq] using hzero
  have hphysical := actualBoundaryValues_retainedPrefixSum
    P.palette 2 k (fun _ : Fin (2 + k) => true)
    copy.sourceValue probes copy.sourceValue_mem hprobes
  have hmembership :
      (fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then
          (rightUnary.sourceValue ![bits 0]) ^ k
        else 0) ∈
      actualBoundaryValues P.palette 2
        (fun _ : Fin 2 => true) := by
    convert hphysical using 1
    funext bits
    exact (hvalue bits).symm
  obtain ⟨gadget, hplane, ⟨cert, hword⟩,
    heval⟩ :=
    (mem_actualBoundaryValues_iff P.palette 2
      (fun _ : Fin 2 => true) _).mp hmembership
  let wire : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => true) :=
    ⟨gadget, hplane, cert, hword⟩
  refine ⟨wire, ?_⟩
  intro a b
  change gadget.evaluate ![a, b] = _
  rw [heval]
  by_cases hab : a = b
  · subst b
    simp [htable, mul_pow]
  · simp [hab]

end SymPlGH.Bridge
