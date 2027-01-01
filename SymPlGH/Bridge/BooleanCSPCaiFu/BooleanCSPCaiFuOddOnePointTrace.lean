module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalTraceRotate

/-!
# Pair tracing the minimum supported odd face

The zero-pinned minimum odd support face has exactly one supported odd
word, the all-ones word. The unit `EQᶜ₂` trace preserves this word and
its exact coefficient. The even sector may cancel, yielding a right
one pin; otherwise the final right unary is projective.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {F : Type} [Field F] {palette : Palette F 2}

private theorem doubleHead_weight
    (n : ℕ) (head : Fin 2) (tail : Fin n → Fin 2) :
    booleanHammingWeight (caiFuDoubleHead n head tail) =
      2 * head.val + booleanHammingWeight tail := by
  simp [booleanHammingWeight, caiFuDoubleHead,
    Fin.sum_univ_succ]
  omega

/-- For odd arity, if the source is nonzero at the all-ones word and that is its only nonzero
    odd-weight word, then the head trace keeps the all-ones value and again has the all-ones word
    as its only nonzero odd-weight word. -/
theorem caiFuActualOddOnePoint_headTrace
    (n : ℕ) (hoddArity : (n + 2) % 2 = 1)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 1)
    (hnonzero : source.sourceValue
      (fun _ : Fin (n + 2) => (1 : Fin 2)) ≠ 0)
    (hunique : ∀ bits, source.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 1 →
      bits = fun _ => 1) :
    let traced := caiFuActualHeadTrace n source gate.boundary
    traced.sourceValue (fun _ : Fin n => (1 : Fin 2)) =
        source.sourceValue (fun _ : Fin (n + 2) => (1 : Fin 2)) ∧
    traced.sourceValue (fun _ : Fin n => (1 : Fin 2)) ≠ 0 ∧
    (∀ bits, traced.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 1 →
      bits = fun _ => 1) := by
  let traced := caiFuActualHeadTrace n source gate.boundary
  have hcap (x y : Fin 2) :
      gate.boundary.sourceValue ![x, y] =
        (1 : F) * (if x = y then if x = 0 then 1 else 1 else 0) := by
    have h := congrFun (gate.binary_cap_table palette) ![x, y]
    change gate.boundary.sourceValue ![x, y] =
      (if x = y then (1 : F) else 0) at h
    simpa using h
  have htrace (bits : Fin n → Fin 2) :
      traced.sourceValue bits =
        source.sourceValue (caiFuDoubleHead n 0 bits) +
        source.sourceValue (caiFuDoubleHead n 1 bits) := by
    simpa [traced, caiFuDoubleHead] using
      caiFuActualHeadTrace_value n source gate.boundary
        1 1 hcap bits
  have honesWeight :
      booleanHammingWeight (fun _ : Fin n => (1 : Fin 2)) = n := by
    simp [booleanHammingWeight]
  have hzero : source.sourceValue
      (caiFuDoubleHead n 0 (fun _ : Fin n => 1)) = 0 := by
    by_contra hnonzeroZero
    have hoddZero : booleanHammingWeight
        (caiFuDoubleHead n 0 (fun _ : Fin n => 1)) % 2 = 1 := by
      rw [doubleHead_weight, honesWeight]
      omega
    have hword := hunique _ hnonzeroZero hoddZero
    have hfirst := congrFun hword (0 : Fin (n + 2))
    simp [caiFuDoubleHead] at hfirst
  have hvalue : traced.sourceValue (fun _ : Fin n => (1 : Fin 2)) =
      source.sourceValue (fun _ : Fin (n + 2) => (1 : Fin 2)) := by
    rw [htrace, hzero]
    have hones : caiFuDoubleHead n 1
        (fun _ : Fin n => 1) =
        (fun _ : Fin (n + 2) => 1) := by
      funext port
      refine Fin.cases ?_ (fun rest => Fin.cases ?_
        (fun tail => ?_) rest) port <;>
        simp [caiFuDoubleHead]
    simp [hones]
  refine ⟨hvalue, ?_, ?_⟩
  · rw [hvalue]
    exact hnonzero
  · intro bits hnonzeroBits hoddBits
    rw [htrace] at hnonzeroBits
    have hterm :
        source.sourceValue (caiFuDoubleHead n 0 bits) ≠ 0 ∨
        source.sourceValue (caiFuDoubleHead n 1 bits) ≠ 0 := by
      by_cases hz : source.sourceValue
          (caiFuDoubleHead n 0 bits) = 0
      · right
        simpa only [hz, zero_add] using hnonzeroBits
      · exact Or.inl hz
    rcases hterm with hfirst | hsecond
    · have hodd : booleanHammingWeight
          (caiFuDoubleHead n 0 bits) % 2 = 1 := by
        rw [doubleHead_weight]
        omega
      have heq := hunique _ hfirst hodd
      funext port
      have hport := congrFun heq port.succ.succ
      simpa [caiFuDoubleHead] using hport
    · have hodd : booleanHammingWeight
          (caiFuDoubleHead n 1 bits) % 2 = 1 := by
        rw [doubleHead_weight]
        omega
      have heq := hunique _ hsecond hodd
      funext port
      have hport := congrFun heq port.succ.succ
      simpa [caiFuDoubleHead] using hport

/-- Repeating the unit pair cap physically reduces the minimum odd
support face to a right unary. Its value at one is precisely the
original all-ones coefficient; the zero entry is unrestricted. -/
theorem caiFuActualOddOnePoint_toRightUnary
    (gate : CaiFuEvenParityGateResource palette 1) :
    ∀ (arity : ℕ)
      (source : PaletteFormalBoundary palette
        (fun _ : Fin arity => false)),
      arity % 2 = 1 →
      source.sourceValue (fun _ : Fin arity => (1 : Fin 2)) ≠ 0 →
      (∀ bits, source.sourceValue bits ≠ 0 →
        booleanHammingWeight bits % 2 = 1 →
        bits = fun _ => 1) →
      ∃ unary : PaletteFormalBoundary palette
          (fun _ : Fin 1 => false),
        unary.sourceValue ![(1 : Fin 2)] =
          source.sourceValue (fun _ : Fin arity => (1 : Fin 2)) ∧
        unary.sourceValue ![(1 : Fin 2)] ≠ 0 := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
      intro source hodd hnonzero hunique
      cases arity with
      | zero => simp at hodd
      | succ predecessor =>
          cases predecessor with
          | zero =>
              have hones : (![(1 : Fin 2)] : Fin 1 → Fin 2) =
                  (fun _ : Fin 1 => (1 : Fin 2)) := by
                funext port
                fin_cases port
                rfl
              exact ⟨source, by rw [hones], by rw [hones]; exact hnonzero⟩
          | succ n =>
              have hpositive : 0 < n := by omega
              let traced := caiFuActualHeadTrace n source gate.boundary
              have hstep := caiFuActualOddOnePoint_headTrace
                n hodd source gate hnonzero hunique
              change traced.sourceValue (fun _ : Fin n => (1 : Fin 2)) =
                  source.sourceValue
                    (fun _ : Fin (n + 2) => (1 : Fin 2)) ∧
                traced.sourceValue (fun _ : Fin n => (1 : Fin 2)) ≠ 0 ∧
                (∀ bits, traced.sourceValue bits ≠ 0 →
                  booleanHammingWeight bits % 2 = 1 →
                  bits = fun _ => 1) at hstep
              obtain ⟨unary, hvalue, hvalueNonzero⟩ :=
                ih n (by omega) traced (by omega)
                  hstep.2.1 hstep.2.2
              exact ⟨unary, hvalue.trans hstep.1,
                hvalueNonzero⟩

end SymPlGH.Bridge
