module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualAntipodalFace

/-!
# One direct trace step on an antipodal right boundary

If the first two ports of an odd antipodal support face have equal
bits, the actual left `EQᶜ₂` cap removes them. The right boundary
retains its two nonzero coefficients, its exact two-point support and
the antipodal relation on every remaining port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {F : Type} [Field F] {palette : Palette F 2}

/-- Remove two adjacent head ports from an ordered Boolean word. -/
def caiFuDropTwo {n : ℕ} (bits : Fin (n + 2) → Fin 2) :
    Fin n → Fin 2 :=
  fun port => bits port.succ.succ

private theorem finTwo_other_unique
    {a b c : Fin 2} (hab : a ≠ b) (hac : a ≠ c) :
    b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem doubleHead_reconstruct
    {n : ℕ} (bits : Fin (n + 2) → Fin 2)
    (hequal : bits 0 = bits 1) :
    bits = caiFuDoubleHead n (bits 0) (caiFuDropTwo bits) := by
  funext port
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun tail => ?_) rest) port
  · rfl
  · simpa [caiFuDoubleHead] using hequal.symm
  · rfl

/-- Antipodal Boolean words differ at every port, so their Hamming
distance is the literal arity. -/
theorem caiFuAntipodal_distance_eq_arity
    (m : ℕ) (first second : Fin m → Fin 2)
    (hfull : ∀ port, first port ≠ second port) :
    booleanHammingDistance first second = m := by
  simp [booleanHammingDistance, hfull]

/-- If the first two ports of an antipodal right boundary carry equal bits, capping them leaves a
    boundary whose value is the source value with those two bits restored. -/
theorem caiFuActualAntipodal_headTrace
    (n : ℕ) (hpositive : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 1)
    (first second : Fin (n + 2) → Fin 2)
    (hfull : ∀ port : Fin (n + 2), first port ≠ second port)
    (hsupport : ∀ bits, source.sourceValue bits ≠ 0 →
      bits = first ∨ bits = second)
    (hequal : first 0 = first 1) :
    let firstTail := caiFuDropTwo first
    let secondTail := caiFuDropTwo second
    (caiFuActualHeadTrace n source gate.boundary).sourceValue
      firstTail = source.sourceValue first ∧
    (caiFuActualHeadTrace n source gate.boundary).sourceValue
      secondTail = source.sourceValue second ∧
    (∀ port : Fin n, firstTail port ≠ secondTail port) ∧
    (∀ bits,
      (caiFuActualHeadTrace n source gate.boundary).sourceValue
        bits ≠ 0 → bits = firstTail ∨ bits = secondTail) := by
  have hsecondEqual : second 0 = second 1 := by
    exact finTwo_other_unique
      (by simpa only [hequal] using hfull 0) (hfull 1)
  have hfirstWord : first =
      caiFuDoubleHead n (first 0) (caiFuDropTwo first) :=
    doubleHead_reconstruct first hequal
  have hsecondWord : second =
      caiFuDoubleHead n (second 0) (caiFuDropTwo second) :=
    doubleHead_reconstruct second hsecondEqual
  have htail : caiFuDropTwo first ≠ caiFuDropTwo second := by
    intro h
    have hvalue := congrFun h ⟨0, hpositive⟩
    exact hfull ⟨2, by omega⟩ (by simpa [caiFuDropTwo] using hvalue)
  have hsupport' (bits : Fin (n + 2) → Fin 2)
      (hne : source.sourceValue bits ≠ 0) :
      bits = caiFuDoubleHead n (first 0) (caiFuDropTwo first) ∨
      bits = caiFuDoubleHead n (second 0) (caiFuDropTwo second) := by
    simpa only [← hfirstWord, ← hsecondWord] using hsupport bits hne
  have hvalues := caiFuActualHeadTrace_twoPoint_values
    n source gate (caiFuDropTwo first) (caiFuDropTwo second)
    (first 0) (second 0) htail hsupport'
  have hsupportTail := caiFuActualHeadTrace_twoPoint_support
    n source gate (caiFuDropTwo first) (caiFuDropTwo second)
    (first 0) (second 0) hsupport'
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvalues.1, ← hfirstWord]
  · rw [hvalues.2, ← hsecondWord]
  · intro port
    exact hfull port.succ.succ
  · intro bits hnonzero
    exact hsupportTail bits hnonzero

end SymPlGH.Bridge
