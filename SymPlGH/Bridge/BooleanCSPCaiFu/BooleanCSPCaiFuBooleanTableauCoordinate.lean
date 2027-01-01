module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBooleanTableauVacuumOne

/-!
# Ordered coordinate witness for the Boolean tableau

The full Boolean support witness in Cai–Fu Lemma 3.10 can be
oriented at a port where its two supported words differ. Removing
that port gives the exact ordered suffix words used by the
nonzero-vacuum tableau, including the missing XOR section.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.GHStatement

/-- Fix one physical port and retain the other ports in their
`Fin.removeNth` order. -/
def caiFuBooleanSectionAt
    {K : Type} {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (port : Fin (n + 1)) (state : Fin 2)
    (suffix : Fin n → Fin 2) : K :=
  table (port.insertNth state suffix)

private theorem caiFuBooleanSectionAt_removeNth
    {K : Type} {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (port : Fin (n + 1))
    (word : Fin (n + 1) → Fin 2) :
    caiFuBooleanSectionAt table port (word port)
        (port.removeNth word) = table word := by
  simp [caiFuBooleanSectionAt]

private theorem caiFuBoolean_removeNth_xor
    {n : ℕ} (port : Fin (n + 1))
    (first second : Fin (n + 1) → Fin 2) :
    port.removeNth (binaryXor first second) =
      binaryXor (port.removeNth first) (port.removeNth second) := by
  funext suffixPort
  rfl

private theorem caiFuBoolean_orientedXorSection
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (port : Fin (n + 1))
    (first second : Fin (n + 1) → Fin 2)
    (hfirstBit : first port = 0)
    (hsecondBit : second port = 1)
    (hfirst : table first = 1)
    (hsecond : table second = 1)
    (hmissing : table (binaryXor first second) = 0) :
    ∃ a b : Fin n → Fin 2,
      caiFuBooleanSectionAt table port 0 a = 1 ∧
      caiFuBooleanSectionAt table port 1 b = 1 ∧
      caiFuBooleanSectionAt table port 1 (binaryXor a b) = 0 := by
  let a := port.removeNth first
  let b := port.removeNth second
  refine ⟨a, b, ?_, ?_, ?_⟩
  · have h := caiFuBooleanSectionAt_removeNth table port first
    rw [hfirstBit] at h
    exact h.trans hfirst
  · have h := caiFuBooleanSectionAt_removeNth table port second
    rw [hsecondBit] at h
    exact h.trans hsecond
  · have hxorPort : (binaryXor first second) port = 1 := by
      simp [binaryXor, hfirstBit, hsecondBit]
    have h := caiFuBooleanSectionAt_removeNth table port
      (binaryXor first second)
    rw [hxorPort, caiFuBoolean_removeNth_xor] at h
    exact h.trans hmissing

/-- Any two supported full words with missing XOR, in a support
containing the vacuum, have an ordered port section of the exact
shape needed by the vacuum-one tableau. The witness does not assume
the source words were already arranged with the chosen port first. -/
theorem caiFuBoolean_vacuumOne_orientedXorSection
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (hzero : table (fun _ => 0) = 1)
    (first second : Fin (n + 1) → Fin 2)
    (hfirst : table first = 1)
    (hsecond : table second = 1)
    (hmissing : table (binaryXor first second) = 0) :
    ∃ port : Fin (n + 1),
      ∃ a b : Fin n → Fin 2,
        caiFuBooleanSectionAt table port 0 a = 1 ∧
        caiFuBooleanSectionAt table port 1 b = 1 ∧
        caiFuBooleanSectionAt table port 1 (binaryXor a b) = 0 := by
  have hneq : first ≠ second := by
    intro heq
    subst second
    rw [binaryXor_self_zero, hzero] at hmissing
    exact zero_ne_one hmissing.symm
  have hport : ∃ port : Fin (n + 1),
      first port ≠ second port := by
    by_contra hnone
    push Not at hnone
    exact hneq (funext hnone)
  obtain ⟨port, hdiff⟩ := hport
  have hbits : ∀ firstBit secondBit : Fin 2,
      firstBit ≠ secondBit →
        (firstBit = 0 ∧ secondBit = 1) ∨
          (firstBit = 1 ∧ secondBit = 0) := by decide
  rcases hbits (first port) (second port) hdiff with
    ⟨hfirstBit, hsecondBit⟩ | ⟨hfirstBit, hsecondBit⟩
  · obtain ⟨a, b, ha, hb, hc⟩ :=
      caiFuBoolean_orientedXorSection table port
        first second hfirstBit hsecondBit
        hfirst hsecond hmissing
    exact ⟨port, a, b, ha, hb, hc⟩
  · have hmissingSwap : table (binaryXor second first) = 0 := by
      rw [binaryXor_comm]
      exact hmissing
    obtain ⟨a, b, ha, hb, hc⟩ :=
      caiFuBoolean_orientedXorSection table port
        second first hsecondBit hfirstBit
        hsecond hfirst hmissingSwap
    exact ⟨port, a, b, ha, hb, hc⟩

end SymPlGH.Bridge
