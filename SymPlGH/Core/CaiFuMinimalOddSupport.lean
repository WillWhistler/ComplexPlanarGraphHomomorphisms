module

public import SymPlGH.Core.CaiFuMinimalParityFace

/-!
# The minimum supported odd word in Cai–Fu Lemma 3.1

Mixed parity supplies a supported odd assignment. Minimizing its
Hamming weight over the finite Boolean table gives the exact source
word used in the first physical branch of the lemma.
-/

@[expose] public section

namespace SymPlGH.Core.CaiFu

variable {K : Type} [Zero K] {n : ℕ}

/-- A table with mixed parity support has a nonzero value at an odd word. -/
theorem mixedParitySupport_exists_supported_odd
    (table : (Fin n → Fin 2) → K)
    (hmixed : MixedParitySupport table) :
    ∃ bits, table bits ≠ 0 ∧
      booleanHammingWeight bits % 2 = 1 := by
  obtain ⟨first, second, hfirst, hsecond, hdist⟩ := hmixed
  have hne := (booleanHammingDistance_odd_iff_weight_parity_ne
    first second).mp hdist
  by_cases hfirstOdd : booleanHammingWeight first % 2 = 1
  · exact ⟨first, hfirst, hfirstOdd⟩
  · have hsecondOdd :
        booleanHammingWeight second % 2 = 1 := by
      have hfirstBound : booleanHammingWeight first % 2 < 2 :=
        Nat.mod_lt _ (by omega)
      have hsecondBound : booleanHammingWeight second % 2 < 2 :=
        Nat.mod_lt _ (by omega)
      omega
    exact ⟨second, hsecond, hsecondOdd⟩

/-- There is a minimal odd word in the support. -/
theorem exists_minimal_supported_odd
    (table : (Fin n → Fin 2) → K)
    (hex : ∃ bits, table bits ≠ 0 ∧
      booleanHammingWeight bits % 2 = 1) :
    ∃ oddPoint,
      table oddPoint ≠ 0 ∧
      booleanHammingWeight oddPoint % 2 = 1 ∧
      ∀ bits, table bits ≠ 0 →
        booleanHammingWeight bits % 2 = 1 →
          booleanHammingWeight oddPoint ≤
            booleanHammingWeight bits := by
  classical
  let feasible : ℕ → Prop := fun weight =>
    ∃ bits, table bits ≠ 0 ∧
      booleanHammingWeight bits % 2 = 1 ∧
      booleanHammingWeight bits = weight
  have hfeasible : ∃ weight, feasible weight := by
    obtain ⟨bits, hnonzero, hodd⟩ := hex
    exact ⟨booleanHammingWeight bits, bits,
      hnonzero, hodd, rfl⟩
  obtain ⟨oddPoint, hnonzero, hodd, hweight⟩ :=
    Nat.find_spec hfeasible
  refine ⟨oddPoint, hnonzero, hodd, ?_⟩
  intro bits hbits hbitsOdd
  rw [hweight]
  exact Nat.find_min' hfeasible
    ⟨bits, hbits, hbitsOdd, rfl⟩

/-- A table with mixed parity support has a supported word of odd weight whose weight is minimal
    among supported words of odd weight. -/
theorem mixedParitySupport_exists_minimal_odd
    (table : (Fin n → Fin 2) → K)
    (hmixed : MixedParitySupport table) :
    ∃ oddPoint,
      table oddPoint ≠ 0 ∧
      booleanHammingWeight oddPoint % 2 = 1 ∧
      ∀ bits, table bits ≠ 0 →
        booleanHammingWeight bits % 2 = 1 →
          booleanHammingWeight oddPoint ≤
            booleanHammingWeight bits :=
  exists_minimal_supported_odd table
    (mixedParitySupport_exists_supported_odd table hmixed)

end SymPlGH.Core.CaiFu
