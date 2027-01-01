module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauProjectiveTerminal
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOrderedCopyTraceNamed
public import SymPlGH.Problem.Binary.BinaryAffineXorShift

/-!
# Exact scaled-Boolean arity descent

An actual one pin can rescale a Boolean section. This module normalizes
the table only inside the support argument; the physical child and
its exact scale remain unchanged. The triple-XOR witness then yields
a smaller nonaffine actual boundary or the paid Cai–Fu §3.9 terminal.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor
  exists_tripleXor_witness_of_nonaffineSupport)

/-- The empty table has affine support, at every arity including zero. -/
theorem caiFuEmptyTable_affineSupport
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin n → Fin 2) → K)
    (hempty : ∀ bits, table bits = 0) :
    IsBinaryAffineSupport ⟨n, table⟩ := by
  refine ⟨[((fun _ => 0), 1)], ?_⟩
  intro bits
  simp [SymPlGH.GHStatement.BinaryAffineSupport,
    SymPlGH.GHStatement.binaryAffineRowEval, hempty]

/-- Every nonaffine support has a supported word. -/
theorem caiFuNonaffineSupport_nonempty
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin n → Fin 2) → K)
    (hnonaffine : ¬ IsBinaryAffineSupport ⟨n, table⟩) :
    ∃ bits, table bits ≠ 0 := by
  by_contra hnone
  have hempty : ∀ bits, table bits = 0 := by
    intro bits
    by_contra hnonzero
    exact hnone ⟨bits, hnonzero⟩
  exact hnonaffine (caiFuEmptyTable_affineSupport table hempty)

/-- The nonzero scalar chosen for a Boolean table can be divided out
inside an algebraic support test, while physical tables retain it. -/
theorem caiFuScaledBoolean_normalized
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin n → Fin 2) → K)
    (hscaled : CaiFuScaledBooleanTable table) :
    ∃ scalar : K, scalar ≠ 0 ∧
      (∀ bits, table bits / scalar = 0 ∨
        table bits / scalar = 1) ∧
      (∀ bits, table bits ≠ 0 ↔ table bits / scalar ≠ 0) := by
  obtain ⟨scalar, hscalar, htable⟩ := hscaled
  refine ⟨scalar, hscalar, ?_, ?_⟩
  · intro bits
    rcases htable bits with hzero | hone
    · simp [hzero]
    · simp [hone, hscalar]
  · intro bits
    constructor
    · intro hnonzero
      exact div_ne_zero hnonzero hscalar
    · intro hnonzero hzero
      exact hnonzero (by simp [hzero])

/-- Every nullary table has affine support: the support is either
empty or the unique Boolean word. -/
theorem caiFuNullaryTable_affineSupport
    {K : Type} [Field K]
    (table : (Fin 0 → Fin 2) → K) :
    IsBinaryAffineSupport ⟨0, table⟩ := by
  by_cases hnonempty : ∃ bits, table bits ≠ 0
  · apply SymPlGH.GHStatement.IsBinaryAffineSupport.of_tripleXor
      ⟨0, table⟩ hnonempty
    intro x y z hx hy hz
    have heq : binaryXor (binaryXor x y) z = x := by
      funext port
      exact Fin.elim0 port
    rwa [heq]
  · apply caiFuEmptyTable_affineSupport
    intro bits
    by_contra hnonzero
    exact hnonempty ⟨bits, hnonzero⟩

/-- Every unary Boolean support is affine, regardless of its two
coefficients. Triple XOR of three unary words is one of them. -/
theorem caiFuUnaryTable_affineSupport
    {K : Type} [Field K]
    (table : (Fin 1 → Fin 2) → K) :
    IsBinaryAffineSupport ⟨1, table⟩ := by
  by_cases hnonempty : ∃ bits, table bits ≠ 0
  · apply SymPlGH.GHStatement.IsBinaryAffineSupport.of_tripleXor
      ⟨1, table⟩ hnonempty
    intro x y z hx hy hz
    have hbit : ∀ a b c : Fin 2,
        a + b + c = a ∨ a + b + c = b ∨ a + b + c = c := by
      decide
    have hword : binaryXor (binaryXor x y) z = x ∨
        binaryXor (binaryXor x y) z = y ∨
        binaryXor (binaryXor x y) z = z := by
      rcases hbit (x 0) (y 0) (z 0) with h | h | h
      · left
        funext port
        fin_cases port
        exact h
      · right
        left
        funext port
        fin_cases port
        exact h
      · right
        right
        funext port
        fin_cases port
        exact h
    rcases hword with h | h | h
    · rwa [h]
    · rwa [h]
    · rwa [h]
  · apply caiFuEmptyTable_affineSupport
    intro bits
    by_contra hnonzero
    exact hnonempty ⟨bits, hnonzero⟩

end SymPlGH.Bridge
