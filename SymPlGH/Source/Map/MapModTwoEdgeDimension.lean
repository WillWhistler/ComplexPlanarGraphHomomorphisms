module

public import SymPlGH.Source.Map.MapModTwoConnectedIncidence
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Dimension of the edge-invariant mod-two space

A fixed-point-free edge involution has one orbit per physical edge.
This identifies the dimension of edge-invariant dart functions with the
executable edge count.  The proof is independent of connectedness and
planarity.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation
open scoped Classical

variable (code : MapCode) (hwell : code.WellFormed)

/-- The proof-side edge pairing has exactly half as many orbits as darts. -/
theorem two_mul_pairingOrbitCount_eq_dartCount :
    2 * orbitCount (code.pairingPermutation hwell) =
      code.dartCount := by
  let pairing := code.pairingPermutation hwell
  have hnofix : ∀ dart : Fin code.dartCount,
      pairing dart ≠ dart := code.pairingPermutation_ne hwell
  have hfixed :
      Fintype.card {dart : Fin code.dartCount //
        pairing dart = dart} = 0 := by
    have : IsEmpty {dart : Fin code.dartCount //
        pairing dart = dart} :=
      ⟨fun ⟨dart, h⟩ => (hnofix dart h).elim⟩
    exact Fintype.card_eq_zero
  have hsupport : pairing.supportFinset = Finset.univ := by
    ext dart
    simp [Equiv.Perm.mem_supportFinset_iff, hnofix dart]
  have hallTwo : ∀ length ∈ pairing.cycleType,
      length = 2 := by
    intro length hlength
    rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hlength
    obtain ⟨cycle, hcycleMem, rfl⟩ := hlength
    have hcycleFinset : cycle ∈ pairing.cycleFactorsFinset :=
      Finset.mem_val.mp hcycleMem
    have hcycle :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycleFinset).1
    have hagree :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcycleFinset).2
    have hcycleSquare : cycle * cycle = 1 :=
      Equiv.ext fun dart => by
        change (cycle * cycle) dart =
          (1 : Equiv.Perm (Fin code.dartCount)) dart
        rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
        by_cases hdart : dart ∈ cycle.supportFinset
        · have hnext : cycle dart ∈ cycle.supportFinset :=
            Equiv.Perm.apply_mem_supportFinset.mpr hdart
          rw [hagree (cycle dart) hnext, hagree dart hdart]
          exact hwell.2.1 dart
        · have hfixedCycle : cycle dart = dart := by
            simpa [Equiv.Perm.mem_supportFinset_iff] using hdart
          rw [hfixedCycle, hfixedCycle]
    have horder : orderOf cycle ∣ 2 := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_two]
      exact hcycleSquare
    show cycle.supportFinset.card = 2
    have hlower := hcycle.two_le_card_supportFinset
    have horderEq := hcycle.orderOf
    have hupper : orderOf cycle ≤ 2 :=
      Nat.le_of_dvd (by omega) horder
    omega
  have hsum : pairing.cycleType.sum = code.dartCount := by
    rw [Equiv.Perm.sum_cycleType, hsupport,
      Finset.card_univ, Fintype.card_fin]
  unfold orbitCount
  rw [hfixed, add_zero]
  change 2 * pairing.cycleType.card = code.dartCount
  suffices hmult : ∀ type : Multiset ℕ,
      (∀ length ∈ type, length = 2) →
        type.sum = 2 * type.card by
    have := hmult _ hallTwo
    omega
  intro type htype
  induction type using Multiset.induction with
  | empty => simp
  | cons length rest inductionHypothesis =>
      simp only [Multiset.sum_cons, Multiset.card_cons]
      rw [htype length (Multiset.mem_cons_self length rest)]
      have hrest := inductionHypothesis
        (fun x hx => htype x (Multiset.mem_cons_of_mem hx))
      omega

/-- The edge-invariant space has one binary coordinate per physical edge. -/
theorem finrank_modTwoEdgeSubmodule_eq_edgeCount :
    Module.finrank (ZMod 2)
      ↥(code.modTwoEdgeSubmodule hwell) =
        code.edgeCount := by
  rw [finrank_invariantModTwoSubmodule]
  have hcount := code.two_mul_pairingOrbitCount_eq_dartCount hwell
  unfold edgeCount
  omega

end SymPlGH.Source.MapCode
