module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTGuardedPair
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTCosetMembership

/-!
# Exact merged CRT coset for a guarded pair of cyclic solvers

The two successful component cosets are canonical and have the same
declared dimension. Their coordinatewise CRT merge denotes precisely
the original product-modulus system's numeric solutions.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- A successful guarded pair merges to a canonical product coset
at the original source dimension. -/
theorem cyclicCRTGuardedPair_mergeValid
    {m n : ℕ} (hcoprime : m.Coprime n)
    (left : SizedSolver m) (right : SizedSolver n)
    (system : SystemWord) (cosets : CosetWord × CosetWord)
    (hrun : (cyclicCRTGuardedPairProgram left right).run
      system = some cosets) :
    (crtMergeCoset m n hcoprime cosets.1 cosets.2).1 =
      system.1 ∧
    CosetValid (m * n)
      (crtMergeCoset m n hcoprime
        cosets.1 cosets.2) := by
  obtain ⟨_, hleftWidth, hrightWidth, hleftValid,
    hrightValid⟩ :=
    cyclicCRTGuardedPairProgram_someValid
      left right system cosets hrun
  refine ⟨by simpa [crtMergeCoset] using hleftWidth, ?_⟩
  exact crtMergeCoset_valid m n hcoprime
    cosets.1 cosets.2 hleftValid hrightValid
      (hrightWidth.trans hleftWidth.symm)

/-- Every canonical merged label is a source solution and every
source solution belongs to the merged coset. -/
theorem cyclicCRTGuardedPair_mergeExact
    {m n : ℕ} (hcoprime : m.Coprime n)
    (left : SizedSolver m) (right : SizedSolver n)
    (system : SystemWord) (cosets : CosetWord × CosetWord)
    (hrun : (cyclicCRTGuardedPairProgram left right).run
      system = some cosets) (labels : List ℕ) :
    CosetContains (m * n)
      (crtMergeCoset m n hcoprime
        cosets.1 cosets.2) labels ↔
      SystemSolution (m * n) system labels := by
  obtain ⟨hsource, hleftWidth, hrightWidth,
    hleftValid, hrightValid⟩ :=
    cyclicCRTGuardedPairProgram_someValid
      left right system cosets hrun
  have hleftExact :=
    (cyclicCRTGuardedPairProgram_someExactComponents
      left right system cosets hrun
        (labels.map fun value => value % m)).1
  have hrightExact :=
    (cyclicCRTGuardedPairProgram_someExactComponents
      left right system cosets hrun
        (labels.map fun value => value % n)).2
  have hmerged := crtMergeCoset_contains_iff
    m n hcoprime cosets.1 cosets.2
      hleftValid hrightValid
      (hrightWidth.trans hleftWidth.symm) labels
  constructor
  · intro hcontains
    obtain ⟨hlength, hbound, hleftContains,
      hrightContains⟩ := hmerged.1 hcontains
    exact (cyclicComponentSystem_pair_solution_iff
      m n hcoprime left.positive right.positive
        system hsource labels
        (hlength.trans hleftWidth) hbound).2
          ⟨hleftExact.1 hleftContains,
            hrightExact.1 hrightContains⟩
  · intro hsolution
    have hcomponents :=
      (cyclicComponentSystem_pair_solution_iff
        m n hcoprime left.positive right.positive
          system hsource labels hsolution.2.1
          hsolution.2.2.1).1 hsolution
    exact hmerged.2
      ⟨hsolution.2.1.trans hleftWidth.symm,
        hsolution.2.2.1,
        hleftExact.2 hcomponents.1,
        hrightExact.2 hcomponents.2⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
