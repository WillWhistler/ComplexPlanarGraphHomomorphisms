module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerMixedOrderTraceCap
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerFieldTorsionCap

/-!
# Fixed-field torsion bound for the guarded mixed-order trace

A unit selected raw Gram cell is physically present, so the
automatic pivot chooses a certified cyclic or two-generator block.
This permits the physical phase and direct-block torsion
proofs to run without an invertible full Gram. The no-unit guard
holds its state, preserving the same catalog.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable abbrev PresentedQuadraticPrimePowerMixedOrderTorsionCap.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerMixedOrderTorsionCap

/-- A paid selected unit block preserves fixed `2p^a` torsion in
the physical generator phase row, with no full determinant premise. -/
theorem Presentation.quadraticAutomaticStepProgram_torsion_of_selectedUnit
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : root ^ (p ^ a) = 1)
    (gram : List (List ℕ)) (phases : List P.K)
    (hvalid : P.PrimePowerMixedOrderShapeValid
      p a (gram, phases))
    (hunit : IsUnit
      (((primePowerRawGramSelectProgram p a).run
        gram).2.2.2 : ZMod (p ^ a)))
    (hphase : ∀ q ∈ phases,
      q ^ (2 * (p ^ a)) = 1) :
    ∀ q ∈ ((P.quadraticAutomaticStepProgram
      p a hp ha root).run (gram, phases)).2,
      q ^ (2 * (p ^ a)) = 1 := by
  obtain ⟨first, hfirst, second, hsecond,
      hposition, hcross⟩ :=
    primePowerRawGramSelectProgram_unit_physical
      p a hp ha gram hunit
  rcases primePowerAutomaticPivotProgram_sound_of_unitEntry
      p a gram.length hp ha gram hvalid.1
      first hfirst second hsecond hposition hcross with
    hcyclic | hpair
  · obtain ⟨pivot, hpivot, htag, -⟩ := hcyclic
    rw [P.quadraticAutomaticStepProgram_run, htag]
    simpa [P.quadraticSchurCyclicStepProgram_run] using
      (P.quadraticSchurPhysicalPhaseRowProgram_torsion
        p a gram.length hp ha root hroot
        pivot hpivot gram phases
        hvalid.1 hvalid.2 hphase)
  · obtain ⟨htag, hfirstWidth, hsecondWidth,
      -, -⟩ := hpair
    rw [P.quadraticAutomaticStepProgram_run, htag]
    simpa [P.quadraticSchurPairStepProgram_run] using
      (P.quadraticPairPhysicalPhaseRowProgram_torsion
        p a gram.length hp ha root hroot
        first second hfirstWidth hsecondWidth
        gram phases hvalid.1 hvalid.2 hphase)

/-- Every guarded trace prefix keeps its field phase row in the
same fixed torsion catalog. -/
theorem Presentation.quadraticGuardedBlockTracePrefix_torsion
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : root ^ (p ^ a) = 1)
    (gram : List (List ℕ))
    (phases values : List P.K)
    (hvalid : P.PrimePowerMixedOrderShapeValid
      p a (gram, phases))
    (hphase : ∀ q ∈ phases,
      q ^ (2 * (p ^ a)) = 1)
    (consumed : List Unit) :
    ∀ q ∈ (stateAfter
      (P.quadraticGuardedBlockTraceTickProgram
        p a hp ha root).run
      ((gram, phases), values) consumed).1.2,
      q ^ (2 * (p ^ a)) = 1 := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa [stateAfter] using hphase
  | append_singleton prior tick ih =>
      cases tick
      let current := stateAfter
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
        ((gram, phases), values) prior
      have hcurrentValid :
          P.PrimePowerMixedOrderShapeValid p a current.1 :=
        (P.quadraticGuardedBlockTracePrefix_bounds
          p a hp ha root (gram, phases) values
          hvalid prior).1
      have hcurrentPhase : ∀ q ∈ current.1.2,
          q ^ (2 * (p ^ a)) = 1 := ih
      rw [stateAfter_append_singleton]
      by_cases hunit : IsUnit
          (((primePowerRawGramSelectProgram p a).run
            current.1.1).2.2.2 : ZMod (p ^ a))
      · rw [P.quadraticGuardedBlockTraceTickProgram_unit
          p a hp ha root current.1 current.2 () hunit]
        rcases current with ⟨⟨currentGram,
          currentPhases⟩, currentValues⟩
        rw [P.quadraticAutomaticBlockTraceTickProgram_run]
        have hshape :=
          P.quadraticAutomaticStepProgram_shape_of_selectedUnit
            p a currentGram.length hp ha root
            currentGram currentPhases
            hcurrentValid.1 hcurrentValid.2 hunit
        obtain ⟨newWidth, hlt, -, -⟩ := hshape
        have hnonempty : currentGram.length ≠ 0 := by
          omega
        have hdec : decide (currentGram.length = 0) =
            false := by simp [hnonempty]
        rw [hdec]
        exact P.quadraticAutomaticStepProgram_torsion_of_selectedUnit
          p a hp ha root hroot currentGram currentPhases
          hcurrentValid hunit hcurrentPhase
      · rw [P.quadraticGuardedBlockTraceTickProgram_noUnit
          p a hp ha root current.1 current.2 () hunit]
        exact hcurrentPhase

/-- A selected unit block emits a value in one fixed finite
catalog of direct cyclic and pair sums. -/
theorem Presentation.exists_guardedBlock_bit_bound_of_torsion
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : root ^ (p ^ a) = 1) :
    ∃ bound : ℕ,
      ∀ gram : List (List ℕ),
      ∀ phases : List P.K,
      P.PrimePowerMixedOrderShapeValid
        p a (gram, phases) →
      IsUnit
        (((primePowerRawGramSelectProgram p a).run
          gram).2.2.2 : ZMod (p ^ a)) →
      (∀ q ∈ phases, q ^ (2 * (p ^ a)) = 1) →
      (E P).size
        ((P.quadraticAutomaticBlockValueProgram
          p a hp ha root).run (gram, phases)) ≤ bound := by
  have horder : 0 < 2 * (p ^ a) := by
    have hm := pow_pos hp.pos a
    omega
  obtain ⟨cyclicBound, hcyclicBound⟩ :=
    P.exists_cyclicBlock_bit_bound_of_torsion
      (2 * (p ^ a)) (p ^ a) horder
  obtain ⟨pairBound, hpairBound⟩ :=
    P.exists_pairBlock_bit_bound_of_torsion
      (2 * (p ^ a)) (p ^ a) horder
  refine ⟨max cyclicBound pairBound, ?_⟩
  intro gram phases hvalid hunit hphases
  have hphaseRead (index : ℕ)
      (hindex : index < gram.length) :
      (phases[index]?.getD 1) ^
        (2 * (p ^ a)) = 1 := by
    have hphaseIndex : index < phases.length := by
      rw [hvalid.2]
      exact hindex
    rw [List.getElem?_eq_getElem hphaseIndex]
    simpa only [Option.getD_some] using
      hphases phases[index]
        (List.getElem_mem hphaseIndex)
  have hpolar (residue : ℕ) :
      (root ^ residue) ^ (2 * (p ^ a)) = 1 :=
    primePowerPolar_pow_two_modulus P
      (p ^ a) residue root hroot
  obtain ⟨first, hfirst, second, hsecond,
      hposition, hcross⟩ :=
    primePowerRawGramSelectProgram_unit_physical
      p a hp ha gram hunit
  rcases primePowerAutomaticPivotProgram_sound_of_unitEntry
      p a gram.length hp ha gram hvalid.1
      first hfirst second hsecond hposition hcross with
    hcyclic | hpair
  · obtain ⟨pivot, hpivot, htag, -⟩ := hcyclic
    rw [P.quadraticAutomaticBlockValueProgram_cyclic
      p a gram.length hp ha root gram phases
      hvalid.1 pivot second hpivot htag]
    exact (hcyclicBound
      (phases[pivot]?.getD 1)
      (root ^ primePowerGramRead gram pivot pivot)
      (hphaseRead pivot hpivot)
      (hpolar _)).trans (Nat.le_max_left _ _)
  · obtain ⟨htag, hfirstWidth, hsecondWidth,
      -, -⟩ := hpair
    rw [P.quadraticAutomaticBlockValueProgram_pair
      p a gram.length hp ha root gram phases
      hvalid.1 first second hfirstWidth
      hsecondWidth htag]
    exact (hpairBound
      (phases[first]?.getD 1)
      (phases[second]?.getD 1)
      (root ^ primePowerGramRead gram first first)
      (root ^ primePowerGramRead gram second second)
      (root ^ primePowerGramRead gram first second)
      (hphaseRead first hfirstWidth)
      (hphaseRead second hsecondWidth)
      (hpolar _) (hpolar _) (hpolar _)).trans
        (Nat.le_max_right _ _)

/-- All values appended by the guarded trace share one fixed
field-encoding bound. A held no-unit state adds no value. -/
theorem Presentation.exists_guardedBlockTracePrefix_bit_bound
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : root ^ (p ^ a) = 1) :
    ∃ bound : ℕ,
      ∀ gram : List (List ℕ),
      ∀ phases : List P.K,
      P.PrimePowerMixedOrderShapeValid
        p a (gram, phases) →
      (∀ q ∈ phases,
        q ^ (2 * (p ^ a)) = 1) →
      ∀ consumed : List Unit,
      ∀ value ∈ (stateAfter
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
        ((gram, phases), []) consumed).2,
        (E P).size value ≤ bound := by
  obtain ⟨bound, hblockValue⟩ :=
    P.exists_guardedBlock_bit_bound_of_torsion
      p a hp ha root hroot
  refine ⟨bound, ?_⟩
  intro gram phases hvalid hphase consumed
  induction consumed using List.reverseRecOn with
  | nil => simp [stateAfter]
  | append_singleton prior tick ih =>
      cases tick
      let current := stateAfter
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
        ((gram, phases), []) prior
      have hcurrentValid :
          P.PrimePowerMixedOrderShapeValid p a current.1 :=
        (P.quadraticGuardedBlockTracePrefix_bounds
          p a hp ha root (gram, phases) []
          hvalid prior).1
      have hcurrentPhase : ∀ q ∈ current.1.2,
          q ^ (2 * (p ^ a)) = 1 :=
        P.quadraticGuardedBlockTracePrefix_torsion
          p a hp ha root hroot gram phases []
          hvalid hphase prior
      have hpriorValues : ∀ value ∈ current.2,
          (E P).size value ≤ bound := ih
      rw [stateAfter_append_singleton]
      by_cases hunit : IsUnit
          (((primePowerRawGramSelectProgram p a).run
            current.1.1).2.2.2 : ZMod (p ^ a))
      · rw [P.quadraticGuardedBlockTraceTickProgram_unit
          p a hp ha root current.1 current.2 () hunit]
        rcases current with ⟨⟨currentGram,
          currentPhases⟩, currentValues⟩
        rw [P.quadraticAutomaticBlockTraceTickProgram_run]
        obtain ⟨newWidth, hlt, -, -⟩ :=
          P.quadraticAutomaticStepProgram_shape_of_selectedUnit
            p a currentGram.length hp ha root
            currentGram currentPhases
            hcurrentValid.1 hcurrentValid.2 hunit
        have hnonempty : currentGram.length ≠ 0 := by
          omega
        have hdec : decide (currentGram.length = 0) =
            false := by simp [hnonempty]
        rw [hdec]
        intro value hvalue
        rcases List.mem_append.mp hvalue with
          hprior | happend
        · exact hpriorValues value hprior
        · have hvalue' : value =
            (P.quadraticAutomaticBlockValueProgram
              p a hp ha root).run
                (currentGram, currentPhases) := by
            simpa only [List.mem_singleton] using happend
          rw [hvalue']
          exact hblockValue currentGram currentPhases
            hcurrentValid hunit hcurrentPhase
      · rw [P.quadraticGuardedBlockTraceTickProgram_noUnit
          p a hp ha root current.1 current.2 () hunit]
        exact hpriorValues

/-- Fixed torsion yields two input-independent constants making
the source-row capped standard-TM2 guard exactly equal to its full
physical trace for every canonical mixed-order square. -/
theorem Presentation.exists_guardedBlockTrace_uniform_exact_cap
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : root ^ (p ^ a) = 1) :
    ∃ phaseBound blockBound : ℕ,
      ∀ gram : List (List ℕ),
      ∀ phases : List P.K,
      P.PrimePowerMixedOrderShapeValid
        p a (gram, phases) →
      (∀ q ∈ phases,
        q ^ (2 * (p ^ a)) = 1) →
      (P.quadraticGuardedBlockTraceCappedFoldProgram
        p a hp ha root).run
          (P.quadraticAutomaticBlockTraceCap
              p a gram.length phaseBound blockBound,
            ((gram, phases), [])) =
        (P.quadraticAutomaticBlockTraceCap
            p a gram.length phaseBound blockBound,
          foldWords
            (P.quadraticGuardedBlockTraceTickProgram
              p a hp ha root).run
            (((gram, phases), []),
              gram.map fun _ => ())) := by
  have horder : 0 < 2 * (p ^ a) := by
    have hm := pow_pos hp.pos a
    omega
  obtain ⟨phaseBound, hphaseBit⟩ :=
    P.exists_torsion_bit_bound
      (2 * (p ^ a)) horder
  obtain ⟨blockBound, hblockBit⟩ :=
    P.exists_guardedBlockTracePrefix_bit_bound
      p a hp ha root hroot
  refine ⟨phaseBound, blockBound, ?_⟩
  intro gram phases hvalid hphase
  apply P.quadraticGuardedBlockTraceCappedFoldProgram_exact_of_fieldBounds
    p a hp ha root gram phases hvalid
      phaseBound blockBound
  · intro consumed q hq
    exact hphaseBit q
      (P.quadraticGuardedBlockTracePrefix_torsion
        p a hp ha root hroot gram phases []
        hvalid hphase consumed q hq)
  · exact hblockBit gram phases hvalid hphase

end SymPlGH.Statement
