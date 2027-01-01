module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSourceSelectedStep
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerMixedOrderTorsionCap
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerLayerSchedule

/-!
# Exact source sum for the paid capped prime-power trace

The fixed torsion bound makes the capped standard-TM2 fold execute the
entire guarded row clock. The dependent source witness then identifies
the actual printed block values with the initial quadratic sum times
the surviving source sum.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical BigOperators

universe u

/-- Fixed field torsion supplies constants that work for every source
state sharing this prime, exponent, and root. -/
theorem Presentation.exists_uniform_capped_guarded_trace_witness
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : root ^ (p ^ a) = 1) :
    ∃ phaseBound blockBound : ℕ,
      ∀ {A : Type u} [AddCommGroup A] [Fintype A]
        {phase : A → ℂ} {width : ℕ},
      ∀ (state : PrimePowerSourceState P embedding
        p a width phase), state.root = root →
      let cap := P.quadraticAutomaticBlockTraceCap
        p a state.rows.length phaseBound blockBound
      let output :=
        (P.quadraticGuardedBlockTraceCappedFoldProgram
          p a hp ha root).run
          (cap, ((state.rows, state.phases), []))
      ∃ finalWitness : PrimePowerSourceWitness.{u}
          P embedding p a,
        finalWitness.state.root = state.root ∧
        (finalWitness.state.rows,
          finalWitness.state.phases) = output.2.1 ∧
        output.1 = cap ∧
        (∑ x : A, phase x) =
          embedding output.2.2.prod * finalWitness.sum ∧
        ¬ IsUnit
          (((primePowerRawGramSelectProgram p a).run
            finalWitness.state.rows).2.2.2 :
              ZMod (p ^ a)) := by
  obtain ⟨phaseBound, blockBound, hcap⟩ :=
    P.exists_guardedBlockTrace_uniform_exact_cap
      p a hp ha root hroot
  refine ⟨phaseBound, blockBound, ?_⟩
  intro A _ _ phase width state hrootState
  rw [← hrootState] at hcap ⊢
  let initial : PrimePowerSourceWitness.{u}
      P embedding p a :=
    PrimePowerSourceWitness.ofState state
  have hvalid : P.PrimePowerMixedOrderShapeValid
      p a (state.rows, state.phases) := by
    refine ⟨?_, ?_⟩
    · rw [state.square.1]
      exact state.square
    · exact state.phaseLength.trans state.square.1.symm
  have hpaid := hcap state.rows state.phases hvalid
    state.phases_torsion
  let final := foldWords
    (P.quadraticGuardedBlockTraceTickProgram
      p a hp ha state.root).run
    (((state.rows, state.phases), []),
      state.rows.map fun _ => ())
  obtain ⟨finalWitness, hrootFinal,
      hphysical, hfactor⟩ :=
    initial.exists_guarded_fold_witness
      hp ha state.root rfl []
      (state.rows.map fun _ => ())
  have hstop : final.1.1.length = 0 ∨
      (primePowerRawSelectedDivisibleProgram p a).run
        final.1.1 = true := by
    have h := P.quadraticGuardedBlockTraceFold_stops_of_square
      p a hp ha state.root
      (state.rows, state.phases) [] hvalid
    simpa [final] using h
  have hnoUnit : ¬ IsUnit
      (((primePowerRawGramSelectProgram p a).run
        finalWitness.state.rows).2.2.2 :
          ZMod (p ^ a)) := by
    have hrow : finalWitness.state.rows = final.1.1 :=
      congrArg Prod.fst hphysical
    rw [hrow]
    rcases hstop with hempty | hguard
    · intro hunit
      obtain ⟨i, hi, -, -, -, -⟩ :=
        primePowerRawGramSelectProgram_unit_physical
          p a hp ha final.1.1 hunit
      omega
    · exact
        (primePowerRawSelectedDivisibleProgram_true_iff
          p a hp ha final.1.1).1 hguard
  refine ⟨finalWitness, hrootFinal, ?_, ?_, ?_, hnoUnit⟩
  · rw [hpaid]
    exact hphysical
  · rw [hpaid]
  · rw [hpaid]
    dsimp only [initial, PrimePowerSourceWitness.ofState,
      PrimePowerSourceWitness.sum] at hfactor
    simpa only [List.map_nil, List.prod_nil,
      one_mul, map_list_prod,
      PrimePowerSourceWitness.sum] using hfactor

/-- The same construction-time cap constants make the paid physical
layer exact for every source state with this prime-power root. -/
theorem Presentation.exists_uniform_paid_layer_lower_witness
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : root ^ (p ^ a) = 1) :
    ∃ phaseBound blockBound : ℕ,
      ∀ {A : Type u} [AddCommGroup A] [Fintype A]
        {phase : A → ℂ} {width : ℕ},
      ∀ (state : PrimePowerSourceState P embedding
        p a width phase), state.root = root →
      let cap := P.quadraticAutomaticBlockTraceCap
        p a state.rows.length phaseBound blockBound
      let output :=
        (P.quadraticMixedOrderLayerProgram
          p a hp ha root).run
          (cap, ((state.rows, state.phases), []))
      ∃ lowerWitness : PrimePowerSourceWitness.{u}
          P embedding p (a - 1),
        lowerWitness.state.root = state.root ^ p ∧
        (lowerWitness.state.rows,
          lowerWitness.state.phases) = output.2.1 ∧
        output.1 = cap ∧
        (∑ x : A, phase x) =
          embedding output.2.2.prod * lowerWitness.sum := by
  obtain ⟨phaseBound, blockBound, hbound⟩ :=
    Presentation.exists_uniform_capped_guarded_trace_witness
      P embedding p a hp ha root hroot
  refine ⟨phaseBound, blockBound, ?_⟩
  intro A _ _ phase width state hrootState
  rw [← hrootState] at hbound ⊢
  obtain ⟨finalWitness, hrootFinal, hphysical,
      hcap, hfactor, hnoUnit⟩ :=
    hbound state rfl
  letI : AddCommGroup finalWitness.Carrier :=
    finalWitness.group
  letI : Fintype finalWitness.Carrier :=
    finalWitness.finite
  obtain ⟨lowerState, hrootLower, hrowsLower,
      hphasesLower, -, -⟩ :=
    finalWitness.state.exists_noUnit_lower
      hp ha hnoUnit
  let lowerWitness : PrimePowerSourceWitness.{u}
      P embedding p (a - 1) := {
    Carrier := finalWitness.Carrier
    group := finalWitness.group
    finite := finalWitness.finite
    phase := finalWitness.phase
    width := finalWitness.width
    state := lowerState
  }
  refine ⟨lowerWitness, ?_, ?_, ?_, ?_⟩
  · exact hrootLower.trans (congrArg (· ^ p) hrootFinal)
  · rw [P.quadraticMixedOrderLayerProgram_run]
    change (lowerState.rows, lowerState.phases) = _
    rw [hrowsLower, hphasesLower]
    exact congrArg
      (fun state : List (List ℕ) × List P.K =>
        ((primePowerGramLevelDropProgram p).run state.1,
          state.2)) hphysical
  · rw [P.quadraticMixedOrderLayerProgram_run]
    exact hcap
  · rw [P.quadraticMixedOrderLayerProgram_run]
    simpa only [PrimePowerSourceWitness.sum] using hfactor

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
