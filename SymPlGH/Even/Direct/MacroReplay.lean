module

public import SymPlGH.Even.Direct.LiveMap
public import SymPlGH.Evaluation.Sorted

/-!
# The direct replay on `MacroState`: the move obligations and the record block

See Lemma 14.38. With the state predicates of Lemma 14.23
on `MacroState` (`macroStateSemantics`), the fourteen fields of `DirectObligations` split
into

* `MoveIdentities`: the seed, the five tag moves, retirement and the charges (Section 14);
* `RecordObligations`: the record identities of Section 14 on terminal states.

`liveMapAt_final_count`: at the end of the schedule the live map has no dart (by
`fieldedEvenCheckerboardTraceProgram_terminal` and `…ScheduleProgram_terminates`), so the
final state is terminal (`terminalState_of_denotes`) and the record block applies.

The replay table lives over an extension `ι : 𝔽 → K'` of the field of the datum (orthonormal
letter coordinates need square roots). `MoveIdentities.final` carries the invariant
`ι(value) = ι(factor) · ι(c) · Z_prog` through the schedule; the record identities give
`Z_prog = ι(Σ F(z))` at the terminal state, and the injectivity of `ι` returns the equation
to `𝔽` (`MoveIdentities.valueInFP`, **(Lemma 14.38)**).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open scoped NumberField BigOperators

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- At the end of the schedule the live map is empty. -/
theorem liveMapAt_final_count (shoreBit : Input D → ℕ → Bool) (x : Input D) :
    (liveMapAt shoreBit x (trace D x).length).count = 0 := by
  have terminal := fieldedEvenCheckerboardTraceProgram_terminal D.residuePalette x.val.val x.val.property.1
  have done := (fieldedEvenCheckerboardScheduleProgram_terminates D.residuePalette x.val.val x.val.property.1).1
  unfold liveMapAt LiveMap.ofSchedule
  simp only
  rw [terminal,done]
  rfl

variable [NumberField (Fld D d)]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
  (embedding : ScalarLedger G k →* S.unit (Fld D d))
  {K' : Type} [Field K'] [StarRing K'] (ι : Fld D d →+* K')

/-- **The move identities of Lemma 14.22** on `MacroState`, over a replay table `T` on an extension
`ι: 𝔽 → K'` of the field of the datum: the seed writes the first state and the source
identity (Section 14); each tag move writes the state of the next cut with the same value up
to its scalar (Section 14); retirement completes the
detached trees with the same value (Lemma 14.22); one move adds at most the input
charge and the charges fit the polynomial allowance (Lemma 14.23). Values are read in `K'`. -/
structure MoveIdentities (T : ReplayTable K') (shoreBit : Input D → ℕ → Bool)
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits) : Prop where
  seedDenotes : ∀ x, StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x 0) (design.seed.run x).1
  seedValue : ∀ x, ι (fieldedValue D.presentation x.val.val.val.val) =
    ι (design.factor.run x) * (ι (ledgerValue S embedding (design.seed.run x).2) *
      stateDenote T.alphabet (design.seed.run x).1)
  coreDenotes : ∀ (t : Fin 5) x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active),
    cut.physicalTag = t → ∀ s : DirectState MacroState G k, StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x clock) s.1 →
      StateWithDetached T (design.seed.run x).1 (liveMapAt shoreBit x (clock+1)) ((design.core t).run (s,(trace D x).get ⟨clock,active⟩)).1
  coreValue : ∀ (t : Fin 5) x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active),
    cut.physicalTag = t → ∀ s : DirectState MacroState G k, StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x clock) s.1 →
      ι (ledgerValue S embedding s.2) * stateDenote T.alphabet s.1 =
        ι (ledgerValue S embedding ((design.core t).run (s,(trace D x).get ⟨clock,active⟩)).2) *
          stateDenote T.alphabet ((design.core t).run (s,(trace D x).get ⟨clock,active⟩)).1
  retireDenotes : ∀ x clock (active : clock < (trace D x).length) (s : DirectState MacroState G k),
    StateWithDetached T (design.seed.run x).1 (liveMapAt shoreBit x (clock+1)) s.1 →
    StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x (clock+1))
      (design.retire.run (s,(trace D x).get ⟨clock,active⟩)).1
  retireValue : ∀ x clock (active : clock < (trace D x).length) (s : DirectState MacroState G k),
    StateWithDetached T (design.seed.run x).1 (liveMapAt shoreBit x (clock+1)) s.1 →
    ι (ledgerValue S embedding s.2) * stateDenote T.alphabet s.1 =
      ι (ledgerValue S embedding (design.retire.run (s,(trace D x).get ⟨clock,active⟩)).2) *
        stateDenote T.alphabet (design.retire.run (s,(trace D x).get ⟨clock,active⟩)).1
  moveCharge : ∀ (t : Fin 5) x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active),
    cut.physicalTag = t → ∀ s : DirectState MacroState G k, StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x clock) s.1 →
      (directStateBits macroStateBits G k).size ((design.move t).run (s,(trace D x).get ⟨clock,active⟩)) ≤
        (directStateBits macroStateBits G k).size s + design.charge x
  cap : ∀ x, (directStateBits macroStateBits G k).size (design.seed.run x) + (trace D x).length * design.charge x ≤
    design.coefficient * ((InputBits D).size x+1)^design.degree

variable {S embedding ι}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

set_option maxHeartbeats 1000000 in
/-- **The replay invariant at the end of the schedule** (Section 14): the final state writes
the empty live map and `ι(value) = ι(factor) · ι(c) · Z_prog`. -/
theorem MoveIdentities.final {T : ReplayTable K'} {shoreBit : Input D → ℕ → Bool}
    {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    (moves : MoveIdentities S embedding ι T shoreBit design) (x : Input D) :
    StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x (trace D x).length) (design.replay.run x).1 ∧
      ι (fieldedValue D.presentation x.val.val.val.val) =
        ι (design.factor.run x) * (ι (ledgerValue S embedding (design.replay.run x).2) *
          stateDenote T.alphabet (design.replay.run x).1) := by
  refine fieldedCheckerboardReplayProgram_of_stepCharges D.residuePalette (directStateBits macroStateBits G k)
    design.advance (InputBits D) (fieldedNonzeroConnectedEdgefulProgram D.residuePalette) design.seed design.reset
    design.coefficient design.degree x x.val.property.1
    (fun clock s => StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x clock) s.1 ∧
      ι (fieldedValue D.presentation x.val.val.val.val) =
        ι (design.factor.run x) * (ι (ledgerValue S embedding s.2) * stateDenote T.alphabet s.1))
    (design.charge x) ⟨moves.seedDenotes x,moves.seedValue x⟩ ?_ (moves.cap x)
  intro clock active cut current entered
  have dispatch : design.advance.run (current,(trace D x).get ⟨clock,active⟩) =
      (design.move cut.physicalTag).run (current,(trace D x).get ⟨clock,active⟩) :=
    fieldedCheckerboardMoveProgram_run_cut (directStateBits macroStateBits G k) design.move design.reset current cut
  change (StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x (clock+1)) (design.advance.run (current,(trace D x).get ⟨clock,active⟩)).1 ∧
      ι (fieldedValue D.presentation x.val.val.val.val) =
        ι (design.factor.run x) * (ι (ledgerValue S embedding (design.advance.run (current,(trace D x).get ⟨clock,active⟩)).2) *
          stateDenote T.alphabet (design.advance.run (current,(trace D x).get ⟨clock,active⟩)).1)) ∧
    (directStateBits macroStateBits G k).size (design.advance.run (current,(trace D x).get ⟨clock,active⟩)) ≤
      (directStateBits macroStateBits G k).size current + design.charge x
  rw [dispatch]
  have detachedState := moves.coreDenotes cut.physicalTag x clock active cut rfl current entered.1
  refine ⟨⟨moves.retireDenotes x clock active _ detachedState,?_⟩,moves.moveCharge cut.physicalTag x clock active cut rfl current
    entered.1⟩
  rw [entered.2,moves.coreValue cut.physicalTag x clock active cut rfl current entered.1,
    moves.retireValue x clock active _ detachedState]
  rfl

end SymPlGH.Record.Direct
