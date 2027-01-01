module

public import SymPlGH.Even.Direct.MacroReplay

/-!
# The move identities at the prefixes of the replay

Lemma 14.34. The moves of Lemma 14.22 are
asked only at the states the replay of an input reaches: an invariant `good x clock s` holds at the seed, every move
keeps it together with the state predicate of Lemma 14.23 (`StateDenotes`) and the value up to the ledger, and every
state with the invariant fits the polynomial bound of Lemma 14.23 (`PrefixMoves`). At the end of the
schedule the final state
writes the empty live map and `ι(value) = ι(factor) · ι(c) · Z_prog` (`PrefixMoves.result`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped NumberField BigOperators

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

variable [NumberField (Fld D d)]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
  (embedding : ScalarLedger G k →* S.unit (Fld D d))
  {K' : Type} [Field K'] [StarRing K'] (ι : Fld D d →+* K')

/-- **The move identities at the prefixes of the replay** (Lemmas 14.21, 14.22 and 14.23), over a replay table `T` on an
extension `ι: 𝔽 → K'` of the field of the datum: an invariant `good` of the states at every clock of the replay of
an input, holding at the seed with the state predicate of Lemma 14.23 and the source identity (Section 14); every move
of the schedule (the tag move with the retirement of Lemma 14.22) keeps the invariant and the state predicate and the
value up to its ledger (Section 14); every state with the invariant at a clock of the
schedule fits the polynomial allowance (Lemma 14.23). -/
structure PrefixMoves (T : ReplayTable K') (shoreBit : Input D → ℕ → Bool)
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits) where
  good : Input D → ℕ → DirectState MacroState G k → Prop
  seedGood : ∀ x, good x 0 (design.seed.run x)
  seedDenotes : ∀ x, StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x 0) (design.seed.run x).1
  seedValue : ∀ x, ι (fieldedValue D.presentation x.val.val.val.val) =
    ι (design.factor.run x) * (ι (ledgerValue S embedding (design.seed.run x).2) *
      stateDenote T.alphabet (design.seed.run x).1)
  step : ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active),
    ∀ s : DirectState MacroState G k, good x clock s →
    StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x clock) s.1 →
    let u := (design.move cut.physicalTag).run (s, (trace D x).get ⟨clock,active⟩)
    good x (clock+1) u ∧
    StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x (clock+1)) u.1 ∧
    ι (ledgerValue S embedding s.2) * stateDenote T.alphabet s.1 =
      ι (ledgerValue S embedding u.2) * stateDenote T.alphabet u.1
  fits : ∀ x clock s, clock ≤ (trace D x).length → good x clock s →
    (directStateBits macroStateBits G k).size s ≤ design.coefficient * ((InputBits D).size x+1)^design.degree

variable {S embedding ι}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The replay invariant at the end of the schedule** (Section 14): the final state has the invariant, writes the
empty live map and `ι(value) = ι(factor) · ι(c) · Z_prog`. -/
theorem PrefixMoves.result {T : ReplayTable K'} {shoreBit : Input D → ℕ → Bool}
    {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    (moves : PrefixMoves S embedding ι T shoreBit design) (x : Input D) :
    moves.good x (trace D x).length (design.replay.run x) ∧
    StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x (trace D x).length) (design.replay.run x).1 ∧
      ι (fieldedValue D.presentation x.val.val.val.val) =
        ι (design.factor.run x) * (ι (ledgerValue S embedding (design.replay.run x).2) *
          stateDenote T.alphabet (design.replay.run x).1) := by
  let inv := fun clock (s : DirectState MacroState G k) =>
    moves.good x clock s ∧
    StateDenotes T (design.seed.run x).1 (liveMapAt shoreBit x clock) s.1 ∧
    ι (fieldedValue D.presentation x.val.val.val.val) =
      ι (design.factor.run x) * (ι (ledgerValue S embedding s.2) * stateDenote T.alphabet s.1)
  have atClock : ∀ n, n ≤ (trace D x).length →
      inv n (stateAfter design.advance.run (design.seed.run x) ((trace D x).take n)) := by
    refine fieldedEvenCheckerboardReplay_atClock D.residuePalette (directStateBits macroStateBits G k)
      design.advance x.val.val x.val.property.1 (design.seed.run x) inv
      ⟨moves.seedGood x, moves.seedDenotes x, moves.seedValue x⟩ ?_
    intro clock active row cut current h
    have dispatch : design.advance.run (current,(trace D x).get ⟨clock,active⟩) =
        (design.move cut.physicalTag).run (current,(trace D x).get ⟨clock,active⟩) :=
      fieldedCheckerboardMoveProgram_run_cut (directStateBits macroStateBits G k) design.move design.reset current cut
    change inv (clock+1) (design.advance.run (current,(trace D x).get ⟨clock,active⟩))
    rw [dispatch]
    obtain ⟨good,state,val⟩ := moves.step x clock active cut current h.1 h.2.1
    exact ⟨good,state,(h.2.2.trans (congrArg (ι (design.factor.run x) * ·) val))⟩
  have last : design.replay.run x = stateAfter design.advance.run (design.seed.run x) (trace D x) :=
    fieldedCheckerboardReplayProgram_run_of_prefixBound D.residuePalette (directStateBits macroStateBits G k)
      design.advance (InputBits D) (fieldedNonzeroConnectedEdgefulProgram D.residuePalette) design.seed design.reset
      design.coefficient design.degree x (fun n hn => moves.fits x n _ hn (atClock n hn).1)
  have done := atClock (trace D x).length le_rfl
  rw [List.take_length,← last] at done
  exact done

end SymPlGH.Record.Direct
