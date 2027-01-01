module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerLevelDrop
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticBlockTrace

/-!
# Paid mixed-order guard for the prime-power block trace

The ordinary automatic trace expects a unit pivot at every nonempty
state. A mixed-order state may instead have reached a smaller
exponent. This standard-TM2 guard inspects the raw selector's chosen
residue modulo `p`: a divisible selected residue leaves the state and
ordered block list fixed for level descent, while a unit selected
residue executes the ordinary paid block step.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerGuardedTrace := natBitEncoding
abbrev PresentedQuadraticPrimePowerGuardedTrace.NL := listBitEncoding N_presentedQuadraticPrimePowerGuardedTrace
open PresentedQuadraticPrimePowerGuardedTrace
abbrev PresentedQuadraticPrimePowerGuardedTrace.NLL := listBitEncoding NL
abbrev PresentedQuadraticPrimePowerGuardedTrace.Pair := prodBitEncoding N_presentedQuadraticPrimePowerGuardedTrace N_presentedQuadraticPrimePowerGuardedTrace
abbrev PresentedQuadraticPrimePowerGuardedTrace.Triple := prodBitEncoding N_presentedQuadraticPrimePowerGuardedTrace Pair

/-- Extract the value selected by the paid raw Gram scan. -/
noncomputable def primePowerRawSelectedValueProgram
    (p a : ℕ) :
    Program (List (List ℕ)) ℕ NLL N_presentedQuadraticPrimePowerGuardedTrace := by
  let positions : Program _ (ℕ × (ℕ × ℕ))
      NLL Triple :=
    (projectSecond N_presentedQuadraticPrimePowerGuardedTrace Triple).comp
      (primePowerRawGramSelectProgram p a)
  let secondValue : Program _ (ℕ × ℕ)
      NLL Pair :=
    (projectSecond N_presentedQuadraticPrimePowerGuardedTrace Pair).comp positions
  exact (projectSecond N_presentedQuadraticPrimePowerGuardedTrace N_presentedQuadraticPrimePowerGuardedTrace).comp secondValue

/-- The selected value program reads the value of the selected pivot. -/
@[simp] theorem primePowerRawSelectedValueProgram_run
    (p a : ℕ) (rows : List (List ℕ)) :
    (primePowerRawSelectedValueProgram p a).run rows =
      ((primePowerRawGramSelectProgram p a).run
        rows).2.2.2 := by
  simp [primePowerRawSelectedValueProgram]

/-- A standard binary quotient/remainder TM2 tests whether the
selected Gram residue is divisible by the fixed prime. -/
noncomputable def primePowerRawSelectedDivisibleProgram
    (p a : ℕ) :
    Program (List (List ℕ)) Bool NLL
      boolBitEncoding := by
  let selected : Program _ ℕ NLL N_presentedQuadraticPrimePowerGuardedTrace :=
    primePowerRawSelectedValueProgram p a
  let remainder : Program _ ℕ NLL N_presentedQuadraticPrimePowerGuardedTrace :=
    (projectSecond N_presentedQuadraticPrimePowerGuardedTrace N_presentedQuadraticPrimePowerGuardedTrace).comp
      (naturalDivMod.comp
        (selected.fanout (constant NLL N_presentedQuadraticPrimePowerGuardedTrace p)))
  exact equal.comp
    (remainder.fanout (constant NLL N_presentedQuadraticPrimePowerGuardedTrace 0))

/-- The divisibility test checks whether the selected value is divisible by `p`. -/
@[simp] theorem primePowerRawSelectedDivisibleProgram_run
    (p a : ℕ) (rows : List (List ℕ)) :
    (primePowerRawSelectedDivisibleProgram p a).run
      rows =
      decide
        (((primePowerRawGramSelectProgram p a).run
          rows).2.2.2 % p = 0) := by
  simp [primePowerRawSelectedDivisibleProgram]

/-- The paid divisibility guard is exactly the nonunit predicate at
every positive prime power, without a canonical-value assumption. -/
theorem primePowerRawSelectedDivisibleProgram_true_iff
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ)) :
    (primePowerRawSelectedDivisibleProgram p a).run
      rows = true ↔
      ¬ IsUnit
        (((primePowerRawGramSelectProgram p a).run
          rows).2.2.2 : ZMod (p ^ a)) := by
  rw [primePowerRawSelectedDivisibleProgram_run]
  simp [ZMod.isUnit_natCast_iff_not_dvd_pow hp ha,
    Nat.dvd_iff_mod_eq_zero]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith

namespace SymPlGH.Statement

open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_presentedQuadraticPrimePowerGuardedTrace := natBitEncoding
abbrev NL_presentedQuadraticPrimePowerGuardedTrace := listBitEncoding N_presentedQuadraticPrimePowerGuardedTrace
abbrev NLL_presentedQuadraticPrimePowerGuardedTrace := listBitEncoding NL_presentedQuadraticPrimePowerGuardedTrace
noncomputable abbrev PresentedQuadraticPrimePowerGuardedTrace.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerGuardedTrace
noncomputable abbrev PresentedQuadraticPrimePowerGuardedTrace.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticPrimePowerGuardedTrace.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL_presentedQuadraticPrimePowerGuardedTrace (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerGuardedTrace.Trace {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (State P) (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerGuardedTrace.CappedTrace {d : ℕ}
    (P : Presentation d) :=
  cappedThreadStateEncoding (Trace P)

/-- One guarded mixed-order tick. A no-unit selected residue holds
the physical state for exponent descent; otherwise the
paid automatic block step runs and appends its exact field value. -/
noncomputable def Presentation.quadraticGuardedBlockTraceTickProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program
      (((List (List ℕ) × List P.K) × List P.K) × Unit)
      ((List (List ℕ) × List P.K) × List P.K)
      (prodBitEncoding (Trace P) unitBitEncoding)
      (Trace P) := by
  let input := prodBitEncoding (Trace P) unitBitEncoding
  let prior : Program _ _ input (Trace P) :=
    projectFirst (Trace P) unitBitEncoding
  let state : Program _ _ input (State P) :=
    (projectFirst (State P) (EL P)).comp prior
  let gram : Program _ (List (List ℕ)) input NLL_presentedQuadraticPrimePowerGuardedTrace :=
    (projectFirst NLL_presentedQuadraticPrimePowerGuardedTrace (EL P)).comp state
  let noUnit : Program _ Bool input boolBitEncoding :=
    (primePowerRawSelectedDivisibleProgram p a).comp gram
  let ordinary : Program _ _ input (Trace P) :=
    P.quadraticAutomaticBlockTraceTickProgram
      p a hp ha root
  exact (selectByBool (Trace P)).comp
    (noUnit.fanout (prior.fanout ordinary))

/-- The guarded block trace tick program computes one tick. -/
@[simp] theorem Presentation.quadraticGuardedBlockTraceTickProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K) (tick : Unit) :
    (P.quadraticGuardedBlockTraceTickProgram
      p a hp ha root).run ((state, values), tick) =
      if (primePowerRawSelectedDivisibleProgram p a).run
          state.1 then
        (state, values)
      else
        (P.quadraticAutomaticBlockTraceTickProgram
          p a hp ha root).run
            ((state, values), tick) := by
  simp [Presentation.quadraticGuardedBlockTraceTickProgram]

/-- A paid nonunit selector pauses the block trace at exactly the
state certified for the source-paid modulus descent. -/
theorem Presentation.quadraticGuardedBlockTraceTickProgram_noUnit
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K) (tick : Unit)
    (hnoUnit : ¬ IsUnit
      (((primePowerRawGramSelectProgram p a).run
        state.1).2.2.2 : ZMod (p ^ a))) :
    (P.quadraticGuardedBlockTraceTickProgram
      p a hp ha root).run ((state, values), tick) =
        (state, values) := by
  rw [P.quadraticGuardedBlockTraceTickProgram_run]
  rw [(primePowerRawSelectedDivisibleProgram_true_iff
    p a hp ha state.1).2 hnoUnit]
  rfl

/-- A unit selected residue executes exactly the
paid automatic block tick and appends the selected field block. -/
theorem Presentation.quadraticGuardedBlockTraceTickProgram_unit
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K) (tick : Unit)
    (hunit : IsUnit
      (((primePowerRawGramSelectProgram p a).run
        state.1).2.2.2 : ZMod (p ^ a))) :
    (P.quadraticGuardedBlockTraceTickProgram
      p a hp ha root).run ((state, values), tick) =
        (P.quadraticAutomaticBlockTraceTickProgram
          p a hp ha root).run
            ((state, values), tick) := by
  rw [P.quadraticGuardedBlockTraceTickProgram_run]
  have hfalse :
      (primePowerRawSelectedDivisibleProgram p a).run
        state.1 = false := by
    cases h : (primePowerRawSelectedDivisibleProgram
      p a).run state.1 with
    | false => rfl
    | true =>
        exact False.elim
          (((primePowerRawSelectedDivisibleProgram_true_iff
            p a hp ha state.1).1 h) hunit)
  rw [hfalse]
  rfl

/-- A framed clock performs at most one paid pivot for each source
row at the current exponent and then holds at a no-unit state. The
unary cap pays for the complete physical trace and block-value list. -/
noncomputable def Presentation.quadraticGuardedBlockTraceCappedFoldProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program
      (ℕ × ((List (List ℕ) × List P.K) × List P.K))
      (ℕ × ((List (List ℕ) × List P.K) × List P.K))
      (CappedTrace P) (CappedTrace P) := by
  let input : Program _ _ (CappedTrace P)
      (CappedTrace P) := Program.identity (CappedTrace P)
  let trace : Program _ _ (CappedTrace P)
      (Trace P) :=
    projectSecond unaryNatBitEncoding (Trace P)
  let state : Program _ _ (CappedTrace P)
      (State P) :=
    (projectFirst (State P) (EL P)).comp trace
  let gram : Program _ (List (List ℕ))
      (CappedTrace P) NLL_presentedQuadraticPrimePowerGuardedTrace :=
    (projectFirst NLL_presentedQuadraticPrimePowerGuardedTrace (EL P)).comp state
  let markers : Program _ (List Unit)
      (CappedTrace P) (listBitEncoding unitBitEncoding) :=
    primePowerGramRowMarkersProgram.comp gram
  exact (cappedThreadFold (Trace P) unitBitEncoding
    (P.quadraticGuardedBlockTraceTickProgram
      p a hp ha root)
    (([], []), [])).comp (input.fanout markers)

/-- The guarded capped fold program computes the block trace. -/
@[simp] theorem Presentation.quadraticGuardedBlockTraceCappedFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (cap : ℕ) (gram : List (List ℕ))
    (phases values : List P.K) :
    (P.quadraticGuardedBlockTraceCappedFoldProgram
      p a hp ha root).run
        (cap, ((gram, phases), values)) =
      (cappedThreadFold (Trace P) unitBitEncoding
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root)
        (([], []), [])).run
        ((cap, ((gram, phases), values)),
          gram.map fun _ => ()) := by
  simp only [Presentation.quadraticGuardedBlockTraceCappedFoldProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, projectFirst_run,
    primePowerGramRowMarkersProgram_run]
  rfl

/-- Once the paid selector reports a nonunit, every remaining clock
tick is the identity at this exponent level. -/
theorem Presentation.quadraticGuardedBlockTraceFold_fixed_of_noUnit
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K)
    (hguard :
      (primePowerRawSelectedDivisibleProgram p a).run
        state.1 = true)
    (ticks : List Unit) :
    foldWords
      (P.quadraticGuardedBlockTraceTickProgram
        p a hp ha root).run
      ((state, values), ticks) =
        (state, values) := by
  induction ticks with
  | nil => rfl
  | cons tick rest ih =>
      change foldWords
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
        (((P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
            ((state, values), tick)), rest) = _
      rw [P.quadraticGuardedBlockTraceTickProgram_run,
        hguard]
      exact ih

/-- A source-row clock reaches either an empty Gram or a held
no-unit state, provided every unit branch strictly removes a row.
The source semantic invariant must supply that local shrink premise;
the clock and stable-branch argument is independent of the carrier. -/
theorem Presentation.quadraticGuardedBlockTraceFold_stops
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (Valid : (List (List ℕ) × List P.K) → Prop)
    (hpreserve : ∀
        (state : List (List ℕ) × List P.K)
        (values : List P.K),
      Valid state →
      Valid
        ((P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
            ((state, values), ())).1)
    (hshrink : ∀
        (state : List (List ℕ) × List P.K)
        (values : List P.K),
      Valid state →
      (primePowerRawSelectedDivisibleProgram p a).run
          state.1 = false →
      ((P.quadraticGuardedBlockTraceTickProgram
        p a hp ha root).run
          ((state, values), ())).1.1.length <
        state.1.length)
    (n : ℕ)
    (state : List (List ℕ) × List P.K)
    (values : List P.K)
    (hvalid : Valid state)
    (hwidth : state.1.length ≤ n) :
    let final := foldWords
      (P.quadraticGuardedBlockTraceTickProgram
        p a hp ha root).run
      ((state, values), List.replicate n ())
    final.1.1.length = 0 ∨
      (primePowerRawSelectedDivisibleProgram p a).run
        final.1.1 = true := by
  induction n generalizing state values with
  | zero =>
      have hempty : state.1.length = 0 := by omega
      left
      simpa [foldWords] using hempty
  | succ n ih =>
      by_cases hguard :
          (primePowerRawSelectedDivisibleProgram p a).run
            state.1 = true
      · have hfixed :=
          P.quadraticGuardedBlockTraceFold_fixed_of_noUnit
            p a hp ha root state values hguard
            (List.replicate (n + 1) ())
        rw [hfixed]
        exact Or.inr hguard
      · have hguardFalse :
            (primePowerRawSelectedDivisibleProgram
              p a).run state.1 = false := by
          cases h : (primePowerRawSelectedDivisibleProgram
            p a).run state.1 with
          | false => rfl
          | true => exact False.elim (hguard h)
        let next :=
          (P.quadraticGuardedBlockTraceTickProgram
            p a hp ha root).run
              ((state, values), ())
        have hnextWidth : next.1.1.length ≤ n := by
          have hstrict := hshrink state values
            hvalid hguardFalse
          change next.1.1.length < state.1.length at hstrict
          omega
        have hnextValid : Valid next.1 :=
          hpreserve state values hvalid
        have hnext := ih next.1 next.2
          hnextValid hnextWidth
        simpa only [foldWords, List.replicate_succ,
          List.foldl_cons] using hnext

end SymPlGH.Statement
