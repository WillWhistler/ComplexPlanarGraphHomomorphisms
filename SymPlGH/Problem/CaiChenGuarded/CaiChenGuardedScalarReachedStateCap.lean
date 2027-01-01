module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarStateBitCap
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarBoundedHost

/-!
# Reached-state cap from physical controller invariants

The capped host asks for a byte bound at every consumed marker
prefix. The invariant below states the concrete origin and size
facts needed to derive that bound from the original CSP word.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Physical source and provenance facts for one reached scalar
controller state. The packet-stack budget is the same fixed
original-CSP budget carried through the child append. -/
def GuardedScalarByteInvariant
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (packetBound answerBound : ℕ)
    (state : GuardedScalarControllerState P L) : Prop :=
  ∃ (frames : List (StackScalarReturnFrame P))
      (stack : OriginalMarginalPacketStack P L)
      (level : ℕ) (pre : List (Fin d))
      (colour : Fin d) (answer : Option P.K),
    state = (frames,
      ((input, (stack, (level, (pre, colour)))),
        answer)) ∧
    stack.length ≤ input.val.variableCount ∧
    (∀ record ∈ stack,
      (originalMarginalPacketRecordEncoding P L).size
        record ≤ completedPacketRecordSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input)) ∧
    level ≤ input.val.variableCount ∧
    pre.length ≤ input.val.variableCount ∧
    frames.length ≤ input.val.variableCount ∧
    (∀ frame ∈ frames,
      ∃ (pivot : Fin d) (vector : List P.K),
        frame = ((pivot, vector), vector.sum) ∧
        (optionBitEncoding
          (prodBitEncoding (finBitEncoding d)
            (listBitEncoding P.bitEncoding))).size
              (some (pivot, vector)) ≤ packetBound) ∧
    (∀ value : P.K, answer = some value →
      P.bitEncoding.size value ≤ answerBound)

/-- The physical invariant implies the guarded host's complete
state-size cap. The field-sum output-size coefficients depend only
on the supplied exact presentation. -/
theorem guardedScalarByteInvariant_size_le
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (packetBound sumConstant sumExponent answerBound : ℕ)
    (hsumOutput : ∀ values : List P.K,
      P.bitEncoding.size values.sum ≤
        sumConstant *
          ((listBitEncoding P.bitEncoding).size values + 1) ^
            sumExponent)
    (state : GuardedScalarControllerState P L)
    (hinvariant : GuardedScalarByteInvariant P L input
      packetBound answerBound state) :
    let S := (checkedRawCSPBitEncoding L).size input
    let stackBound := 2 * (S *
      (completedPacketRecordSourceBudget P L S + 1) + 1)
    let frameBound := 2 * packetBound +
      sumConstant * (packetBound + 1) ^ sumExponent
    (guardedScalarControllerStateEncoding P L).size state ≤
      guardedScalarStateBitBudget d S stackBound
        frameBound answerBound := by
  obtain ⟨frames, stack, level, pre, colour, answer,
    rfl, hdepth, hrecords, hlevel, hpre,
    hframesCount, hframes, hanswer⟩ := hinvariant
  exact guardedScalarControllerState_size_le_source
    P L input stack level pre colour frames answer
      packetBound sumConstant sumExponent answerBound
      hdepth hrecords hlevel hpre hframesCount hframes
      hsumOutput hanswer

end SymPlGH.Problem.CaiChen
