module

public import SymPlGH.Reduction.AdaptiveFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# One adaptive round as a finite query

The state retains the original source and its exact answer history.
An absent batch leaves that state fixed. A present empty batch
still contributes one empty row to the history.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Reduction.Exact
namespace StructuredAdaptiveFiniteQuery

open SymPlGH.Complexity.Structured

variable {A Q V B : Type} {ea : BitEncoding A} {eq : BitEncoding Q}
  {ev : BitEncoding V} {eb : BitEncoding B} {f : A → V} {g : Q → B}

variable (reduction : StructuredAdaptiveFiniteQuery ea eq ev eb f g)

def advance (input : A × List (List B)) : A × List (List B) :=
  (input.1, match reduction.next input with
    | none => input.2
    | some queries => input.2 ++ [queries.map g])

theorem advance_iterate (a : A) (r : ℕ) :
    reduction.advance^[r] (a, []) =
      (a, adaptiveAnswerTrace reduction.next g a r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- A source-independent batch compiler for one requested round.
The next program is evaluated on the retained state during recovery
so that an empty request and an absent request remain distinct. -/
def roundFiniteQuery :
    StructuredFiniteQuery (prodBitEncoding ea (listBitEncoding (listBitEncoding eb)))
      eq (prodBitEncoding ea (listBitEncoding (listBitEncoding eb))) eb
      reduction.advance g where
  queries input := (reduction.next input).getD []
  recover input answers :=
    (input.1, if (reduction.next input).isSome then input.2 ++ [answers] else input.2)
  correct input := by
    cases h : reduction.next input <;> simp [advance, h]
  queryProgram := (optionGetD (listBitEncoding eq) []).comp reduction.nextProgram
  queryProgram_run input := by simp [reduction.nextProgram_run]
  recoveryProgram := by
    let Answers := listBitEncoding eb
    let History := listBitEncoding Answers
    let State := prodBitEncoding ea History
    let old := projectFirst State Answers
    let received := projectSecond State Answers
    let original := (projectFirst ea History).comp old
    let history := (projectSecond ea History).comp old
    let appended := (appendSingletonFramedList Answers).comp (history.fanout received)
    let present := (optionIsSome (listBitEncoding eq)).comp (reduction.nextProgram.comp old)
    let chosen := (selectByBool History).comp (present.fanout (appended.fanout history))
    exact original.fanout chosen
  recoveryProgram_run input := by
    rcases input with ⟨⟨a,history⟩,answers⟩
    simp [reduction.nextProgram_run]

end StructuredAdaptiveFiniteQuery
end SymPlGH.Reduction.Exact
