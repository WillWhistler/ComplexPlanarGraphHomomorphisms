module

public import Mathlib.Computability.Partrec
public import SymPlGH.Util.SharedFacts
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.RelIso.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Proof-level total algorithms

`TotalAlgorithm` separates a mathematical function from evidence that it is
computable in the standard partial-recursive sense. The function is total by
its Lean type; the `Computable` field prevents classical choice from serving
as the unrecorded implementation of a claimed algorithm.

Bit cost is deliberately absent here. Polynomial-time claims live in
`SymPlGH.Complexity` and require an explicit encoded machine witness.
-/

@[expose] public section

namespace SymPlGH.Algorithm

universe u v w

/-- Natural exponentiation is primitive recursive in its base and
exponent. -/
alias primrec₂_natPow := SymPlGH.Shared.primrec₂_natPow

/-- A total mathematical function with a proof of effective
computability. -/
structure TotalAlgorithm (Input : Type u) (Output : Type v)
    [Primcodable Input] [Primcodable Output] where
  /-- Function computed by the algorithm. -/
  run : Input → Output
  /-- Standard computability witness for `run`. -/
  computable : Computable run

namespace TotalAlgorithm

variable {Input : Type u} {Middle : Type v} {Output : Type w}
variable [Primcodable Input] [Primcodable Middle] [Primcodable Output]

/-- Effective constant algorithm. -/
def const (output : Output) : TotalAlgorithm Input Output where
  run := fun _ => output
  computable := Computable.const output

/-- The effective identity algorithm. -/
def identity : TotalAlgorithm Input Input where
  run := id
  computable := Computable.id

/-- Effective first projection. -/
def first : TotalAlgorithm (Input × Middle) Input where
  run := Prod.fst
  computable := Computable.fst

/-- Effective second projection. -/
def second : TotalAlgorithm (Input × Middle) Middle where
  run := Prod.snd
  computable := Computable.snd

/-- Pair the outputs of two effective algorithms on a common input. -/
def pair (first : TotalAlgorithm Input Middle)
    (second : TotalAlgorithm Input Output) :
    TotalAlgorithm Input (Middle × Output) where
  run input := (first.run input, second.run input)
  computable := first.computable.pair second.computable

/-- Compose two proof-level total algorithms. -/
def comp (second : TotalAlgorithm Middle Output)
    (first : TotalAlgorithm Input Middle) :
    TotalAlgorithm Input Output where
  run := second.run ∘ first.run
  computable := second.computable.comp first.computable

/-- Every function on a finite primcodable input type has an effective
finite-table implementation.  This is useful for deliberately finite toy
classifiers; it carries no efficiency claim. -/
def ofFinite [Finite Input] (function : Input → Output) :
    TotalAlgorithm Input Output where
  run := function
  computable := (Primrec.dom_finite function).to_comp

/-- The constant algorithm returns its output on every input. -/
@[simp]
theorem const_run (output : Output) (input : Input) :
    (const output : TotalAlgorithm Input Output).run input = output :=
  rfl

/-- The identity algorithm returns its input. -/
@[simp]
theorem identity_run (input : Input) :
    (identity : TotalAlgorithm Input Input).run input = input :=
  rfl

/-- Running a composite algorithm runs the first algorithm and then the second. -/
@[simp]
theorem comp_run (second : TotalAlgorithm Middle Output)
    (first : TotalAlgorithm Input Middle) (input : Input) :
    (second.comp first).run input = second.run (first.run input) :=
  rfl

/-- The pair of two algorithms returns the pair of their outputs. -/
@[simp]
theorem pair_run (first : TotalAlgorithm Input Middle)
    (second : TotalAlgorithm Input Output) (input : Input) :
    (first.pair second).run input =
      (first.run input, second.run input) :=
  rfl

end TotalAlgorithm

/-- A proof-producing decision procedure for a predicate.

The Boolean result is computational data; `correct` identifies it with the
semantic proposition. -/
structure DecisionAlgorithm (Input : Type u) [Primcodable Input]
    (predicate : Input → Prop) extends TotalAlgorithm Input Bool where
  /-- The Boolean output is true exactly on the predicate. -/
  correct : ∀ input, run input = true ↔ predicate input

namespace DecisionAlgorithm

variable {Input : Type u} [Primcodable Input]
variable {predicate : Input → Prop}

/-- Exhaustive finite-table decision procedure for a decidable predicate on
a finite primcodable input type.  Its purpose is proof-level effectiveness
of finite toy classifiers, not a polynomial-time conclusion. -/
def ofFinite [Finite Input] [DecidablePred predicate] :
    DecisionAlgorithm Input predicate where
  run input := decide (predicate input)
  computable :=
    (Primrec.dom_finite
      (fun input : Input => decide (predicate input))).to_comp
  correct _ :=
    decide_eq_true_iff

/-- A certified decision algorithm supplies a `Decidable` instance for each
input proposition without classical choice. -/
def decidable (algorithm : DecisionAlgorithm Input predicate)
    (input : Input) : Decidable (predicate input) :=
  if h : algorithm.run input = true then
    isTrue ((algorithm.correct input).mp h)
  else
    isFalse fun hpredicate =>
      h ((algorithm.correct input).mpr hpredicate)

end DecisionAlgorithm

end SymPlGH.Algorithm
