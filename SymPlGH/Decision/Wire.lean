/-
Provenance. `Primrec.nat_pow` and `Primrec.nat_testBit` are copied from the
`undec-formal` repository, path `TauCeti/Computability/Primrec/Bitwise.lean`,
revision `360b06e0919b7e9a910fdee5caebb34b2a02ad22`. Original notice:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license. Authors: The Tau Ceti contributors.
See `licenses/TauCeti-Apache-2.0.txt`.
Changes: module wrapper and project imports removed; only these two
declarations are taken. The parser in `SymPlGH.Decision.Wire` is new.
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size
public import SymPlGH.Util.SharedFacts
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.Nat.Bitwise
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
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.RelIso.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Binary input for the decision procedure

`write` sends a value of a `Primcodable` type to the bits of its natural code,
low bit first. `read` folds the bits back and accepts only canonical strings.
`parse` additionally checks the shape of a matrix description: a square
row-major list of pairs of root descriptions with positive denominators.
`parse_iff` characterizes acceptance exactly. This is an encoding for
decidability only.

Used for the input of the decision procedure, Lemma 45.3.
-/

@[expose] public section

namespace Primrec

/-- Natural-number exponentiation is primitive recursive. -/
alias nat_pow := SymPlGH.Shared.primrec₂_natPow

end Primrec

namespace SymPlGH.Decision.Wire

open Primrec

/-- Fold a bit string, low bit first, back to a natural number. -/
def unpack (xs : List Bool) : ℕ := xs.foldr Nat.bit 0
/-- `unpack` inverts `Nat.bits`. -/
theorem unpack_bits (n : ℕ) : unpack n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    exact congrArg (Nat.bit b) ih


variable {A : Type} [Primcodable A]

/-- The canonical bit string of a value: the bits of its natural code, low bit
first (Lemma 45.3). -/
def write (a : A) : List Bool := (Encodable.encode a).bits

/-- Decode a bit string, accepting only the canonical string of the decoded value
(Lemma 45.3). -/
def read (A : Type) [Primcodable A] (xs : List Bool) : Option A :=
  (Encodable.decode (unpack xs) : Option A).bind fun a =>
    if write a = xs then some a else none
/-- `read` accepts exactly the canonical strings (Lemma 45.3). -/
theorem read_iff (a : A) (xs : List Bool) : read A xs = some a ↔ write a = xs := by
  constructor
  · unfold read
    intro h
    obtain ⟨b,_,e⟩ := Option.bind_eq_some_iff.mp h
    split at e
    · cases e
      assumption
    · contradiction
  · rintro rfl
    simp [read, write, unpack_bits, Encodable.encodek]


/-- A real root description: integer polynomial coefficients in increasing
degree, then two rational endpoints as numerator and denominator. -/
abbrev Root := List ℤ × (ℤ × ℕ) × (ℤ × ℕ)

/-- An order `q` and a row-major list of pairs of real and imaginary root
descriptions. -/
abbrev Input := ℕ × List (Root × Root)

/-- Both endpoint denominators are positive. -/
def Denoms (r : Root) := 0 < r.2.1.2 ∧ 0 < r.2.2.2

/-- The list has length `q * q` and every denominator is positive
(Lemma 45.3). -/
def Shape (x : Input) := x.2.length = x.1 * x.1 ∧ ∀ e ∈ x.2, Denoms e.1 ∧ Denoms e.2

instance (x : Input) : Decidable (Shape x) := by
  unfold Shape Denoms
  infer_instance

/-- The complete syntactic test on a bit string (Lemma 45.3). -/
def parse (xs : List Bool) : Option Input :=
  (read Input xs).bind fun x => if Shape x then some x else none

end SymPlGH.Decision.Wire
