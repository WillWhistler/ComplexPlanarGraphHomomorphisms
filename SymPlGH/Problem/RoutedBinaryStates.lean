module

public import SymPlGH.Core.MalTsevFrameGeneration

/-!
# Routes through the occupied child columns

A supported right child read names the intermediate block.
The left child is evaluated at that block, retaining the
original local labels and the two child states.
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core

variable {A B Beta Gamma L R S : Type*}

/-- The right read supplies both its state and the block at
which the left child must be read. An absent read stops the cut. -/
def binaryChildStates (left : A → Beta → Option L)
    (right : B → Gamma → Option (Beta × R))
    (a : A) (b : B) (column : Gamma) : Option (L × (Beta × R)) :=
  match right b column with
  | none => none
  | some rightState => (left a rightState.1).map fun leftState => (leftState,rightState)

/-- The child states are defined exactly when both children read their states. -/
@[simp] theorem binaryChildStates_some_iff
    (left : A → Beta → Option L) (right : B → Gamma → Option (Beta × R))
    (a : A) (b : B) (column : Gamma) (l : L) (beta : Beta) (r : R) :
    binaryChildStates left right a b column = some (l,beta,r) ↔
      left a beta = some l ∧ right b column = some (beta,r) := by
  cases rightRead : right b column with
  | none => simp [binaryChildStates, rightRead]
  | some result =>
    obtain ⟨c,s⟩ := result
    cases leftRead : left a c <;>
      simp [binaryChildStates, rightRead, leftRead, Prod.mk.injEq] <;>
      grind

variable {D : Type*} {locals leftArity rightArity : ℕ}

private abbrev LocalLabels (D : Type*) (locals : ℕ) := Fin locals → D
private abbrev Full (D : Type*) (locals leftArity rightArity : ℕ) :=
  Fin (locals + (leftArity + rightArity)) → D

local notation "Keys" => LocalLabels D locals × (L × (Beta × R))
local notation "Tuples" => Full D locals leftArity rightArity
local notation "loc(" a ")" => (a ∘ Fin.castAdd (leftArity + rightArity))
local notation "lhs(" a ")" => ((a ∘ Fin.natAdd locals) ∘ Fin.castAdd rightArity)
local notation "rhs(" a ")" => ((a ∘ Fin.natAdd locals) ∘ Fin.natAdd leftArity)

variable (left : (Fin leftArity → D) → Beta → Option L)
variable (right : (Fin rightArity → D) → Gamma → Option (Beta × R))
variable (column : Gamma)

end SymPlGH.Record
