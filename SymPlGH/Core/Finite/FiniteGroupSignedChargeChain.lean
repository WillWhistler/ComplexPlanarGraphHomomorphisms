module

public import SymPlGH.Core.Finite.FiniteGroupSignedChargeWord

/-!
# Deterministic left-gate chains for signed charge words

To realize a product of signed charge letters by gates that multiply
on the left, the letters are read in reverse order. One gate output
is the next gate input. The scan gives the unique assignment to all
chain variables, and the final state is the signed word product times
the initial value.
-/

@[expose] public section

namespace SymPlGH.Core

namespace RankedRootedTree

variable {V G : Type} [Group G]

/-- The group element denoted by a signed charge letter. -/
def signedChargeLetterValue
    (charge : V → G) (letter : V × Bool) : G :=
  if letter.2 then (charge letter.1)⁻¹ else charge letter.1

/-- One left-multiplication gate. -/
def signedChargeGateStep
    (charge : V → G) (current : G) (letter : V × Bool) : G :=
  signedChargeLetterValue charge letter * current

/-- The initial value and every subsequent gate output, reading
the signed word from last letter to first. -/
def signedChargeChain
    (charge : V → G) (initial : G)
    (word : List (V × Bool)) : List G :=
  List.scanl (signedChargeGateStep charge) initial word.reverse

/-- The signed charge chain has one more entry than the word. -/
@[simp] theorem signedChargeChain_length
    (charge : V → G) (initial : G)
    (word : List (V × Bool)) :
    (signedChargeChain charge initial word).length =
      word.length + 1 := by
  simp [signedChargeChain]

/-- The signed charge chain starts at the initial value. -/
@[simp] theorem signedChargeChain_head
    (charge : V → G) (initial : G)
    (word : List (V × Bool)) :
    (signedChargeChain charge initial word)[0]'(by simp) =
      initial := by
  simp [signedChargeChain]

end RankedRootedTree

end SymPlGH.Core
