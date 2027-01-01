module

public import SymPlGH.Core.Finite.FiniteGroupTreeChargeWord

/-!
# Signed ordered charge words

A Boolean sign marks an inverse charge letter. Reversing a positive
word and changing each letter to an inverse evaluates to the inverse
group element, without commuting any factors. Concatenated word
blocks evaluate to the ordered product of their block values.
-/

@[expose] public section

namespace SymPlGH.Core

namespace RankedRootedTree

variable {V G : Type} [Group G]

/-- `true` marks an inverse charge letter. -/
def evalSignedChargeWord
    (charge : V → G) (word : List (V × Bool)) : G :=
  (word.map fun letter =>
    if letter.2 then (charge letter.1)⁻¹
    else charge letter.1).prod

/-- An ordinary positive word, embedded into signed letters. -/
def positiveChargeWord (word : List V) : List (V × Bool) :=
  word.map fun vertex => (vertex, false)

/-- The formal inverse of a positive word. -/
def inversePositiveChargeWord (word : List V) :
    List (V × Bool) :=
  word.reverse.map fun vertex => (vertex, true)

/-- The evaluation of a positive charge word is the product of the charges. -/
@[simp] theorem evalSignedChargeWord_positive
    (charge : V → G) (word : List V) :
    evalSignedChargeWord charge (positiveChargeWord word) =
      evalChargeWord charge word := by
  simp [evalSignedChargeWord, positiveChargeWord,
    evalChargeWord, List.map_map, Function.comp_def]

end RankedRootedTree

end SymPlGH.Core
