module

public import Mathlib

/-!
# Prefix-product records of group words

For an ordered word `y₁,…,yₙ`, the record stores its successive
prefix products. The inverse recovers each letter by dividing the
next prefix by the previous one on the left. These are inverse maps
for every group, including nonabelian groups, and preserve word length.
-/

@[expose] public section

namespace SymPlGH.Core

variable {G : Type} [Group G]

/-- The prefix products of a word, starting from `start`. -/
def prefixProductsFrom (start : G) : List G → List G
  | [] => []
  | letter :: rest =>
      let next := start * letter
      next :: prefixProductsFrom next rest

/-- The successive quotients of a list, starting from `start`; the inverse of `prefixProductsFrom`. -/
def differencesFrom (start : G) : List G → List G
  | [] => []
  | next :: rest =>
      (start⁻¹ * next) :: differencesFrom next rest

/-- The differences of the prefix products recover the word. -/
theorem differencesFrom_prefixProductsFrom
    (start : G) (word : List G) :
    differencesFrom start (prefixProductsFrom start word) =
      word := by
  induction word generalizing start with
  | nil => rfl
  | cons letter rest ih =>
      simp only [prefixProductsFrom, differencesFrom]
      congr 1
      · group
      · exact ih (start * letter)

/-- The prefix products of the differences recover the record. -/
theorem prefixProductsFrom_differencesFrom
    (start : G) (record : List G) :
    prefixProductsFrom start (differencesFrom start record) =
      record := by
  induction record generalizing start with
  | nil => rfl
  | cons next rest ih =>
      simp only [differencesFrom, prefixProductsFrom]
      congr 1
      · group
      · have hnext : start * (start⁻¹ * next) = next := by group
        simpa only [hnext] using ih next

/-- For a word with a distinguished last letter, the record consists
of the prefixes before that letter and the total product. -/
def recordPair (input : List G × G) : List G × G :=
  (prefixProductsFrom 1 input.1, input.1.prod * input.2)

/-- Inverse record coordinates. The last letter is recovered from
the product of the reconstructed preceding letters. -/
def unrecordPair (coordinates : List G × G) : List G × G :=
  let front := differencesFrom 1 coordinates.1
  (front, front.prod⁻¹ * coordinates.2)

/-- Unrecording a recorded pair recovers it. -/
theorem unrecordPair_recordPair (input : List G × G) :
    unrecordPair (recordPair input) = input := by
  rcases input with ⟨front, last⟩
  apply Prod.ext
  · exact differencesFrom_prefixProductsFrom 1 front
  · dsimp [unrecordPair, recordPair]
    rw [differencesFrom_prefixProductsFrom]
    group

/-- Recording after unrecording recovers the coordinates. -/
theorem recordPair_unrecordPair (coordinates : List G × G) :
    recordPair (unrecordPair coordinates) = coordinates := by
  rcases coordinates with ⟨prefixes, total⟩
  apply Prod.ext
  · exact prefixProductsFrom_differencesFrom 1 prefixes
  · dsimp [recordPair, unrecordPair]
    group

/-- The prefix/total record of a nonempty group word, split before
its last letter, is an exact change of coordinates. -/
def recordPairEquiv : (List G × G) ≃ (List G × G) where
  toFun := recordPair
  invFun := unrecordPair
  left_inv := unrecordPair_recordPair
  right_inv := recordPair_unrecordPair

end SymPlGH.Core
