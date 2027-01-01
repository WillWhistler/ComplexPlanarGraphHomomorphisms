module

public import SymPlGH.Problem.VertexSplitResidues

/-!
# Reading a finite word of degree moments as positive blocks

An empty word has degree zero. A size-one block can read the
zeroth moment in its place, with that factor tracked separately.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators

/-- A nonempty finite word of degree moments. -/
structure MomentWord where
  tailLength : ℕ
  grade : Fin (tailLength + 1) → ℕ

/-- The moment word of a list, with the empty list read as the single moment zero. -/
def MomentWord.ofList : List ℕ → MomentWord
  | [] => ⟨0,fun _ => 0⟩
  | head :: tail => ⟨tail.length,(head :: tail).get⟩

/-- A moment word lists its row, or the single grade zero for an empty row. -/
theorem MomentWord.ofList_toList (row : List ℕ) :
    List.ofFn (MomentWord.ofList row).grade = if row = [] then [0] else row := by
  cases row <;> simp [MomentWord.ofList]

/-- The grades of the moment word of a list sum to the list sum. -/
theorem MomentWord.ofList_sum (row : List ℕ) :
    (∑ i, (MomentWord.ofList row).grade i) = row.sum := by
  rw [← List.sum_ofFn, MomentWord.ofList_toList]
  cases row <;> simp

/-- The product of the moments at the grades of the moment word of a list is the product over the
    list, or the zeroth moment for the empty list. -/
theorem MomentWord.ofList_product {K : Type} [CommMonoid K] (row : List ℕ) (moment : ℕ → K) :
    (∏ i, moment ((MomentWord.ofList row).grade i)) =
      (if row = [] then moment 0 else 1) * (row.map moment).prod := by
  rw [← List.prod_ofFn]
  change (List.ofFn (moment ∘ (MomentWord.ofList row).grade)).prod = _
  rw [← List.map_ofFn, MomentWord.ofList_toList]
  cases row <;> simp

/-- The room of a moment word: the sum, over the positions of its tail, of the grade there plus the
    period. -/
def MomentWord.room (word : MomentWord) (period : ℕ) : ℕ :=
  ∑ i : Fin word.tailLength, (word.grade i.castSucc + period)

end SymPlGH.TwoSorted
