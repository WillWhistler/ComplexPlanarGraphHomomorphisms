module

public import SymPlGH.Problem.BlockFrameSchur

/-!
# The palindrome join of two glued block frames

A paid nonnegative palindrome has transitive support. It contains
both frame relations, and gluing prevents any change of label in a
return to the same home block. Choosing one home block in each
new component then gives a frame by transporting labels to it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.BlockFrame

open Matrix
open scoped Classical Matrix BigOperators

variable {B V X : Type*}

section

variable (K : Matrix V V ℝ)

private def Preserves (e : Equiv.Perm V) : Prop := ∀ x y, K (e x) (e y) = K x y

end

variable [Fintype X]

end SymPlGH.TwoSorted.BlockFrame
