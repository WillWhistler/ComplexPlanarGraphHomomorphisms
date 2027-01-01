module

public import SymPlGH.Complexity.Structured.RationalRowClearedCoefficientProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Typed finite readout of rowwise rational clearing

Any physically aligned rational coefficient and RHS lists can be
zipped and cleared by the source-paid integer-row program. This
lemma is independent of the producer of the rational source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

variable {m n : ℕ}

private theorem zip_ofFn {α β : Type}
    (first : Fin m → α) (second : Fin m → β) :
    (List.ofFn first).zip (List.ofFn second) =
      List.ofFn fun row : Fin m => (first row, second row) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [List.getElem_zip]

end SymPlGH.Bridge
