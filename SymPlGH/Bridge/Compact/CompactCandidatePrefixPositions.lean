module

public import SymPlGH.Bridge.Compact.CompactStateTestedSquareResidualBound

/-!
# Physical positions of a candidate after an accepted sample prefix

Accepted samples contained in an already-tested prefix can be
embedded in the full future tested list using only positions before
the next candidate. The next candidate therefore lies in the row
complement of those selected positions, even if the same label
occurred earlier. The distinction is numeric occurrence, not label
inequality.
-/

@[expose] public section

namespace SymPlGH.Bridge

variable {A : Type*}

/-- The next test is the numeric position immediately after the
already-tested prefix. -/
def nextTestIndex (before : List A) (candidate : A)
    (after : List A) :
    Fin (before ++ candidate :: after).length :=
  ⟨before.length, by simp⟩

/-- The index of the next test is the length of the prefix before it. -/
@[simp] theorem nextTestIndex_val
    (before : List A) (candidate : A)
    (after : List A) :
    (nextTestIndex before candidate after).val =
      before.length := rfl

/-- The entry at the next test index is the candidate. -/
@[simp] theorem get_nextTestIndex
    (before : List A) (candidate : A)
    (after : List A) :
    (before ++ candidate :: after).get
      (nextTestIndex before candidate after) =
        candidate := by
  simp [nextTestIndex]

end SymPlGH.Bridge
