module

public import SymPlGH.Source.FullCrossingPairing

/-!
# The adjacent-cap schedule for an even full-crossing point

Number the `2k` cyclic legs from zero. For each `j < k-2`, the
construction, caps two adjacent legs:
`(k+j,k+j+1)` when `j` is even and `(j,j+1)` when `j` is odd. The
uncapped legs are `0`, `k-1`, `2k-2`, and `2k-1`. This module checks the
finite index arithmetic only. Realising each cap as an actual
opposite-shore gadget and evaluating the resulting tensor require
separate hypotheses and constructions.
-/

@[expose] public section

namespace SymPlGH.Source

/-- One endpoint of the `j`-th adjacent cap in the even-point
schedule. `false` names its first endpoint. -/
def evenFullCrossingCapPort (k : ℕ)
    (j : Fin (k - 2)) (endpoint : Bool) : Fin (2 * k) :=
  ⟨(if j.val % 2 = 0 then k + j.val else j.val) +
      (if endpoint then 1 else 0), by
    have hj := j.isLt
    cases endpoint <;> split_ifs <;> omega⟩

/-- Explicit index of the `j`-th cap port. -/
@[simp] theorem evenFullCrossingCapPort_val
    (k : ℕ) (j : Fin (k - 2)) (endpoint : Bool) :
    (evenFullCrossingCapPort k j endpoint).val =
      (if j.val % 2 = 0 then k + j.val else j.val) +
        (if endpoint then 1 else 0) := rfl

end SymPlGH.Source
