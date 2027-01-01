module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.Orbits

/-!
# The phases over the core Z

For the core `b = 102200` with 8 twin classes: every `D K D` with `δ 0 = 0` and finite type is of
group type or equivalent to a recorded orbit representative, by the check of `FastCheck`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- The code `(x₀ + 2 x₂) + 4 x₁` of a colour `x` in `ℤ/4 × ℤ/2`, for the core `Z`. -/
def zCode (x : Fin 8) : Fin 8 :=
  ⟨(x.val % 2 + 2 * (x.val / 4) + 4 * (x.val / 2 % 2)) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- Recorded witnesses for the core Z at order 8, part 0. -/
def witnessesZ8Part0 : List (Witness 8) :=
  [⟨[0, 0, 0, 0, 0, 2, 0, 2], rejected02Word, [0, 4, 2, 6, 1, 3, 7, 5], false⟩,
   ⟨[0, 0, 0, 0, 2, 0, 2, 0], rejected03Word, [0, 1, 2, 3, 5, 7, 6, 4], false⟩,
   ⟨[0, 0, 0, 2, 0, 2, 0, 0], rejected02Word, [0, 4, 6, 2, 7, 1, 5, 3], true⟩,
   ⟨[0, 0, 0, 2, 2, 0, 2, 2], rejected23Word, [0, 1, 2, 5, 6, 4, 7, 3], false⟩,
   ⟨[0, 0, 2, 0, 0, 2, 2, 2], rejected02Word, [2, 6, 4, 0, 1, 7, 3, 5], true⟩,
   ⟨[0, 0, 2, 0, 2, 0, 0, 0], rejected03Word, [0, 3, 6, 5, 7, 1, 2, 4], true⟩,
   ⟨[0, 0, 2, 2, 0, 2, 2, 0], rejected02Word, [2, 6, 0, 4, 3, 1, 5, 7], false⟩,
   ⟨[0, 0, 2, 2, 2, 0, 0, 2], rejected03Word, [2, 3, 0, 1, 7, 5, 4, 6], false⟩,
   ⟨[0, 2, 0, 0, 0, 0, 0, 2], rejected02Word, [0, 4, 6, 2, 3, 5, 1, 7], true⟩,
   ⟨[0, 2, 0, 0, 2, 2, 2, 0], rejected03Word, [2, 1, 4, 7, 5, 3, 0, 6], true⟩,
   ⟨[0, 2, 0, 2, 0, 0, 0, 0], rejected02Word, [0, 4, 2, 6, 5, 7, 3, 1], false⟩,
   ⟨[0, 2, 0, 2, 2, 2, 2, 2], rejected23Word, [2, 1, 4, 5, 0, 6, 3, 7], true⟩,
   ⟨[0, 2, 2, 0, 0, 0, 2, 2], rejected02Word, [2, 6, 0, 4, 7, 5, 1, 3], false⟩,
   ⟨[0, 2, 2, 0, 2, 2, 0, 0], rejected23Word, [0, 3, 6, 7, 2, 4, 1, 5], true⟩,
   ⟨[0, 2, 2, 2, 0, 0, 2, 0], rejected02Word, [2, 6, 4, 0, 5, 3, 7, 1], true⟩,
   ⟨[0, 2, 2, 2, 2, 2, 0, 2], rejected23Word, [2, 3, 0, 7, 4, 6, 5, 1], false⟩,
   ⟨[0, 0, 0, 2, 1, 1, 1, 3], rejected30Word, [0, 1, 2, 5, 4, 6, 3, 7], false⟩,
   ⟨[0, 0, 0, 2, 1, 3, 1, 1], rejected30Word, [3, 6, 1, 2, 7, 5, 4, 0], false⟩,
   ⟨[0, 0, 0, 2, 3, 1, 3, 3], rejected30Word, [7, 2, 5, 6, 3, 1, 0, 4], false⟩,
   ⟨[0, 0, 0, 2, 3, 3, 3, 1], rejected31Word, [5, 0, 2, 4, 6, 3, 7, 1], false⟩,
   ⟨[0, 0, 2, 0, 1, 1, 3, 1], rejected31Word, [3, 6, 4, 2, 0, 5, 1, 7], false⟩,
   ⟨[0, 0, 2, 0, 1, 3, 3, 3], rejected31Word, [4, 5, 7, 1, 3, 2, 6, 0], false⟩,
   ⟨[0, 0, 2, 0, 3, 1, 1, 1], rejected31Word, [0, 1, 3, 5, 7, 6, 2, 4], false⟩,
   ⟨[0, 0, 2, 0, 3, 3, 1, 3], rejected30Word, [6, 7, 4, 3, 2, 0, 5, 1], false⟩,
   ⟨[0, 2, 0, 0, 1, 1, 1, 3], rejected31Word, [6, 7, 5, 3, 1, 0, 4, 2], false⟩,
   ⟨[0, 2, 0, 0, 1, 3, 1, 1], rejected31Word, [1, 4, 6, 0, 2, 7, 3, 5], false⟩,
   ⟨[0, 2, 0, 0, 3, 1, 3, 3], rejected30Word, [4, 5, 6, 1, 0, 2, 7, 3], false⟩,
   ⟨[0, 2, 0, 0, 3, 3, 3, 1], rejected31Word, [2, 3, 1, 7, 5, 4, 0, 6], false⟩,
   ⟨[0, 2, 2, 2, 1, 1, 3, 1], rejected30Word, [1, 4, 3, 0, 5, 7, 6, 2], false⟩,
   ⟨[0, 2, 2, 2, 1, 3, 3, 3], rejected30Word, [2, 3, 0, 7, 6, 4, 1, 5], false⟩,
   ⟨[0, 2, 2, 2, 3, 1, 1, 1], rejected31Word, [7, 2, 0, 6, 4, 1, 5, 3], false⟩,
   ⟨[0, 2, 2, 2, 3, 3, 1, 3], rejected30Word, [5, 0, 7, 4, 1, 3, 2, 6], false⟩,
   ⟨[0, 0, 0, 1, 0, 0, 2, 3], rejected07Word, [0, 4, 2, 5, 1, 3, 6, 7], false⟩,
   ⟨[0, 0, 0, 1, 0, 2, 2, 1], rejected12Word, [0, 4, 2, 1, 7, 3, 5, 6], false⟩,
   ⟨[0, 0, 0, 1, 2, 0, 0, 3], rejected08Word, [6, 2, 4, 1, 5, 3, 0, 7], true⟩,
   ⟨[0, 0, 0, 1, 2, 2, 0, 1], rejected13Word, [2, 6, 4, 5, 3, 7, 1, 0], false⟩,
   ⟨[0, 0, 0, 3, 0, 0, 2, 1], rejected07Word, [0, 4, 2, 1, 5, 7, 6, 3], false⟩,
   ⟨[0, 0, 0, 3, 0, 2, 2, 3], rejected13Word, [0, 4, 2, 1, 3, 7, 5, 6], true⟩,
   ⟨[0, 0, 0, 3, 2, 0, 0, 1], rejected08Word, [6, 2, 4, 5, 1, 7, 0, 3], true⟩,
   ⟨[0, 0, 0, 3, 2, 2, 0, 3], rejected12Word, [2, 6, 4, 5, 7, 3, 1, 0], true⟩,
   ⟨[0, 0, 2, 1, 0, 0, 0, 3], rejected08Word, [0, 4, 6, 5, 1, 3, 2, 7], false⟩,
   ⟨[0, 0, 2, 1, 0, 2, 0, 1], rejected13Word, [4, 0, 6, 5, 7, 3, 1, 2], true⟩,
   ⟨[0, 0, 2, 1, 2, 0, 2, 3], rejected08Word, [2, 6, 0, 1, 5, 3, 4, 7], true⟩,
   ⟨[0, 0, 2, 1, 2, 2, 2, 1], rejected13Word, [6, 2, 0, 5, 3, 7, 1, 4], false⟩,
   ⟨[0, 0, 2, 3, 0, 0, 0, 1], rejected08Word, [0, 4, 6, 1, 5, 7, 2, 3], false⟩,
   ⟨[0, 0, 2, 3, 0, 2, 0, 3], rejected12Word, [4, 0, 6, 5, 3, 7, 1, 2], false⟩,
   ⟨[0, 0, 2, 3, 2, 0, 2, 1], rejected08Word, [2, 6, 0, 5, 1, 7, 4, 3], true⟩,
   ⟨[0, 0, 2, 3, 2, 2, 2, 3], rejected12Word, [6, 2, 0, 5, 7, 3, 1, 4], true⟩,
   ⟨[0, 2, 0, 1, 0, 0, 2, 1], rejected12Word, [0, 4, 2, 5, 3, 7, 1, 6], false⟩,
   ⟨[0, 2, 0, 1, 0, 2, 2, 3], rejected08Word, [4, 0, 2, 1, 5, 7, 6, 3], false⟩,
   ⟨[0, 2, 0, 1, 2, 0, 0, 1], rejected13Word, [2, 6, 4, 1, 7, 3, 5, 0], false⟩,
   ⟨[0, 2, 0, 1, 2, 2, 0, 3], rejected07Word, [2, 6, 4, 5, 1, 7, 0, 3], true⟩,
   ⟨[0, 2, 0, 3, 0, 0, 2, 3], rejected13Word, [0, 4, 2, 5, 7, 3, 1, 6], true⟩,
   ⟨[0, 2, 0, 3, 0, 2, 2, 1], rejected08Word, [4, 0, 2, 5, 1, 3, 6, 7], false⟩,
   ⟨[0, 2, 0, 3, 2, 0, 0, 3], rejected12Word, [2, 6, 4, 1, 3, 7, 5, 0], true⟩,
   ⟨[0, 2, 0, 3, 2, 2, 0, 1], rejected07Word, [2, 6, 4, 1, 5, 3, 0, 7], true⟩,
   ⟨[0, 2, 2, 1, 0, 0, 0, 1], rejected13Word, [4, 0, 6, 1, 3, 7, 5, 2], true⟩,
   ⟨[0, 2, 2, 1, 0, 2, 0, 3], rejected07Word, [4, 0, 6, 1, 5, 7, 2, 3], false⟩,
   ⟨[0, 2, 2, 1, 2, 0, 2, 1], rejected13Word, [6, 2, 0, 1, 7, 3, 5, 4], false⟩,
   ⟨[0, 2, 2, 1, 2, 2, 2, 3], rejected07Word, [6, 2, 0, 5, 1, 7, 4, 3], true⟩,
   ⟨[0, 2, 2, 3, 0, 0, 0, 3], rejected12Word, [4, 0, 6, 1, 7, 3, 5, 2], false⟩,
   ⟨[0, 2, 2, 3, 0, 2, 0, 1], rejected07Word, [4, 0, 6, 5, 1, 3, 2, 7], false⟩,
   ⟨[0, 2, 2, 3, 2, 0, 2, 3], rejected12Word, [6, 2, 0, 1, 3, 7, 5, 4], true⟩,
   ⟨[0, 2, 2, 3, 2, 2, 2, 1], rejected07Word, [6, 2, 0, 1, 5, 3, 4, 7], true⟩,
   ⟨[0, 0, 0, 1, 1, 1, 3, 2], rejected28Word, [0, 1, 2, 5, 3, 4, 7, 6], false⟩,
   ⟨[0, 0, 0, 1, 1, 3, 3, 0], rejected22Word, [0, 1, 2, 7, 3, 4, 6, 5], false⟩,
   ⟨[0, 0, 0, 1, 3, 1, 1, 2], rejected29Word, [0, 1, 2, 5, 3, 6, 7, 4], false⟩,
   ⟨[0, 0, 0, 1, 3, 3, 1, 0], rejected20Word, [5, 2, 3, 0, 6, 1, 4, 7], true⟩,
   ⟨[0, 0, 0, 3, 1, 1, 3, 0], rejected20Word, [0, 1, 2, 7, 5, 4, 3, 6], false⟩,
   ⟨[0, 0, 0, 3, 1, 3, 3, 2], rejected29Word, [1, 6, 7, 2, 0, 3, 4, 5], true⟩,
   ⟨[0, 0, 0, 3, 3, 1, 1, 0], rejected21Word, [0, 1, 2, 7, 5, 6, 3, 4], false⟩,
   ⟨[0, 0, 0, 3, 3, 3, 1, 2], rejected36Word, [5, 2, 0, 6, 7, 1, 3, 4], true⟩,
   ⟨[0, 0, 2, 1, 1, 1, 1, 2], rejected20Word, [3, 0, 5, 2, 4, 7, 6, 1], true⟩,
   ⟨[0, 0, 2, 1, 1, 3, 1, 0], rejected29Word, [4, 5, 6, 1, 7, 2, 3, 0], false⟩,
   ⟨[0, 0, 2, 1, 3, 1, 3, 2], rejected22Word, [1, 6, 7, 4, 0, 5, 3, 2], true⟩,
   ⟨[0, 0, 2, 1, 3, 3, 3, 0], rejected32Word, [0, 7, 1, 5, 6, 4, 2, 3], true⟩,
   ⟨[0, 0, 2, 3, 1, 1, 1, 0], rejected36Word, [0, 1, 7, 5, 6, 4, 2, 3], false⟩,
   ⟨[0, 0, 2, 3, 1, 3, 1, 2], rejected21Word, [2, 7, 0, 1, 3, 4, 5, 6], false⟩,
   ⟨[0, 0, 2, 3, 3, 1, 3, 0], rejected29Word, [5, 2, 3, 6, 4, 7, 0, 1], true⟩,
   ⟨[0, 0, 2, 3, 3, 3, 3, 2], rejected20Word, [2, 7, 0, 1, 3, 6, 5, 4], false⟩,
   ⟨[0, 2, 0, 1, 1, 1, 3, 0], rejected29Word, [3, 0, 5, 4, 6, 1, 2, 7], true⟩,
   ⟨[0, 2, 0, 1, 1, 3, 3, 2], rejected20Word, [6, 3, 4, 5, 7, 2, 1, 0], false⟩,
   ⟨[0, 2, 0, 1, 3, 1, 1, 0], rejected36Word, [2, 7, 1, 3, 4, 6, 0, 5], false⟩,
   ⟨[0, 2, 0, 1, 3, 3, 1, 2], rejected21Word, [5, 2, 3, 0, 6, 7, 4, 1], true⟩,
   ⟨[0, 2, 0, 3, 1, 1, 3, 2], rejected40Word, [1, 4, 2, 0, 3, 5, 7, 6], false⟩,
   ⟨[0, 2, 0, 3, 1, 3, 3, 0], rejected32Word, [2, 1, 7, 3, 4, 6, 0, 5], true⟩,
   ⟨[0, 2, 0, 3, 3, 1, 1, 2], rejected20Word, [7, 4, 1, 6, 0, 3, 2, 5], true⟩,
   ⟨[0, 2, 0, 3, 3, 3, 1, 0], rejected29Word, [6, 3, 4, 7, 1, 0, 5, 2], false⟩,
   ⟨[0, 2, 2, 1, 1, 1, 1, 0], rejected21Word, [1, 6, 7, 4, 2, 3, 0, 5], true⟩,
   ⟨[0, 2, 2, 1, 1, 3, 1, 2], rejected36Word, [1, 6, 4, 2, 3, 5, 7, 0], true⟩,
   ⟨[0, 2, 2, 1, 3, 1, 3, 0], rejected20Word, [4, 5, 6, 3, 1, 0, 7, 2], false⟩,
   ⟨[0, 2, 2, 1, 3, 3, 3, 2], rejected29Word, [7, 4, 1, 0, 2, 5, 6, 3], true⟩,
   ⟨[0, 2, 2, 3, 1, 1, 1, 2], rejected29Word, [2, 7, 0, 3, 5, 4, 1, 6], false⟩,
   ⟨[0, 2, 2, 3, 1, 3, 1, 0], rejected20Word, [1, 6, 7, 4, 2, 5, 0, 3], true⟩,
   ⟨[0, 2, 2, 3, 3, 1, 3, 2], rejected28Word, [2, 7, 0, 3, 5, 6, 1, 4], false⟩,
   ⟨[0, 2, 2, 3, 3, 3, 3, 0], rejected40Word, [0, 7, 5, 3, 6, 4, 2, 1], true⟩,
   ⟨[0, 0, 1, 0, 0, 0, 3, 2], rejected08Word, [3, 7, 5, 6, 2, 0, 1, 4], false⟩,
   ⟨[0, 0, 1, 0, 0, 2, 3, 0], rejected08Word, [1, 5, 3, 2, 6, 0, 7, 4], true⟩,
   ⟨[0, 0, 1, 0, 2, 0, 1, 2], rejected13Word, [7, 3, 5, 6, 4, 0, 2, 1], true⟩,
   ⟨[0, 0, 1, 0, 2, 2, 1, 0], rejected13Word, [5, 1, 3, 6, 0, 4, 2, 7], false⟩]

/-- Recorded witnesses for the core Z at order 8, part 1. -/
def witnessesZ8Part1 : List (Witness 8) :=
  [⟨[0, 0, 1, 2, 0, 0, 3, 0], rejected08Word, [7, 3, 1, 6, 2, 0, 5, 4], false⟩,
   ⟨[0, 0, 1, 2, 0, 2, 3, 2], rejected07Word, [1, 5, 7, 2, 6, 0, 3, 4], true⟩,
   ⟨[0, 0, 1, 2, 2, 0, 1, 0], rejected13Word, [3, 7, 1, 6, 4, 0, 2, 5], true⟩,
   ⟨[0, 0, 1, 2, 2, 2, 1, 2], rejected12Word, [1, 5, 7, 2, 0, 4, 6, 3], true⟩,
   ⟨[0, 0, 3, 0, 0, 0, 1, 2], rejected07Word, [7, 3, 5, 2, 6, 4, 1, 0], false⟩,
   ⟨[0, 0, 3, 0, 0, 2, 1, 0], rejected07Word, [5, 1, 3, 6, 2, 4, 7, 0], true⟩,
   ⟨[0, 0, 3, 0, 2, 0, 3, 2], rejected13Word, [7, 3, 5, 2, 0, 4, 6, 1], true⟩,
   ⟨[0, 0, 3, 0, 2, 2, 3, 0], rejected13Word, [5, 1, 3, 2, 4, 0, 6, 7], false⟩,
   ⟨[0, 0, 3, 2, 0, 0, 1, 0], rejected07Word, [3, 7, 1, 2, 6, 4, 5, 0], false⟩,
   ⟨[0, 0, 3, 2, 0, 2, 1, 2], rejected08Word, [5, 1, 7, 6, 2, 4, 3, 0], true⟩,
   ⟨[0, 0, 3, 2, 2, 0, 3, 0], rejected13Word, [3, 7, 1, 2, 0, 4, 6, 5], true⟩,
   ⟨[0, 0, 3, 2, 2, 2, 3, 2], rejected12Word, [1, 5, 7, 6, 4, 0, 2, 3], true⟩,
   ⟨[0, 2, 1, 0, 0, 0, 3, 0], rejected08Word, [5, 1, 7, 2, 6, 0, 3, 4], true⟩,
   ⟨[0, 2, 1, 0, 0, 2, 3, 2], rejected07Word, [3, 7, 1, 6, 2, 0, 5, 4], false⟩,
   ⟨[0, 2, 1, 0, 2, 0, 1, 0], rejected13Word, [1, 5, 7, 6, 0, 4, 2, 3], false⟩,
   ⟨[0, 2, 1, 0, 2, 2, 1, 2], rejected12Word, [3, 7, 1, 2, 4, 0, 6, 5], false⟩,
   ⟨[0, 2, 1, 2, 0, 0, 3, 2], rejected07Word, [5, 1, 3, 2, 6, 0, 7, 4], true⟩,
   ⟨[0, 2, 1, 2, 0, 2, 3, 0], rejected07Word, [7, 3, 5, 6, 2, 0, 1, 4], false⟩,
   ⟨[0, 2, 1, 2, 2, 0, 1, 2], rejected12Word, [5, 1, 3, 2, 0, 4, 6, 7], true⟩,
   ⟨[0, 2, 1, 2, 2, 2, 1, 0], rejected12Word, [7, 3, 5, 2, 4, 0, 6, 1], false⟩,
   ⟨[0, 2, 3, 0, 0, 0, 1, 0], rejected07Word, [1, 5, 7, 6, 2, 4, 3, 0], true⟩,
   ⟨[0, 2, 3, 0, 0, 2, 1, 2], rejected08Word, [7, 3, 1, 2, 6, 4, 5, 0], false⟩,
   ⟨[0, 2, 3, 0, 2, 0, 3, 0], rejected13Word, [1, 5, 7, 2, 4, 0, 6, 3], false⟩,
   ⟨[0, 2, 3, 0, 2, 2, 3, 2], rejected12Word, [3, 7, 1, 6, 0, 4, 2, 5], false⟩,
   ⟨[0, 2, 3, 2, 0, 0, 1, 2], rejected08Word, [1, 5, 3, 6, 2, 4, 7, 0], true⟩,
   ⟨[0, 2, 3, 2, 0, 2, 1, 0], rejected08Word, [3, 7, 5, 2, 6, 4, 1, 0], false⟩,
   ⟨[0, 2, 3, 2, 2, 0, 3, 2], rejected12Word, [5, 1, 3, 6, 4, 0, 2, 7], true⟩,
   ⟨[0, 2, 3, 2, 2, 2, 3, 0], rejected12Word, [7, 3, 5, 6, 0, 4, 2, 1], false⟩,
   ⟨[0, 0, 1, 0, 1, 1, 2, 3], rejected29Word, [7, 6, 5, 2, 4, 1, 0, 3], false⟩,
   ⟨[0, 0, 1, 0, 1, 3, 2, 1], rejected32Word, [0, 1, 3, 7, 2, 4, 6, 5], false⟩,
   ⟨[0, 0, 1, 0, 3, 1, 0, 3], rejected20Word, [0, 3, 6, 1, 7, 4, 5, 2], true⟩,
   ⟨[0, 0, 1, 0, 3, 3, 0, 1], rejected22Word, [0, 3, 6, 1, 5, 4, 2, 7], true⟩,
   ⟨[0, 0, 1, 2, 1, 1, 2, 1], rejected40Word, [0, 1, 7, 5, 2, 4, 6, 3], false⟩,
   ⟨[0, 0, 1, 2, 1, 3, 2, 3], rejected20Word, [4, 7, 2, 5, 3, 0, 1, 6], true⟩,
   ⟨[0, 0, 1, 2, 3, 1, 0, 1], rejected32Word, [1, 2, 4, 0, 7, 5, 3, 6], true⟩,
   ⟨[0, 0, 1, 2, 3, 3, 0, 3], rejected29Word, [5, 0, 7, 4, 2, 3, 6, 1], false⟩,
   ⟨[0, 0, 3, 0, 1, 1, 0, 3], rejected21Word, [0, 3, 6, 1, 7, 2, 5, 4], true⟩,
   ⟨[0, 0, 3, 0, 1, 3, 0, 1], rejected20Word, [7, 6, 5, 0, 2, 3, 4, 1], false⟩,
   ⟨[0, 0, 3, 0, 3, 1, 2, 3], rejected36Word, [0, 3, 1, 7, 2, 4, 6, 5], true⟩,
   ⟨[0, 0, 3, 0, 3, 3, 2, 1], rejected29Word, [4, 7, 2, 3, 1, 6, 5, 0], true⟩,
   ⟨[0, 0, 3, 2, 1, 1, 0, 1], rejected29Word, [2, 5, 4, 1, 3, 0, 7, 6], true⟩,
   ⟨[0, 0, 3, 2, 1, 3, 0, 3], rejected36Word, [4, 7, 5, 3, 6, 0, 2, 1], true⟩,
   ⟨[0, 0, 3, 2, 3, 1, 2, 1], rejected20Word, [3, 2, 1, 4, 6, 7, 0, 5], false⟩,
   ⟨[0, 0, 3, 2, 3, 3, 2, 3], rejected21Word, [3, 2, 1, 4, 6, 5, 0, 7], false⟩,
   ⟨[0, 2, 1, 0, 1, 1, 2, 1], rejected20Word, [6, 1, 0, 3, 5, 2, 7, 4], true⟩,
   ⟨[0, 2, 1, 0, 1, 3, 2, 3], rejected22Word, [3, 2, 1, 4, 0, 7, 5, 6], false⟩,
   ⟨[0, 2, 1, 0, 3, 1, 0, 1], rejected29Word, [3, 2, 1, 6, 0, 5, 4, 7], false⟩,
   ⟨[0, 2, 1, 0, 3, 3, 0, 3], rejected28Word, [0, 3, 6, 7, 5, 4, 1, 2], true⟩,
   ⟨[0, 2, 1, 2, 1, 1, 2, 3], rejected28Word, [1, 4, 3, 0, 6, 5, 2, 7], false⟩,
   ⟨[0, 2, 1, 2, 1, 3, 2, 1], rejected29Word, [1, 4, 3, 0, 6, 7, 2, 5], false⟩,
   ⟨[0, 2, 1, 2, 3, 1, 0, 3], rejected40Word, [3, 4, 6, 0, 5, 7, 1, 2], true⟩,
   ⟨[0, 2, 1, 2, 3, 3, 0, 1], rejected20Word, [2, 5, 4, 7, 1, 6, 3, 0], true⟩,
   ⟨[0, 2, 3, 0, 1, 1, 0, 1], rejected36Word, [1, 4, 2, 0, 7, 5, 3, 6], false⟩,
   ⟨[0, 2, 3, 0, 1, 3, 0, 3], rejected29Word, [0, 3, 6, 7, 5, 2, 1, 4], true⟩,
   ⟨[0, 2, 3, 0, 3, 1, 2, 1], rejected21Word, [4, 7, 2, 5, 3, 6, 1, 0], true⟩,
   ⟨[0, 2, 3, 0, 3, 3, 2, 3], rejected20Word, [5, 0, 7, 6, 4, 1, 2, 3], false⟩,
   ⟨[0, 2, 3, 2, 1, 1, 0, 3], rejected20Word, [1, 4, 3, 2, 0, 5, 6, 7], false⟩,
   ⟨[0, 2, 3, 2, 1, 3, 0, 1], rejected21Word, [1, 4, 3, 2, 0, 7, 6, 5], false⟩,
   ⟨[0, 2, 3, 2, 3, 1, 2, 3], rejected29Word, [6, 1, 0, 5, 7, 4, 3, 2], true⟩,
   ⟨[0, 2, 3, 2, 3, 3, 2, 1], rejected36Word, [3, 2, 4, 6, 5, 7, 1, 0], false⟩,
   ⟨[0, 0, 1, 1, 0, 2, 1, 3], rejected27Word, [0, 4, 1, 2, 6, 3, 5, 7], false⟩,
   ⟨[0, 0, 1, 1, 2, 0, 3, 1], rejected33Word, [0, 1, 5, 7, 2, 3, 4, 6], false⟩,
   ⟨[0, 0, 1, 3, 0, 2, 1, 1], rejected72Word, [0, 4, 1, 2, 6, 7, 5, 3], false⟩,
   ⟨[0, 0, 1, 3, 2, 0, 3, 3], rejected71Word, [1, 2, 6, 0, 4, 3, 5, 7], true⟩,
   ⟨[0, 0, 3, 1, 0, 2, 3, 3], rejected73Word, [0, 4, 1, 2, 6, 7, 5, 3], true⟩,
   ⟨[0, 0, 3, 1, 2, 0, 1, 1], rejected71Word, [0, 1, 5, 7, 3, 6, 4, 2], false⟩,
   ⟨[0, 0, 3, 3, 0, 2, 3, 1], rejected27Word, [1, 5, 6, 7, 3, 0, 2, 4], true⟩,
   ⟨[0, 0, 3, 3, 2, 0, 1, 3], rejected37Word, [0, 1, 5, 3, 2, 7, 4, 6], true⟩,
   ⟨[0, 2, 1, 1, 0, 0, 1, 3], rejected72Word, [0, 4, 5, 2, 6, 3, 1, 7], false⟩,
   ⟨[0, 2, 1, 1, 2, 2, 3, 1], rejected71Word, [3, 0, 4, 2, 6, 1, 7, 5], true⟩,
   ⟨[0, 2, 1, 3, 0, 0, 1, 1], rejected27Word, [0, 4, 5, 2, 6, 7, 1, 3], false⟩,
   ⟨[0, 2, 1, 3, 2, 2, 3, 3], rejected44Word, [0, 6, 3, 7, 5, 1, 4, 2], true⟩,
   ⟨[0, 2, 3, 1, 0, 0, 3, 3], rejected27Word, [1, 5, 2, 7, 3, 4, 6, 0], true⟩,
   ⟨[0, 2, 3, 1, 2, 2, 1, 1], rejected37Word, [1, 2, 6, 4, 7, 0, 5, 3], false⟩,
   ⟨[0, 2, 3, 3, 0, 0, 3, 1], rejected73Word, [0, 4, 5, 2, 6, 3, 1, 7], true⟩,
   ⟨[0, 2, 3, 3, 2, 2, 1, 3], rejected71Word, [2, 3, 7, 5, 1, 4, 6, 0], false⟩,
   ⟨[0, 0, 1, 1, 1, 3, 0, 2], rejected31Word, [6, 1, 7, 5, 3, 4, 0, 2], true⟩,
   ⟨[0, 0, 1, 1, 3, 1, 2, 0], rejected31Word, [4, 3, 5, 7, 1, 6, 2, 0], true⟩,
   ⟨[0, 0, 1, 3, 1, 1, 0, 2], rejected30Word, [4, 3, 2, 7, 0, 6, 5, 1], true⟩,
   ⟨[0, 0, 1, 3, 3, 3, 2, 0], rejected31Word, [1, 2, 4, 6, 0, 3, 7, 5], true⟩,
   ⟨[0, 0, 3, 1, 1, 1, 2, 0], rejected30Word, [2, 5, 4, 1, 6, 0, 3, 7], true⟩,
   ⟨[0, 0, 3, 1, 3, 3, 0, 2], rejected31Word, [7, 4, 2, 0, 6, 5, 1, 3], true⟩,
   ⟨[0, 0, 3, 3, 1, 3, 2, 0], rejected31Word, [0, 7, 1, 3, 5, 2, 6, 4], true⟩,
   ⟨[0, 0, 3, 3, 3, 1, 0, 2], rejected31Word, [2, 5, 3, 1, 7, 0, 4, 6], true⟩,
   ⟨[0, 2, 1, 1, 1, 3, 0, 0], rejected31Word, [3, 0, 6, 4, 2, 1, 5, 7], true⟩,
   ⟨[0, 2, 1, 1, 3, 1, 2, 2], rejected30Word, [6, 1, 0, 5, 2, 4, 7, 3], true⟩,
   ⟨[0, 2, 1, 3, 1, 1, 0, 0], rejected30Word, [5, 6, 3, 2, 1, 7, 0, 4], true⟩,
   ⟨[0, 2, 1, 3, 3, 3, 2, 2], rejected30Word, [7, 4, 1, 0, 3, 5, 2, 6], true⟩,
   ⟨[0, 2, 3, 1, 1, 1, 2, 2], rejected30Word, [3, 0, 5, 4, 7, 1, 6, 2], true⟩,
   ⟨[0, 2, 3, 1, 3, 3, 0, 0], rejected30Word, [1, 2, 7, 6, 5, 3, 4, 0], true⟩,
   ⟨[0, 2, 3, 3, 1, 3, 2, 2], rejected31Word, [5, 6, 0, 2, 4, 7, 3, 1], true⟩,
   ⟨[0, 2, 3, 3, 3, 1, 0, 0], rejected30Word, [0, 7, 6, 3, 4, 2, 1, 5], true⟩,
   ⟨[0, 1, 0, 0, 0, 1, 2, 2], rejected12Word, [4, 0, 2, 7, 5, 1, 3, 6], true⟩,
   ⟨[0, 1, 0, 0, 0, 3, 2, 0], rejected08Word, [0, 4, 2, 7, 3, 5, 6, 1], true⟩,
   ⟨[0, 1, 0, 0, 2, 1, 0, 2], rejected12Word, [6, 2, 4, 7, 1, 5, 3, 0], false⟩,
   ⟨[0, 1, 0, 0, 2, 3, 0, 0], rejected08Word, [2, 6, 4, 3, 7, 5, 0, 1], false⟩,
   ⟨[0, 1, 0, 2, 0, 1, 2, 0], rejected12Word, [4, 0, 2, 3, 1, 5, 7, 6], true⟩,
   ⟨[0, 1, 0, 2, 0, 3, 2, 2], rejected07Word, [4, 0, 2, 3, 7, 1, 6, 5], true⟩,
   ⟨[0, 1, 0, 2, 2, 1, 0, 0], rejected12Word, [6, 2, 4, 3, 5, 1, 7, 0], false⟩,
   ⟨[0, 1, 0, 2, 2, 3, 0, 2], rejected07Word, [6, 2, 4, 7, 3, 1, 0, 5], false⟩]

/-- Recorded witnesses for the core Z at order 8, part 2. -/
def witnessesZ8Part2 : List (Witness 8) :=
  [⟨[0, 1, 2, 0, 0, 1, 0, 2], rejected13Word, [0, 4, 6, 3, 5, 1, 7, 2], false⟩,
   ⟨[0, 1, 2, 0, 0, 3, 0, 0], rejected07Word, [0, 4, 6, 7, 3, 5, 2, 1], true⟩,
   ⟨[0, 1, 2, 0, 2, 1, 2, 2], rejected12Word, [2, 6, 0, 7, 1, 5, 3, 4], false⟩,
   ⟨[0, 1, 2, 0, 2, 3, 2, 0], rejected08Word, [6, 2, 0, 3, 7, 5, 4, 1], false⟩,
   ⟨[0, 1, 2, 2, 0, 1, 0, 0], rejected13Word, [0, 4, 6, 7, 1, 5, 3, 2], false⟩,
   ⟨[0, 1, 2, 2, 0, 3, 0, 2], rejected08Word, [4, 0, 6, 3, 7, 1, 2, 5], true⟩,
   ⟨[0, 1, 2, 2, 2, 1, 2, 0], rejected12Word, [2, 6, 0, 3, 5, 1, 7, 4], false⟩,
   ⟨[0, 1, 2, 2, 2, 3, 2, 2], rejected07Word, [2, 6, 0, 7, 3, 1, 4, 5], false⟩,
   ⟨[0, 3, 0, 0, 0, 1, 2, 0], rejected08Word, [0, 4, 2, 3, 7, 1, 6, 5], true⟩,
   ⟨[0, 3, 0, 0, 0, 3, 2, 2], rejected13Word, [4, 0, 2, 7, 1, 5, 3, 6], false⟩,
   ⟨[0, 3, 0, 0, 2, 1, 0, 0], rejected08Word, [2, 6, 4, 7, 3, 1, 0, 5], false⟩,
   ⟨[0, 3, 0, 0, 2, 3, 0, 2], rejected13Word, [6, 2, 4, 7, 5, 1, 3, 0], true⟩,
   ⟨[0, 3, 0, 2, 0, 1, 2, 2], rejected07Word, [4, 0, 2, 7, 3, 5, 6, 1], true⟩,
   ⟨[0, 3, 0, 2, 0, 3, 2, 0], rejected13Word, [4, 0, 2, 3, 5, 1, 7, 6], false⟩,
   ⟨[0, 3, 0, 2, 2, 1, 0, 2], rejected07Word, [6, 2, 4, 3, 7, 5, 0, 1], false⟩,
   ⟨[0, 3, 0, 2, 2, 3, 0, 0], rejected13Word, [6, 2, 4, 3, 1, 5, 7, 0], true⟩,
   ⟨[0, 3, 2, 0, 0, 1, 0, 0], rejected07Word, [0, 4, 6, 3, 7, 1, 2, 5], true⟩,
   ⟨[0, 3, 2, 0, 0, 3, 0, 2], rejected12Word, [0, 4, 6, 3, 1, 5, 7, 2], true⟩,
   ⟨[0, 3, 2, 0, 2, 1, 2, 0], rejected08Word, [6, 2, 0, 7, 3, 1, 4, 5], false⟩,
   ⟨[0, 3, 2, 0, 2, 3, 2, 2], rejected13Word, [2, 6, 0, 7, 5, 1, 3, 4], true⟩,
   ⟨[0, 3, 2, 2, 0, 1, 0, 2], rejected08Word, [4, 0, 6, 7, 3, 5, 2, 1], true⟩,
   ⟨[0, 3, 2, 2, 0, 3, 0, 0], rejected12Word, [0, 4, 6, 7, 5, 1, 3, 2], true⟩,
   ⟨[0, 3, 2, 2, 2, 1, 2, 2], rejected07Word, [2, 6, 0, 3, 7, 5, 4, 1], false⟩,
   ⟨[0, 3, 2, 2, 2, 3, 2, 0], rejected13Word, [2, 6, 0, 3, 1, 5, 7, 4], true⟩,
   ⟨[0, 1, 0, 0, 1, 0, 3, 3], rejected20Word, [0, 5, 2, 3, 1, 4, 7, 6], false⟩,
   ⟨[0, 1, 0, 0, 1, 2, 3, 1], rejected29Word, [7, 0, 1, 4, 6, 5, 2, 3], true⟩,
   ⟨[0, 1, 0, 0, 3, 0, 1, 3], rejected21Word, [0, 5, 2, 3, 1, 6, 7, 4], false⟩,
   ⟨[0, 1, 0, 0, 3, 2, 1, 1], rejected36Word, [2, 3, 5, 7, 4, 6, 0, 1], false⟩,
   ⟨[0, 1, 0, 2, 1, 0, 3, 1], rejected28Word, [0, 5, 2, 1, 7, 4, 3, 6], false⟩,
   ⟨[0, 1, 0, 2, 1, 2, 3, 3], rejected40Word, [2, 5, 7, 1, 4, 6, 0, 3], true⟩,
   ⟨[0, 1, 0, 2, 3, 0, 1, 1], rejected29Word, [0, 5, 2, 1, 7, 6, 3, 4], false⟩,
   ⟨[0, 1, 0, 2, 3, 2, 1, 3], rejected20Word, [3, 4, 5, 6, 0, 7, 2, 1], true⟩,
   ⟨[0, 1, 2, 0, 1, 0, 1, 3], rejected36Word, [0, 5, 3, 1, 6, 4, 2, 7], false⟩,
   ⟨[0, 1, 2, 0, 1, 2, 1, 1], rejected21Word, [5, 6, 3, 4, 2, 7, 0, 1], true⟩,
   ⟨[0, 1, 2, 0, 3, 0, 3, 3], rejected29Word, [1, 2, 7, 6, 4, 3, 0, 5], true⟩,
   ⟨[0, 1, 2, 0, 3, 2, 3, 1], rejected20Word, [4, 1, 6, 7, 5, 0, 3, 2], false⟩,
   ⟨[0, 1, 2, 2, 1, 0, 1, 1], rejected20Word, [7, 0, 1, 2, 4, 3, 6, 5], true⟩,
   ⟨[0, 1, 2, 2, 1, 2, 1, 3], rejected29Word, [2, 3, 0, 7, 1, 4, 5, 6], false⟩,
   ⟨[0, 1, 2, 2, 3, 0, 3, 1], rejected22Word, [2, 3, 0, 5, 1, 6, 4, 7], false⟩,
   ⟨[0, 1, 2, 2, 3, 2, 3, 3], rejected28Word, [1, 2, 7, 6, 4, 5, 0, 3], true⟩,
   ⟨[0, 3, 0, 0, 1, 0, 3, 1], rejected22Word, [0, 5, 2, 3, 7, 4, 6, 1], false⟩,
   ⟨[0, 3, 0, 0, 1, 2, 3, 3], rejected32Word, [1, 0, 2, 6, 3, 5, 7, 4], false⟩,
   ⟨[0, 3, 0, 0, 3, 0, 1, 1], rejected20Word, [1, 2, 7, 0, 6, 5, 4, 3], true⟩,
   ⟨[0, 3, 0, 0, 3, 2, 1, 3], rejected29Word, [6, 7, 4, 3, 5, 0, 1, 2], false⟩,
   ⟨[0, 3, 0, 2, 1, 0, 3, 3], rejected29Word, [5, 6, 3, 2, 0, 7, 4, 1], true⟩,
   ⟨[0, 3, 0, 2, 1, 2, 3, 1], rejected20Word, [6, 7, 4, 1, 3, 2, 5, 0], false⟩,
   ⟨[0, 3, 0, 2, 3, 0, 1, 3], rejected36Word, [1, 2, 0, 6, 3, 5, 7, 4], true⟩,
   ⟨[0, 3, 0, 2, 3, 2, 1, 1], rejected21Word, [1, 2, 7, 0, 6, 3, 4, 5], true⟩,
   ⟨[0, 3, 2, 0, 1, 0, 1, 1], rejected29Word, [4, 1, 6, 5, 3, 2, 7, 0], false⟩,
   ⟨[0, 3, 2, 0, 1, 2, 1, 3], rejected20Word, [5, 6, 3, 4, 2, 1, 0, 7], true⟩,
   ⟨[0, 3, 2, 0, 3, 0, 3, 1], rejected32Word, [0, 3, 5, 1, 6, 4, 2, 7], true⟩,
   ⟨[0, 3, 2, 0, 3, 2, 3, 3], rejected40Word, [0, 3, 1, 7, 6, 4, 2, 5], true⟩,
   ⟨[0, 3, 2, 2, 1, 0, 1, 3], rejected21Word, [2, 3, 0, 5, 7, 4, 1, 6], false⟩,
   ⟨[0, 3, 2, 2, 1, 2, 1, 1], rejected36Word, [5, 6, 4, 2, 7, 1, 3, 0], true⟩,
   ⟨[0, 3, 2, 2, 3, 0, 3, 3], rejected20Word, [2, 3, 0, 5, 7, 6, 1, 4], false⟩,
   ⟨[0, 3, 2, 2, 3, 2, 3, 1], rejected29Word, [3, 4, 5, 0, 2, 1, 6, 7], true⟩,
   ⟨[0, 1, 0, 1, 0, 3, 0, 3], rejected02Word, [1, 5, 3, 7, 4, 6, 2, 0], false⟩,
   ⟨[0, 1, 0, 1, 2, 1, 2, 1], rejected23Word, [3, 0, 5, 4, 1, 7, 2, 6], true⟩,
   ⟨[0, 1, 0, 3, 0, 3, 0, 1], rejected02Word, [3, 7, 5, 1, 4, 2, 6, 0], true⟩,
   ⟨[0, 1, 0, 3, 2, 1, 2, 3], rejected23Word, [3, 2, 1, 6, 5, 7, 4, 0], false⟩,
   ⟨[0, 1, 2, 1, 0, 3, 2, 3], rejected02Word, [1, 5, 7, 3, 2, 4, 0, 6], true⟩,
   ⟨[0, 1, 2, 1, 2, 1, 0, 1], rejected03Word, [3, 0, 5, 6, 4, 2, 1, 7], true⟩,
   ⟨[0, 1, 2, 3, 0, 3, 2, 1], rejected02Word, [3, 7, 1, 5, 6, 4, 0, 2], false⟩,
   ⟨[0, 1, 2, 3, 2, 1, 0, 3], rejected23Word, [1, 2, 7, 6, 3, 5, 0, 4], true⟩,
   ⟨[0, 3, 0, 1, 0, 1, 0, 3], rejected02Word, [3, 7, 5, 1, 0, 6, 2, 4], true⟩,
   ⟨[0, 3, 0, 1, 2, 3, 2, 1], rejected03Word, [1, 2, 7, 4, 6, 0, 3, 5], true⟩,
   ⟨[0, 3, 0, 3, 0, 1, 0, 1], rejected02Word, [1, 5, 3, 7, 0, 2, 6, 4], false⟩,
   ⟨[0, 3, 0, 3, 2, 3, 2, 3], rejected03Word, [1, 0, 3, 2, 4, 6, 7, 5], false⟩,
   ⟨[0, 3, 2, 1, 0, 1, 2, 3], rejected02Word, [3, 7, 1, 5, 2, 0, 4, 6], false⟩,
   ⟨[0, 3, 2, 1, 2, 3, 0, 1], rejected03Word, [3, 2, 1, 0, 6, 4, 5, 7], false⟩,
   ⟨[0, 3, 2, 3, 0, 1, 2, 1], rejected02Word, [1, 5, 7, 3, 6, 0, 4, 2], true⟩,
   ⟨[0, 3, 2, 3, 2, 3, 0, 3], rejected23Word, [1, 0, 3, 4, 7, 5, 6, 2], false⟩,
   ⟨[0, 1, 0, 3, 1, 0, 1, 2], rejected30Word, [0, 5, 2, 1, 4, 6, 7, 3], false⟩,
   ⟨[0, 1, 0, 3, 1, 2, 1, 0], rejected31Word, [6, 3, 1, 7, 5, 0, 4, 2], false⟩,
   ⟨[0, 1, 0, 3, 3, 0, 3, 2], rejected30Word, [3, 2, 1, 6, 7, 5, 0, 4], false⟩,
   ⟨[0, 1, 0, 3, 3, 2, 3, 0], rejected30Word, [4, 1, 6, 5, 0, 2, 3, 7], false⟩,
   ⟨[0, 1, 2, 1, 1, 0, 3, 0], rejected31Word, [7, 6, 4, 2, 0, 1, 5, 3], false⟩,
   ⟨[0, 1, 2, 1, 1, 2, 3, 2], rejected30Word, [5, 4, 7, 0, 1, 3, 6, 2], false⟩,
   ⟨[0, 1, 2, 1, 3, 0, 1, 0], rejected31Word, [0, 5, 7, 1, 3, 6, 2, 4], false⟩,
   ⟨[0, 1, 2, 1, 3, 2, 1, 2], rejected31Word, [3, 2, 0, 6, 4, 5, 1, 7], false⟩,
   ⟨[0, 3, 0, 1, 1, 0, 1, 2], rejected30Word, [7, 6, 5, 2, 3, 1, 4, 0], false⟩,
   ⟨[0, 3, 0, 1, 1, 2, 1, 0], rejected31Word, [5, 4, 6, 0, 2, 3, 7, 1], false⟩,
   ⟨[0, 3, 0, 1, 3, 0, 3, 2], rejected31Word, [1, 0, 2, 4, 6, 7, 3, 5], false⟩,
   ⟨[0, 3, 0, 1, 3, 2, 3, 0], rejected31Word, [2, 7, 5, 3, 1, 4, 0, 6], false⟩,
   ⟨[0, 3, 2, 3, 1, 0, 3, 0], rejected31Word, [4, 1, 3, 5, 7, 2, 6, 0], false⟩,
   ⟨[0, 3, 2, 3, 1, 2, 3, 2], rejected30Word, [2, 7, 0, 3, 6, 4, 5, 1], false⟩,
   ⟨[0, 3, 2, 3, 3, 0, 1, 0], rejected30Word, [6, 3, 4, 7, 2, 0, 1, 5], false⟩,
   ⟨[0, 3, 2, 3, 3, 2, 1, 2], rejected30Word, [1, 0, 3, 4, 5, 7, 2, 6], false⟩,
   ⟨[0, 1, 1, 0, 0, 3, 1, 2], rejected73Word, [0, 4, 3, 6, 2, 1, 7, 5], false⟩,
   ⟨[0, 1, 1, 0, 2, 1, 3, 0], rejected71Word, [3, 2, 6, 4, 0, 5, 7, 1], false⟩,
   ⟨[0, 1, 1, 2, 0, 3, 1, 0], rejected27Word, [1, 5, 4, 3, 7, 6, 0, 2], false⟩,
   ⟨[0, 1, 1, 2, 2, 1, 3, 2], rejected44Word, [0, 2, 1, 5, 3, 7, 4, 6], false⟩,
   ⟨[0, 1, 3, 0, 0, 3, 3, 2], rejected27Word, [0, 4, 3, 6, 2, 5, 7, 1], true⟩,
   ⟨[0, 1, 3, 0, 2, 1, 1, 0], rejected37Word, [0, 3, 7, 5, 6, 1, 4, 2], false⟩,
   ⟨[0, 1, 3, 2, 0, 3, 3, 0], rejected72Word, [0, 4, 7, 6, 2, 5, 3, 1], true⟩,
   ⟨[0, 1, 3, 2, 2, 1, 1, 2], rejected71Word, [2, 1, 5, 3, 7, 0, 6, 4], true⟩,
   ⟨[0, 3, 1, 0, 0, 1, 1, 2], rejected27Word, [1, 5, 0, 3, 7, 2, 4, 6], false⟩,
   ⟨[0, 3, 1, 0, 2, 3, 3, 0], rejected33Word, [0, 3, 7, 1, 6, 5, 4, 2], true⟩,
   ⟨[0, 3, 1, 2, 0, 1, 1, 0], rejected73Word, [0, 4, 7, 6, 2, 5, 3, 1], false⟩,
   ⟨[0, 3, 1, 2, 2, 3, 3, 2], rejected71Word, [1, 0, 4, 6, 2, 7, 5, 3], false⟩]

/-- Recorded witnesses for the core Z at order 8, part 3. -/
def witnessesZ8Part3 : List (Witness 8) :=
  [⟨[0, 3, 3, 0, 0, 1, 3, 2], rejected72Word, [0, 4, 3, 6, 2, 1, 7, 5], true⟩,
   ⟨[0, 3, 3, 0, 2, 3, 1, 0], rejected71Word, [0, 3, 7, 1, 5, 2, 4, 6], true⟩,
   ⟨[0, 3, 3, 2, 0, 1, 3, 0], rejected27Word, [0, 4, 7, 6, 2, 1, 3, 5], true⟩,
   ⟨[0, 3, 3, 2, 2, 3, 1, 2], rejected37Word, [1, 0, 4, 2, 3, 6, 5, 7], true⟩,
   ⟨[0, 1, 1, 0, 1, 2, 0, 3], rejected30Word, [1, 6, 7, 2, 5, 3, 0, 4], true⟩,
   ⟨[0, 1, 1, 0, 3, 0, 2, 1], rejected31Word, [4, 7, 1, 3, 5, 6, 2, 0], true⟩,
   ⟨[0, 1, 1, 2, 1, 0, 0, 3], rejected30Word, [4, 7, 2, 3, 0, 6, 1, 5], true⟩,
   ⟨[0, 1, 1, 2, 3, 2, 2, 1], rejected30Word, [6, 5, 0, 1, 2, 4, 3, 7], true⟩,
   ⟨[0, 1, 3, 0, 1, 0, 2, 1], rejected30Word, [2, 1, 4, 5, 6, 0, 7, 3], true⟩,
   ⟨[0, 1, 3, 0, 3, 2, 0, 3], rejected30Word, [0, 3, 6, 7, 4, 2, 5, 1], true⟩,
   ⟨[0, 1, 3, 2, 1, 2, 2, 1], rejected30Word, [7, 0, 1, 4, 3, 5, 6, 2], true⟩,
   ⟨[0, 1, 3, 2, 3, 0, 0, 3], rejected31Word, [2, 1, 7, 5, 3, 0, 4, 6], true⟩,
   ⟨[0, 3, 1, 0, 1, 2, 0, 1], rejected31Word, [7, 0, 6, 4, 2, 5, 1, 3], true⟩,
   ⟨[0, 3, 1, 0, 3, 0, 2, 3], rejected31Word, [5, 2, 4, 6, 0, 7, 3, 1], true⟩,
   ⟨[0, 3, 1, 2, 1, 0, 0, 1], rejected31Word, [6, 5, 3, 1, 7, 4, 0, 2], true⟩,
   ⟨[0, 3, 1, 2, 3, 2, 2, 3], rejected30Word, [3, 4, 5, 0, 7, 1, 2, 6], true⟩,
   ⟨[0, 3, 3, 0, 1, 0, 2, 3], rejected31Word, [0, 3, 5, 7, 1, 2, 6, 4], true⟩,
   ⟨[0, 3, 3, 0, 3, 2, 0, 1], rejected30Word, [5, 2, 3, 6, 1, 7, 4, 0], true⟩,
   ⟨[0, 3, 3, 2, 1, 2, 2, 3], rejected31Word, [1, 6, 0, 2, 4, 3, 7, 5], true⟩,
   ⟨[0, 3, 3, 2, 3, 0, 0, 1], rejected31Word, [3, 4, 2, 0, 6, 1, 5, 7], true⟩,
   ⟨[0, 1, 1, 1, 0, 1, 3, 3], rejected12Word, [3, 7, 5, 0, 2, 6, 4, 1], true⟩,
   ⟨[0, 1, 1, 1, 0, 3, 3, 1], rejected13Word, [1, 5, 3, 4, 6, 2, 0, 7], true⟩,
   ⟨[0, 1, 1, 1, 2, 1, 1, 3], rejected07Word, [3, 7, 5, 0, 4, 2, 1, 6], true⟩,
   ⟨[0, 1, 1, 1, 2, 3, 1, 1], rejected08Word, [5, 1, 3, 4, 0, 2, 7, 6], false⟩,
   ⟨[0, 1, 1, 3, 0, 1, 3, 1], rejected12Word, [7, 3, 1, 0, 2, 6, 4, 5], true⟩,
   ⟨[0, 1, 1, 3, 0, 3, 3, 3], rejected12Word, [5, 1, 7, 0, 6, 2, 4, 3], false⟩,
   ⟨[0, 1, 1, 3, 2, 1, 1, 1], rejected07Word, [7, 3, 1, 0, 4, 2, 5, 6], true⟩,
   ⟨[0, 1, 1, 3, 2, 3, 1, 3], rejected07Word, [5, 1, 7, 4, 0, 2, 3, 6], false⟩,
   ⟨[0, 1, 3, 1, 0, 1, 1, 3], rejected13Word, [3, 7, 5, 0, 6, 2, 4, 1], false⟩,
   ⟨[0, 1, 3, 1, 0, 3, 1, 1], rejected12Word, [1, 5, 3, 4, 2, 6, 0, 7], false⟩,
   ⟨[0, 1, 3, 1, 2, 1, 3, 3], rejected07Word, [3, 7, 5, 4, 0, 6, 1, 2], true⟩,
   ⟨[0, 1, 3, 1, 2, 3, 3, 1], rejected08Word, [5, 1, 3, 0, 4, 6, 7, 2], false⟩,
   ⟨[0, 1, 3, 3, 0, 1, 1, 1], rejected13Word, [7, 3, 1, 0, 6, 2, 4, 5], false⟩,
   ⟨[0, 1, 3, 3, 0, 3, 1, 3], rejected13Word, [5, 1, 7, 0, 2, 6, 4, 3], true⟩,
   ⟨[0, 1, 3, 3, 2, 1, 3, 1], rejected07Word, [7, 3, 1, 4, 0, 6, 5, 2], true⟩,
   ⟨[0, 1, 3, 3, 2, 3, 3, 3], rejected07Word, [5, 1, 7, 0, 4, 6, 3, 2], false⟩,
   ⟨[0, 3, 1, 1, 0, 1, 3, 1], rejected13Word, [5, 1, 7, 4, 6, 2, 0, 3], true⟩,
   ⟨[0, 3, 1, 1, 0, 3, 3, 3], rejected13Word, [7, 3, 1, 4, 2, 6, 0, 5], false⟩,
   ⟨[0, 3, 1, 1, 2, 1, 1, 1], rejected08Word, [1, 5, 7, 4, 0, 2, 3, 6], false⟩,
   ⟨[0, 3, 1, 1, 2, 3, 1, 3], rejected08Word, [3, 7, 1, 0, 4, 2, 5, 6], true⟩,
   ⟨[0, 3, 1, 3, 0, 1, 3, 3], rejected12Word, [1, 5, 3, 0, 6, 2, 4, 7], false⟩,
   ⟨[0, 3, 1, 3, 0, 3, 3, 1], rejected13Word, [3, 7, 5, 4, 2, 6, 0, 1], false⟩,
   ⟨[0, 3, 1, 3, 2, 1, 1, 3], rejected07Word, [1, 5, 3, 4, 0, 2, 7, 6], false⟩,
   ⟨[0, 3, 1, 3, 2, 3, 1, 1], rejected08Word, [7, 3, 5, 0, 4, 2, 1, 6], true⟩,
   ⟨[0, 3, 3, 1, 0, 1, 1, 1], rejected12Word, [5, 1, 7, 4, 2, 6, 0, 3], false⟩,
   ⟨[0, 3, 3, 1, 0, 3, 1, 3], rejected12Word, [7, 3, 1, 4, 6, 2, 0, 5], true⟩,
   ⟨[0, 3, 3, 1, 2, 1, 3, 1], rejected08Word, [1, 5, 7, 0, 4, 6, 3, 2], false⟩,
   ⟨[0, 3, 3, 1, 2, 3, 3, 3], rejected08Word, [3, 7, 1, 4, 0, 6, 5, 2], true⟩,
   ⟨[0, 3, 3, 3, 0, 1, 1, 3], rejected13Word, [1, 5, 3, 0, 2, 6, 4, 7], true⟩,
   ⟨[0, 3, 3, 3, 0, 3, 1, 1], rejected12Word, [3, 7, 5, 4, 6, 2, 0, 1], true⟩,
   ⟨[0, 3, 3, 3, 2, 1, 3, 3], rejected07Word, [1, 5, 3, 0, 4, 6, 7, 2], false⟩,
   ⟨[0, 3, 3, 3, 2, 3, 3, 1], rejected08Word, [7, 3, 5, 4, 0, 6, 1, 2], true⟩,
   ⟨[0, 1, 1, 1, 1, 0, 2, 2], rejected40Word, [0, 5, 3, 1, 2, 4, 6, 7], false⟩,
   ⟨[0, 1, 1, 1, 1, 2, 2, 0], rejected20Word, [6, 5, 0, 7, 1, 2, 3, 4], true⟩,
   ⟨[0, 1, 1, 1, 3, 0, 0, 2], rejected32Word, [3, 0, 6, 2, 5, 7, 1, 4], true⟩,
   ⟨[0, 1, 1, 1, 3, 2, 0, 0], rejected29Word, [7, 2, 5, 6, 0, 1, 4, 3], false⟩,
   ⟨[0, 1, 1, 3, 1, 0, 2, 0], rejected29Word, [3, 6, 1, 2, 4, 5, 0, 7], false⟩,
   ⟨[0, 1, 1, 3, 1, 2, 2, 2], rejected28Word, [3, 6, 1, 2, 4, 7, 0, 5], false⟩,
   ⟨[0, 1, 1, 3, 3, 0, 0, 0], rejected20Word, [0, 7, 6, 5, 3, 4, 1, 2], true⟩,
   ⟨[0, 1, 1, 3, 3, 2, 0, 2], rejected40Word, [1, 6, 4, 2, 7, 5, 3, 0], true⟩,
   ⟨[0, 1, 3, 1, 1, 0, 0, 2], rejected29Word, [2, 1, 4, 5, 7, 0, 3, 6], true⟩,
   ⟨[0, 1, 3, 1, 1, 2, 0, 0], rejected36Word, [3, 6, 0, 2, 5, 7, 1, 4], false⟩,
   ⟨[0, 1, 3, 1, 3, 0, 2, 2], rejected20Word, [7, 2, 5, 4, 6, 3, 0, 1], false⟩,
   ⟨[0, 1, 3, 1, 3, 2, 2, 0], rejected21Word, [4, 3, 2, 1, 7, 6, 5, 0], true⟩,
   ⟨[0, 1, 3, 3, 1, 0, 0, 0], rejected21Word, [0, 7, 6, 5, 3, 2, 1, 4], true⟩,
   ⟨[0, 1, 3, 3, 1, 2, 0, 2], rejected20Word, [5, 4, 7, 2, 0, 1, 6, 3], false⟩,
   ⟨[0, 1, 3, 3, 3, 0, 2, 0], rejected36Word, [0, 7, 5, 3, 2, 4, 6, 1], true⟩,
   ⟨[0, 1, 3, 3, 3, 2, 2, 2], rejected29Word, [6, 5, 0, 1, 3, 4, 7, 2], true⟩,
   ⟨[0, 3, 1, 1, 1, 0, 2, 0], rejected32Word, [0, 5, 7, 3, 2, 4, 6, 1], false⟩,
   ⟨[0, 3, 1, 1, 1, 2, 2, 2], rejected29Word, [5, 4, 7, 0, 6, 3, 2, 1], false⟩,
   ⟨[0, 3, 1, 1, 3, 0, 0, 0], rejected22Word, [0, 7, 6, 5, 1, 4, 2, 3], true⟩,
   ⟨[0, 3, 1, 1, 3, 2, 0, 2], rejected20Word, [2, 1, 4, 3, 5, 6, 7, 0], true⟩,
   ⟨[0, 3, 1, 3, 1, 0, 2, 2], rejected20Word, [4, 3, 2, 1, 7, 0, 5, 6], true⟩,
   ⟨[0, 3, 1, 3, 1, 2, 2, 0], rejected22Word, [1, 0, 3, 6, 2, 5, 7, 4], false⟩,
   ⟨[0, 3, 1, 3, 3, 0, 0, 2], rejected29Word, [1, 0, 3, 4, 2, 7, 6, 5], false⟩,
   ⟨[0, 3, 1, 3, 3, 2, 0, 0], rejected28Word, [0, 7, 6, 3, 1, 4, 5, 2], true⟩,
   ⟨[0, 3, 3, 1, 1, 0, 0, 0], rejected20Word, [3, 6, 1, 0, 2, 7, 4, 5], false⟩,
   ⟨[0, 3, 3, 1, 1, 2, 0, 2], rejected21Word, [3, 6, 1, 0, 2, 5, 4, 7], false⟩,
   ⟨[0, 3, 3, 1, 3, 0, 2, 0], rejected29Word, [4, 3, 2, 7, 5, 6, 1, 0], true⟩,
   ⟨[0, 3, 3, 1, 3, 2, 2, 2], rejected36Word, [1, 0, 6, 4, 7, 5, 3, 2], false⟩,
   ⟨[0, 3, 3, 3, 1, 0, 0, 2], rejected36Word, [4, 3, 1, 7, 6, 0, 2, 5], true⟩,
   ⟨[0, 3, 3, 3, 1, 2, 0, 0], rejected29Word, [0, 7, 6, 3, 1, 2, 5, 4], true⟩,
   ⟨[0, 3, 3, 3, 3, 0, 2, 2], rejected21Word, [1, 0, 3, 6, 4, 7, 2, 5], false⟩,
   ⟨[0, 3, 3, 3, 3, 2, 2, 0], rejected20Word, [1, 0, 3, 6, 4, 5, 2, 7], false⟩]

/-- The recorded witnesses for the core Z at order 8. -/
def witnessesZ8 : List (Witness 8) :=
  witnessesZ8Part0 ++ witnessesZ8Part1 ++ witnessesZ8Part2 ++ witnessesZ8Part3

theorem chunkZ8_0000 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_0001 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_0010 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_0011 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_0100 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_0101 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_0110 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_0111 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_1000 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_1001 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_1010 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_1011 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_1100 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_1101 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_1110 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem chunkZ8_1111 : (allVec 3 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem halfZ8 : (allVec 7 fun v => diagBody (coreN 1 0 2 2 0 0 8) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core Z at order 8. -/
theorem diagCheckZ8 : diagCheck (castK (n := 8) (coreN 1 0 2 2 0 0 8)) (gtST (z4z2Add) (z4z2Neg) (zCode)) witnessesZ8 = true :=
  (diagCheckN_eq (coreN 1 0 2 2 0 0 8) _ _).symm.trans
    (allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons chunkZ8_0000 chunkZ8_0001) (allVec_cons chunkZ8_0010 chunkZ8_0011)) (allVec_cons (allVec_cons chunkZ8_0100 chunkZ8_0101) (allVec_cons chunkZ8_0110 chunkZ8_0111))) (allVec_cons (allVec_cons (allVec_cons chunkZ8_1000 chunkZ8_1001) (allVec_cons chunkZ8_1010 chunkZ8_1011)) (allVec_cons (allVec_cons chunkZ8_1100 chunkZ8_1101) (allVec_cons chunkZ8_1110 chunkZ8_1111)))) halfZ8)

/-- The phases over the core Z at order 8. -/
theorem diagZ8 (δ : Fin 8 → ZMod 4) (h0 : δ 0 = 0)
    (hM : FiniteType (ofExponents (dkdExponent (castK (n := 8) (coreN 1 0 2 2 0 0 8)) δ))) :
    IsOfGroupType (ofExponents (dkdExponent (castK (n := 8) (coreN 1 0 2 2 0 0 8)) δ)) ∨
      ∃ w ∈ witnessesZ8, EquivalentHere (ofExponents (dkdExponent (castK (n := 8) (coreN 1 0 2 2 0 0 8)) δ)) (wordMatrix 8 w.word) :=
  diagCheck_sound (diagCheckZ8)
    (gtST_sound eZ4Z2 (by decide +kernel) (by decide +kernel) (zCode) (by decide +kernel) formZ
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨1, 0⟩) (by decide)
      (by decide +kernel)) δ h0 hM

end SymPlGH.Paper.OrderEightFamily
