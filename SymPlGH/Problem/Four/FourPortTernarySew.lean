module

public import SymPlGH.Problem.Four.FourPortTiedFactorUniqueness

/-!
# Even ternary tests on a tied four-port table

The tested ports are adjacent. The other two ports of the four-port
table remain exposed together with the first port of the test.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped BigOperators Classical

variable {K G : Type} [Field K] {d : ℕ}

/-- The parity of a three-bit word. -/
def ternaryOdd (s : Cube 3) : Bool :=
  (s 0).xor ((s 1).xor (s 2))

/-- The tester word with the last two bits replaced. -/
def fourPortTesterWord (s : Cube 3) (u : Bool × Bool) : Cube 3 :=
  ![s 0, u.1, u.2]

/-- The four-bit word sewn at port `j`. -/
def fourPortSewnWord (j : Fin 4) (s : Cube 3) (u : Bool × Bool) : Cube 4 :=
  fun k => ![u.1, u.2, s 1, s 2] (k - j)

/-- The sewn word reads the first tested letter two places after the pin. -/
@[simp] theorem fourPortSewnWord_left (j : Fin 4) (s : Cube 3) (u : Bool × Bool) :
    fourPortSewnWord j s u (j+2) = s 1 := by
  fin_cases j <;> rfl

/-- The sewn word reads the second tested letter three places after the pin. -/
@[simp] theorem fourPortSewnWord_right (j : Fin 4) (s : Cube 3) (u : Bool × Bool) :
    fourPortSewnWord j s u (j+3) = s 2 := by
  fin_cases j <;> rfl

/-- The literal contraction in the normality test, with its counting
factor carried by the physical seam. -/
def fourPortTernarySew {S : Type} [CommSemiring S] (group : Fin d → G) (j : Fin 4)
    (test : G → Cube 3 → S) (table : (Fin d → Cube 4) → S) (s : Fin d → Cube 3) : S :=
  ∑ u : Fin d → Bool × Bool,
    (∏ i, test (group i) (fourPortTesterWord (s i) (u i))) *
      table (fun i => fourPortSewnWord j (s i) (u i))

end SymPlGH.SheetSelector
