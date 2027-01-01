module

public import SymPlGH.Problem.CliffordWordActions
public import SymPlGH.Core.FourCycleIsingSeriesDefect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# One selected pair and its spectator coordinates

The selected bits use the cyclic order 00, 10, 11, 01.
All other bits are retained with their physical addresses.
The displayed logarithmic rotation exponentiates to the
fixed positive four-cycle test.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Boolean (Cube)
open SymPlGH.SheetSelector (bitSign)
open SymPlGH
open scoped Matrix Classical

variable {d : ℕ}

/-- The cyclic order on two selected bits. -/
def pairedBitCycle : Bool × Bool ≃ Fin 4 where
  toFun b := if b.1 then if b.2 then 2 else 1 else if b.2 then 3 else 0
  invFun i := (decide (i = 1 ∨ i = 2),decide (i = 2 ∨ i = 3))
  left_inv := by rintro ⟨x,y⟩; cases x <;> cases y <;> decide
  right_inv := by intro i; fin_cases i <;> decide

/-- The remaining coordinates, in their original numbering. -/
abbrev PairSpectatorBits (i j : Fin d) := {h : Fin d // h ≠ i ∧ h ≠ j} → Bool

/-- Keep one marked pair, and keep every other bit separately. -/
def splitPhysicalBitPair (i j : Fin d) (distinct : i ≠ j) :
    Cube d ≃ (Bool × Bool) × PairSpectatorBits i j where
  toFun x := ((x i,x j),fun h => x h.val)
  invFun v h := if first : h = i then v.1.1 else if second : h = j then v.1.2 else v.2 ⟨h,first,second⟩
  left_inv := by
    intro x
    funext h
    by_cases first : h = i
    · subst h
      simp
    · by_cases second : h = j
      · subst h
        simp [distinct.symm]
      · simp [first,second]
  right_inv := by
    rintro ⟨⟨x,y⟩,rest⟩
    apply Prod.ext
    · simp [distinct.symm]
    · funext h
      simp [h.property.1,h.property.2]

/-- Undoing the split of a bit pair puts the first bit of the pair at `i`. -/
theorem splitPhysicalBitPair_symm_first (i j : Fin d) (distinct : i ≠ j)
    (v : (Bool × Bool) × PairSpectatorBits i j) :
    (splitPhysicalBitPair i j distinct).symm v i = v.1.1 := by
  simp [splitPhysicalBitPair]

/-- Undoing the split of a bit pair puts the second bit of the pair at `j`. -/
theorem splitPhysicalBitPair_symm_second (i j : Fin d) (distinct : i ≠ j)
    (v : (Bool × Bool) × PairSpectatorBits i j) :
    (splitPhysicalBitPair i j distinct).symm v j = v.1.2 := by
  simp [splitPhysicalBitPair,distinct.symm]

/-- Undoing the split of a bit pair puts the remaining bits at the other coordinates. -/
theorem splitPhysicalBitPair_symm_rest (i j : Fin d) (distinct : i ≠ j)
    (v : (Bool × Bool) × PairSpectatorBits i j) (h : {h : Fin d // h ≠ i ∧ h ≠ j}) :
    (splitPhysicalBitPair i j distinct).symm v h.val = v.2 h := by
  simp [splitPhysicalBitPair,h.property.1,h.property.2]

/-- The sum of the two disagreement terms and the ordered
skew term at the positive four-cycle test. -/
def pairedRotationLog (x y : Bool × Bool) : ℝ :=
  (Real.log 2 / 2) *
    ((if x.1 = y.1 then 0 else 1) + (if x.2 = y.2 then 0 else 1)) +
  (Real.log 2 / 4) * (bitSign x.1 * bitSign y.2 - bitSign x.2 * bitSign y.1)

/-- The exponential of the paired rotation logarithm at `(x, y)` is the rotating pair kernel at the
    paired bit cycles of `x` and `y`. -/
theorem exp_pairedRotationLog (x y : Bool × Bool) :
    Real.exp (pairedRotationLog x y) = rotatingPairKernel 2 1 (pairedBitCycle x) (pairedBitCycle y) := by
  change Real.exp (pairedRotationLog x y) =
    if ((pairedBitCycle y).val + 4 - (pairedBitCycle x).val) % 4 = 0 then 1
    else if ((pairedBitCycle y).val + 4 - (pairedBitCycle x).val) % 4 = 1 then 2
    else if ((pairedBitCycle y).val + 4 - (pairedBitCycle x).val) % 4 = 2 then 2 * 1 else 1
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  have expTwo (v : ℝ) (ln : v = Real.log 2) : Real.exp v = 2 := ln ▸ Real.exp_log (by norm_num)
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [pairedRotationLog,pairedBitCycle,bitSign] <;>
    (try apply expTwo) <;> ring

end SymPlGH.GHStatement
