module

public import SymPlGH.Problem.Native.NativeInverseBankVacuum

/-!
# The occupied read of the genuine vacuum cap

The marked cap of a current has its original atom read in
the same occupied category as the two bank tables. The cap
scale is carried by the marked placement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Colour" => Fin l ⊕ Fin r
local notation "E" => MarkedOwnerCut.Category R embed
local notation "Atom" => Fin C.split.blockCount

end SymPlGH.TwoSorted.NativeBankShoreData
