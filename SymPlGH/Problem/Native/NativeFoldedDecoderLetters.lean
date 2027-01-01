module

public import SymPlGH.Problem.Native.NativeFoldedBirthFringe

/-!
# The fixed occupied letters of the folded decoder bank

The two banks use successive disjoint ranges of letter numbers.
An inverse witness reads the chosen representative of its
occupied range in precisely that bank.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {side other : Bool}
  {colour oppositeColour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} {D : NativeBankShoreData C}
  {probe : CheckerboardEncoderControl R other oppositeColour embed}
  {source : PlacedCheckerboardSource R side other colour oppositeColour embed} {x : D.Label}

/-- Both inverse witnesses select the same actual bank row:
the normalized occupied range depends on the original adjoint. -/
theorem InverseBankVacuum.inverse_eq (first second : D.InverseBankVacuum probe x source) :
    first.inverse = second.inverse := by
  rw [first.label,second.label,ActualCurrentBank.label_eq_iff]
  unfold NativeBasedCurrentPlacement.occupiedRange
  rw [first.representative,second.representative]

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.TwoSorted.NativeFoldedDecoder

open SymPlGH.TwoSorted.NativeBankShoreData SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)

/-- The number of a left letter. -/
def leftLetterNumber (offset : ℕ) (x : left.Label) : ℕ :=
  offset + (ActualCurrentBank.numbering left.finiteHost x).val

/-- The number of a right letter. -/
def rightLetterNumber (offset : ℕ) (x : right.Label) : ℕ :=
  offset + Nat.card left.Label + (ActualCurrentBank.numbering right.finiteHost x).val

end SymPlGH.TwoSorted.NativeFoldedDecoder
