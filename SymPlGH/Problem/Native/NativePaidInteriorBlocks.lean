module

public import SymPlGH.Problem.Native.NativeOccupiedForwardSquare
public import SymPlGH.Problem.SavedHostNativeOperator

/-!
# The two block equations of a placed old interior

The marked body and its naturality are read in the same occupied
charts. Selecting the original source labels changes neither the
marked rectangle nor its coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open SymPlGH SymPlGH.CopyPartition SymPlGH.PhysicalPassage
open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r} {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {v : Fin m → Bool} {q : Fin m → R.PortCurrent}

end SymPlGH.TwoSorted.NativeOccupiedCut

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH SymPlGH.CopyPartition SymPlGH.PhysicalPassage SymPlGH.TwoSorted.NativeOccupiedCut
open CategoryTheory

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}

private abbrev ordered (A : NativeSourceOneSegment sources one) := OrderedWord.fromShoreVector A.val.word

end SymPlGH.TwoSorted.NativeSourceOneSegment
