module

public import SymPlGH.Problem.Initial.InitialSquareVacuumNumbers

/-!
# The occupied comparison row in the expanded entrance atlas
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Record

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind)
  {count : ℕ} (coupons : Fin count → FixedCoupon original kind)
  {V S E : Type} {nv ns ne : ℕ}
  (vertex : Fin nv ≃ V) (square : Fin ns ≃ S) (edge : Fin ne ≃ E)
  (label : E → EntranceLabel count kind)

local notation "Print" => OccupiedOwnerVacua.row
  (ActualCurrentBank.numbering DR.finiteHost) (ActualCurrentBank.numbering DL.finiteHost)

end SymPlGH.TwoSorted.NativeSourceOneRoster
