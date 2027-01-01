module

public import SymPlGH.Problem.Initial.InitialLiveFoldedReplayOwners
public import SymPlGH.Problem.Folded.FoldedOwnerRecipeEarlierRefs

/-!
# Entrance directory length and its first chronological handle range
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted NativeSourceOneRoster
open scoped Classical

variable {l r : ℕ} (P : Presentation l r)

section Paid

variable {P} {R : ResiduePalette P}
  {U I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {lc rc : I ↪ Fin l ⊕ Fin r} {embed : P.field.K →+* ℂ}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData L) (right : NativeBankShoreData Q)
  (fallbackRow : PaidEntranceTemplate P)
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster left right one original kind) {count width : ℕ}
  (slots : Slot ≃ Fin width) (coupons : Fin count → FixedCoupon original kind)
  (fallback : CompletedEntranceCoupon P)

local notation "Legal" => LegalSquarePaidQueryInput left right fallbackRow roster slots coupons fallback
local notation "Writer" => squarePaidQueryWithVacuaProgram left right fallbackRow roster slots coupons fallback

end Paid

end SymPlGH.Record
