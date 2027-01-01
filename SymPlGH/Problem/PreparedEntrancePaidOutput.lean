module

public import SymPlGH.Problem.Entrance.EntranceSquarePaidQuery

/-!
# A prepared entrance determines its entire paid output
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {U I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {lc rc : I ↪ Fin l ⊕ Fin r} {embed : P.field.K →+* ℂ}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData L) (right : NativeBankShoreData Q)
  (fallbackRow : PaidEntranceTemplate P)
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster left right one original kind) {count width : ℕ}
  (slots : Slot ≃ Fin width) (coupons : Fin count → FixedCoupon original kind) (fallback : CompletedEntranceCoupon P)

local notation "Prepare" => prepareSquarePaidQueryProgram left right fallbackRow
local notation "Legal" => LegalSquarePaidQueryInput left right fallbackRow roster slots coupons fallback
local notation "Writer" => squarePaidQueryWithVacuaProgram left right fallbackRow roster slots coupons fallback

section Machine

variable {Input : Type} {bits : BitEncoding Input}
  (compiler : Program Input (Option (EntranceSquarePaidQueryInput P)) bits
    (optionBitEncoding (entranceSquarePaidQueryInputBits P)))
  (default : EntranceSquarePaidQueryInput P)

private def readOfferedPaidInput : Program Input (EntranceSquarePaidQueryInput P) bits
    (entranceSquarePaidQueryInputBits P) :=
  (optionGetD (entranceSquarePaidQueryInputBits P) default).comp compiler

local notation "Read" => readOfferedPaidInput compiler default
local notation "Admissible" => fun word : EntranceSquarePaidQueryInput P =>
  LegalPaidEntranceRoster R (roster.paidEntranceTemplateRowsProgram slots coupons fallback)
    ((Prepare).run word).1

attribute [local irreducible] prepareSquarePaidQueryProgram squarePaidQueryWithVacuaProgram

end Machine

end SymPlGH.TwoSorted.NativeSourceOneRoster
