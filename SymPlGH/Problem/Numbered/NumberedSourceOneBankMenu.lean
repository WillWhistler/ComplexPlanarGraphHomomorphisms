module

public import SymPlGH.Problem.Native.NativeCollarBankLookup

/-!
# Bank and field entries at the original source-one slots

A fixed source-one roster determines the letters by its printed
slot numbers. Outside those numbers the empty packet supplies
the identity bank map and the original two wire units.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Record

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc emb} {one : U}
  {L : NativeUniformCodeModel R false lc emb} {N : NativeUniformCodeModel R true rc emb}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData N}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot] {original : Kind → NativeOriginalSegment source}
  {kind : Slot → Kind} (roster : NativeSourceOneRoster DL DR one original kind)

namespace NativeSourceOneEncoding

omit [Nonempty I] in
/-- An original occupied coordinate survives its source-one inclusion. -/
theorem index_nonempty {y : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    {v : Fin y → Bool} {p : Fin y → R.PortCurrent} {a b : U}
    {O : NativeMarkedSourcePacket source a b v p Z} (E : NativeSourceOneEncoding one O)
    (occupied : Nonempty Z) : Nonempty E.Index := by
  classical
  by_contra empty
  let _ : IsEmpty E.Index := not_nonempty_iff.mp empty
  let z := occupied.some
  have read := congrArg (fun M : Matrix Z Z ℂ => M z z) E.isometry
  simp [Matrix.mul_apply] at read

end NativeSourceOneEncoding

namespace NativeSourceOneRoster

variable {width : ℕ} (slots : Slot ≃ Fin width)

/-- Interpret the printed number at its original incidence slot. -/
def numberedSegment (a : ℕ) : NativeSourceOneSegment source one :=
  if h : a < width then NativeSourceOneSegment.ofEncoding (roster.encoding (slots.symm ⟨a,h⟩))
  else NativeSourceOneSegment.empty DL.control DR.control one

/-- The numbered segment at slot number `i` is the source-one segment of the encoding at that slot. -/
@[simp]
theorem numberedSegment_at (i : Fin width) :
    roster.numberedSegment slots i.val = NativeSourceOneSegment.ofEncoding (roster.encoding (slots.symm i)) :=
  dite_eq_left i.isLt

variable {side : Bool} {C : NativeUniformCodeModel R side (if side then rc else lc) emb}
  (D : NativeBankShoreData C) {c : ℕ} (number : D.Label ≃ Fin c)
  (occupied : ∀ s, Nonempty (original (kind s)).Index)

end NativeSourceOneRoster
end SymPlGH.TwoSorted
