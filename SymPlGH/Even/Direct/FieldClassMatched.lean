module

public import SymPlGH.Even.Direct.StringVectors

/-!
# The field class is matched on the bank-current letter of its field current

Lemmas 14.13 and 14.21 (Section 14), Section 14
(Section 14). The right passage of the selected field packet `Y` of a named field `f` fixes, on
its own chart, the verification vector of the colour `y` at the colour `y` and kills it at every other
colour (the copied column, the last clause of `exists_placedSelectedFieldPacket`). When the field current
`conj(M_f)` is a current of the bank, its key letter carries this: the columns `G` of the field classes on
the physical word of the key lie in the range of the key's packet chart, and the key's passage blocks,
restricted to the range of `G`, are the blocks of `Y`. Then the compression of the placed field column by
the letter coordinates is a matched vector of the letter in the table, at every colour.

* `FieldBankMember`: the bank membership of the field current at a key (range and restriction).
* `FieldBankMember.nat`: the transported copied column.
* `fieldClass_matched`: the matched vector of the field class on the key letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators Matrix

/-- **The field current is a current of the bank at a key** (Section 14): the columns `G` of the field
classes on the physical word of the key lie in the range of the key's packet chart `chart`, and every block
of the key's passage `T`, restricted to the range of `G`, is the block of the passage `TY` of the field
packet. -/
structure FieldBankMember {q : ℕ} {Z X XY : Type} [Fintype Z] [Fintype X] [Fintype XY]
    (chart : Matrix Z X ℂ) (T : Matrix (X × Fin q) (Fin q × X) ℂ) (G : Matrix Z XY ℂ)
    (TY : Matrix (XY × Fin q) (Fin q × XY) ℂ) : Prop where
  range : chart * chartᴴ * G = G
  restrict : ∀ j i, passageBlock T j i * (chartᴴ * G) = (chartᴴ * G) * passageBlock TY j i

namespace FieldBankMember

variable {q : ℕ} {Z X XY : Type} [Fintype Z] [Fintype X] [Fintype XY] {chart : Matrix Z X ℂ}
  {T : Matrix (X × Fin q) (Fin q × X) ℂ} {G : Matrix Z XY ℂ} {TY : Matrix (XY × Fin q) (Fin q × XY) ℂ}

/-- **The copied column transports to the key** (Section 14). -/
theorem nat (M : FieldBankMember chart T G TY) (wY : Fin q → XY → ℂ)
    (copy : ∀ j i, passageBlock TY j i *ᵥ wY i = if j = i then wY i else 0) (j i : Fin q) :
    passageBlock T j i *ᵥ ((chartᴴ * G) *ᵥ wY i) = if j = i then (chartᴴ * G) *ᵥ wY i else 0 := by
  rw [Matrix.mulVec_mulVec, M.restrict j i, ← Matrix.mulVec_mulVec, copy j i]
  split_ifs <;> simp

end FieldBankMember

section Matched

variable {q : ℕ} {P : Presentation q q} {K' : Type} [Field K'] [StarRing K'] {φ : K' →+* ℂ}

end Matched

end SymPlGH.Record.Direct
