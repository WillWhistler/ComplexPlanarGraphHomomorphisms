module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateRecord

/-!
# The atoms of the tables at a tuple of tags

See Section 17. Over a signature with readers, the atoms of
the tables at a tuple of tags (`tableAtoms`): a coupon is its matrix; a reader is the tag of its letter at the entry
of the tuple read by its first reference, or zero when that entry is not a tag of its letter. These atoms are the
tables (`atomsAreTables_tableAtoms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp
open scoped Kronecker

variable {n : ℕ} {S : CouponSignature n} (readers : Fin n → ℕ) (dim : Fin n → ℕ) {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
  (tag : ∀ a, Fin (readers a) → Matrix (Fin (dim a)) (Fin (dim a)) K)
  {D : ℕ} [NeZero D] (zs : List (Fin D))

/-- **The atoms of the tables at a tuple of tags**: a coupon is its matrix; a reader is the tag of its letter at the
entry of the tuple read by its first reference, or zero when that entry is not a tag of its letter. -/
def tableAtoms (a : RefAtom (withReaders S)) :
    Matrix (WordIdx dim ((withReaders S).output a.1)) (WordIdx dim ((withReaders S).input a.1)) K :=
  Fin.addCases (motive := fun i => TagRefs →
      Matrix (WordIdx dim ((withReaders S).output i)) (WordIdx dim ((withReaders S).input i)) K)
    (fun k _ => (mat k).submatrix (Equiv.cast (congrArg (WordIdx dim) (withReaders_output_coupon S k)))
      (Equiv.cast (congrArg (WordIdx dim) (withReaders_input_coupon S k))))
    (fun x r => if h : (zs.getD r.1.2 0).val < readers x then
        (tag x ⟨_, h⟩ ⊗ₖ (1 : Matrix Unit Unit K)).submatrix
          (Equiv.cast (congrArg (WordIdx dim) (withReaders_output_reader S x)))
          (Equiv.cast (congrArg (WordIdx dim) (withReaders_input_reader S x)))
      else 0)
    a.1 a.2

/-- The table atom of a coupon is its matrix. -/
theorem tableAtoms_coupon (k : Fin S.coupons) (r : TagRefs) :
    tableAtoms readers dim mat tag zs (Fin.castAdd n k, r) =
      (mat k).submatrix (Equiv.cast (congrArg (WordIdx dim) (withReaders_output_coupon S k)))
        (Equiv.cast (congrArg (WordIdx dim) (withReaders_input_coupon S k))) := by
  simp only [tableAtoms, Fin.addCases_left]

/-- The table atom of a reader is its tag at the referenced position. -/
theorem tableAtoms_reader (x : Fin n) (r : TagRefs) :
    tableAtoms readers dim mat tag zs (Fin.natAdd S.coupons x, r) =
      if h : (zs.getD r.1.2 0).val < readers x then
        (tag x ⟨_, h⟩ ⊗ₖ (1 : Matrix Unit Unit K)).submatrix
          (Equiv.cast (congrArg (WordIdx dim) (withReaders_output_reader S x)))
          (Equiv.cast (congrArg (WordIdx dim) (withReaders_input_reader S x)))
      else 0 := by
  simp only [tableAtoms, Fin.addCases_right]

/-- **The atoms of the tables at a tuple of tags are the tables.** -/
theorem atomsAreTables_tableAtoms (okC : Fin S.coupons → Prop) :
    AtomsAreTables readers dim mat tag (tableAtoms readers dim mat tag zs) zs okC where
  coupon k _ r := by
    ext i j
    simp only [tableAtoms, Fin.addCases_left, Matrix.submatrix_apply, Equiv.cast_apply, cast_cast, cast_eq]
  reader a t := by
    ext i j
    simp only [tableAtoms, Fin.addCases_right, Matrix.submatrix_apply, Ribbon.readerRefs]
    split_ifs <;> simp [Equiv.cast_apply]

end SymPlGH.Evaluation.Ordinary.TypedRecord
