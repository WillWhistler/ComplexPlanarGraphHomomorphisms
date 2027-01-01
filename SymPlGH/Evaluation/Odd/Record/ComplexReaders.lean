module

public import SymPlGH.Evaluation.Odd.Record.ComplexDatum
public import SymPlGH.Evaluation.Odd.Structure.DatumReaders
public import SymPlGH.Evaluation.Odd.Structure.DatumReaderHerm
public import SymPlGH.Evaluation.Odd.Structure.DatumComplex

/-!
# The slot readers of a record datum from its reference and passage laws

Lemma 13.19 (the readers `Θ_i` are the right actions of the central
point images `z_i` on `F(Y) = R ⊗ Y`), Lemma 13.27 ( `α_g γ_i = γ_{g(i)}`), Lemmas 13.19, 13.27 and 15.17.

The six reader laws of the record datum hold for the slot readers `R(z_i)` of a pointed code in the
reference algebra with central point images, given only the laws of the reference algebra and of
the passages (`ComplexRecordData.ReferenceLaws`), not the reader laws themselves. This makes the
slot readers available when a datum is being built. All statements are in complex coordinates
(`ComplexRecordData`), the form in which the datum is built before it is read in an exact field.

* `ReferenceLaws`: associativity, unit laws, special, Frobenius, the slot automorphisms are algebra
  maps, and the passage laws (unitary, product, unit, slot action);
* `Laws.to_reference_laws`: the laws of the datum give them;
* `slotReader`, and `slotReader_left`, `slotReader_right`, `slotReader_orth`, `slotReader_sum`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Kronecker Matrix

variable (C : ComplexRecordData)

/-- **The laws of the reference algebra and of the passages** (for Corollary 31.5). -/
structure ReferenceLaws : Prop where
  mul_assoc : ∀ i a b c, ∑ t, C.mul i (t, c) * C.mul t (a, b) = ∑ t, C.mul i (a, t) * C.mul t (b, c)
  unit_mul : ∀ i b, ∑ a, C.unit a * C.mul i (a, b) = if i = b then 1 else 0
  mul_unit : ∀ i a, ∑ b, C.unit b * C.mul i (a, b) = if i = a then 1 else 0
  special : C.mul * C.comul = 1
  frobenius : ∀ i j a b, ∑ t, C.mul i (a, t) * C.comul (t, j) b =
    ∑ t, C.comul (i, j) t * C.mul t (a, b)
  slotAction_mul_hom : ∀ g i a b, ∑ t, C.slotAction g i t * C.mul t (a, b) =
    ∑ s, ∑ s', C.mul i (s, s') * C.slotAction g s a * C.slotAction g s' b
  passage_unitary_left : ∀ a, (C.passage a)ᴴ * C.passage a = 1
  passage_unitary_right : ∀ a, C.passage a * (C.passage a)ᴴ = 1
  passage_mul : ∀ a y' v x y y'', ∑ t, C.passage a (y', v) (t, y) * C.mul t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, C.passage a (y₁, s) (y'', y) * C.passage a (y', t) (x, y₁) * C.mul v (t, s)
  passage_unit : ∀ a y' v y, ∑ u, C.unit u * C.passage a (y', v) (u, y) =
    if y' = y then C.unit v else 0
  passage_slotAction : ∀ a g y' v u y, ∑ t, C.passage a (y', v) (t, y) * C.slotAction g t u =
    ∑ t, C.slotAction g v t * C.passage a (y', t) (u, y)

variable {C}

/-- The laws of the datum give the laws of the reference and the passages. -/
theorem Laws.to_reference_laws (laws : C.Laws) : C.ReferenceLaws where
  mul_assoc := laws.mul_assoc
  unit_mul := laws.unit_mul
  mul_unit := laws.mul_unit
  special := laws.special
  frobenius := laws.frobenius
  slotAction_mul_hom := laws.slotAction_mul_hom
  passage_unitary_left := laws.passage_unitary_left
  passage_unitary_right := laws.passage_unitary_right
  passage_mul := laws.passage_mul
  passage_unit := laws.passage_unit
  passage_slotAction := laws.passage_slotAction

variable (C)

variable {C}

/-- The commutation of the passage with the multiplication, entrywise. -/
theorem ReferenceLaws.hcm (laws : C.ReferenceLaws) (a : Fin C.letters) (t : Fin C.rdim)
    (y₅ y : Fin (C.letterDim a)) (b s₄ : Fin C.rdim) :
    ∑ u, (C.passage a)ᴴ (t, y₅) (y, u) * C.mul u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', C.mul t (s, s₂) * (C.passage a)ᴴ (s, y') (y, b) *
        (C.passage a)ᴴ (s₂, y₅) (y', s₄) :=
  inverse_productLaw C.mul (C.passage a) (C.passage a)ᴴ (laws.passage_unitary_left a)
    (laws.passage_unitary_right a) (fun y' v x y'' y => laws.passage_mul a y' v x y y'') t y₅ y b s₄

/-- The unit of the reference as a column. -/
abbrev unitCol (C : ComplexRecordData) : Matrix (Fin C.rdim) Unit ℂ := Matrix.of fun i _ => C.unit i

/-- **The reference algebra is special dagger Frobenius**, in the matrix conventions of
`SpecialDaggerFrobeniusMatrix`. -/
theorem ReferenceLaws.specialDaggerFrobenius (laws : C.ReferenceLaws) :
    SpecialDaggerFrobeniusMatrix C.mul C.unitCol 1 where
  leftUnit := by
    ext i b
    simp only [unitCol, insertLeftUnit, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, id,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← laws.unit_mul i b]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rightUnit := by
    ext i a
    simp only [unitCol, insertRightUnit, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, id,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    simp only [ite_true]
    rw [← laws.mul_unit i a]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  assoc := by
    ext i ⟨a, b, c⟩
    simp only [multiplyFirstPair, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id,
      Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    conv_rhs => rw [Finset.sum_comm]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact laws.mul_assoc i a b c
  special := laws.special
  frobenius := by
    ext ⟨i, j⟩ ⟨a, b⟩
    simp only [multiplyFirstPair, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, id,
      Equiv.prodAssoc_symm_apply]
    conv_rhs => rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    conv_rhs => enter [2, x]; rw [Finset.sum_eq_single j (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp only [ite_true, mul_one, one_mul]
    have h := laws.frobenius i j a b
    simp only [ComplexRecordData.comul, Matrix.conjTranspose_apply] at h
    exact h.symm

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
