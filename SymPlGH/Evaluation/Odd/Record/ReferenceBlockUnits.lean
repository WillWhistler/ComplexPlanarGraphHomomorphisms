module

public import SymPlGH.Evaluation.Odd.Record.ActionReaderTwoSided

/-!
# The block units of the reference from its matrix units (Lemma 15.17)

Lemmas 13.19 and 15.17 (the regular summand `R` is a
special dagger Frobenius algebra), Section 13 (the reference algebras with their simple blocks).

For complex record data with a full system of matrix units `e_(b,j,k)` (`ComplexRecordData.ReferenceUnits`), the
block unit of a block `b` is `E_b = ∑_j e_(b,j,j)`:

* `prod_blockUnit_blockUnit`, `leftMul_blockUnit_mul`: the block units are orthogonal idempotents, and so are their
  left multiplications; `sum_blockUnit`: they sum to the unit;
* `trace_leftMul_blockUnit`: the left regular action of `E_b` has trace `n_b²`, `n_b` the size of the block;
* `corner_unit`: `e_(b,j,j) w e_(b,j,j) = n_b⁻¹ ⟨e_(b,j,j), w⟩ e_(b,j,j)`;
* `central_eq_sum_blockUnit`: every central element is `∑_b c_b E_b`, with `c_b = n_b⁻¹ ⟨e_(b,0,0), z⟩`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix

variable {C : ComplexRecordData}

/-- The product commutes with finite sums on the left. -/
theorem prod_sum_left {ι : Type} (s : Finset ι) (f : ι → Fin C.rdim → ℂ) (w : Fin C.rdim → ℂ) :
    C.prod (∑ i ∈ s, f i) w = ∑ i ∈ s, C.prod (f i) w := by
  simp only [prod_eq_rightMul, Matrix.mulVec_sum]

/-- The product commutes with finite sums on the right. -/
theorem prod_sum_right {ι : Type} (s : Finset ι) (w : Fin C.rdim → ℂ) (f : ι → Fin C.rdim → ℂ) :
    C.prod w (∑ i ∈ s, f i) = ∑ i ∈ s, C.prod w (f i) := by
  simp only [prod_eq_leftMul, Matrix.mulVec_sum]

/-- The product is linear on the left under scalars. -/
theorem prod_smul_left (c : ℂ) (v w : Fin C.rdim → ℂ) : C.prod (c • v) w = c • C.prod v w := by
  simp only [prod_eq_rightMul, Matrix.mulVec_smul]

/-- The product with zero on the left is zero. -/
theorem prod_zero_left (w : Fin C.rdim → ℂ) : C.prod 0 w = 0 := by
  simp only [prod_eq_rightMul, Matrix.mulVec_zero]

/-- The product with zero on the right is zero. -/
theorem prod_zero_right (w : Fin C.rdim → ℂ) : C.prod w 0 = 0 := by
  simp only [prod_eq_leftMul, Matrix.mulVec_zero]

/-- Left multiplication by zero is zero. -/
theorem leftMul_zero : C.leftMul 0 = 0 := by
  ext i b
  simp [leftMul]

variable (U : C.ReferenceUnits)

/-- **The block unit of a block**: `E_b = ∑_j e_(b,j,j)`. -/
def blockUnit (b : Fin U.blocks) : Fin C.rdim → ℂ := ∑ j, U.unit b j j

/-- Matrix units of one block multiply as matrix units. -/
theorem unit_mul_same (b : Fin U.blocks) (j k j' k' : Fin (U.size b)) :
    C.prod (U.unit b j k) (U.unit b j' k') = if k = j' then U.unit b j k' else 0 := by
  rw [U.unit_mul, dite_eq_left rfl]

/-- Matrix units of different blocks multiply to zero. -/
theorem unit_mul_ne {b b' : Fin U.blocks} (h : b ≠ b') (j k : Fin (U.size b)) (j' k' : Fin (U.size b')) :
    C.prod (U.unit b j k) (U.unit b' j' k') = 0 :=
  SymPlGH.Evaluation.Odd.Record.ComplexRecordData.ReferenceUnits.unit_mul_block U b b' h j k j' k'

/-- `E_b e_(b',j,k) = [b = b'] e_(b',j,k)`. -/
theorem prod_blockUnit_unit (b b' : Fin U.blocks) (j k : Fin (U.size b')) :
    C.prod (blockUnit U b) (U.unit b' j k) = if b = b' then U.unit b' j k else 0 := by
  rw [blockUnit, prod_sum_left]
  by_cases h : b = b'
  · subst h
    simp only [unit_mul_same, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i _ => unit_mul_ne U h _ _ _ _

/-- `e_(b',j,k) E_b = [b = b'] e_(b',j,k)`. -/
theorem prod_unit_blockUnit (b b' : Fin U.blocks) (j k : Fin (U.size b')) :
    C.prod (U.unit b' j k) (blockUnit U b) = if b = b' then U.unit b' j k else 0 := by
  rw [blockUnit, prod_sum_right]
  by_cases h : b = b'
  · subst h
    simp only [unit_mul_same, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i _ => unit_mul_ne U (Ne.symm h) _ _ _ _

/-- **The block units are orthogonal idempotents.** -/
theorem prod_blockUnit_blockUnit (b b' : Fin U.blocks) :
    C.prod (blockUnit U b) (blockUnit U b') = if b = b' then blockUnit U b else 0 := by
  rw [show blockUnit U b' = ∑ j, U.unit b' j j from rfl, prod_sum_right]
  simp only [prod_blockUnit_unit]
  by_cases h : b = b'
  · subst h
    simp only [ite_true]
    rfl
  · simp only [ite_eq_right h, Finset.sum_const_zero]

/-- **The block units sum to the unit.** -/
theorem sum_blockUnit : ∑ b, blockUnit U b = C.unit := U.unit_sum

/-- **The left multiplications by the block units are orthogonal idempotents.** -/
theorem leftMul_blockUnit_mul (laws : C.ReferenceLaws) (b b' : Fin U.blocks) :
    C.leftMul (blockUnit U b) * C.leftMul (blockUnit U b') =
      if b = b' then C.leftMul (blockUnit U b) else 0 := by
  rw [← leftMul_prod laws, prod_blockUnit_blockUnit]
  split_ifs
  · rfl
  · exact leftMul_zero

/-- **The left regular action of a block unit has trace `n_b²`** (Lemma 15.17: the block of size `n_b`). -/
theorem trace_leftMul_blockUnit (b : Fin U.blocks) :
    (C.leftMul (blockUnit U b)).trace = (U.size b : ℂ) * U.size b := by
  rw [trace_eq_of_expand _ _ _ U.expand']
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, ← prod_eq_leftMul, prod_blockUnit_unit]
  rw [Finset.sum_eq_single b]
  · have pos : (U.size b : ℂ) ≠ 0 := by exact_mod_cast (U.size_pos b).ne'
    simp only [ite_true, U.unit_inner, and_self, dite_true, inv_mul_cancel₀ pos, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro b' _ hb
    simp [Ne.symm hb, cinner_zero_right]
  · simp

/-- **The corner of an element at a diagonal unit**: `e_(b,j,j) w e_(b,j,j) = n_b⁻¹ ⟨e_(b,j,j), w⟩ e_(b,j,j)`. -/
theorem corner_unit (b : Fin U.blocks) (j : Fin (U.size b)) (w : Fin C.rdim → ℂ) :
    C.prod (C.prod (U.unit b j j) w) (U.unit b j j) =
      ((U.size b : ℂ)⁻¹ * cinner (U.unit b j j) w) • U.unit b j j := by
  conv_lhs => rw [U.expand' w]
  rw [prod_sum_right, prod_sum_left]
  simp only [prod_smul_right, prod_smul_left]
  rw [Finset.sum_eq_single ⟨b, (j, j)⟩]
  · simp only [unit_mul_same, ite_true]
  · rintro ⟨b', j', k'⟩ _ hs
    by_cases hb : b = b'
    · subst hb
      rw [unit_mul_same]
      by_cases hj : j = j'
      · subst hj
        rw [ite_eq_left rfl, unit_mul_same]
        have hk : k' ≠ j := fun hk => hs (by rw [hk])
        rw [ite_eq_right hk, smul_zero]
      · rw [ite_eq_right hj, prod_zero_left, smul_zero]
    · rw [unit_mul_ne U hb, prod_zero_left, smul_zero]
  · simp

/-- **Every central element is a combination of the block units** (Lemma 15.17): `z = ∑_b c_b E_b`, with
`c_b = n_b⁻¹ ⟨e_(b,0,0), z⟩`. -/
theorem central_eq_sum_blockUnit (laws : C.ReferenceLaws) {z : Fin C.rdim → ℂ} (hz : C.IsCentral z) :
    z = ∑ b, ((U.size b : ℂ)⁻¹ * cinner (U.unit b (U.first b) (U.first b)) z) • blockUnit U b := by
  have hc := (isCentral_iff_prod z).mp hz
  have hunit : ∀ (b : Fin U.blocks) (j k : Fin (U.size b)), C.prod z (U.unit b j k) =
      ((U.size b : ℂ)⁻¹ * cinner (U.unit b (U.first b) (U.first b)) z) • U.unit b j k := by
    intro b j k
    set f := U.first b
    set E := U.unit b f f
    have e1 : U.unit b j k = C.prod (C.prod (U.unit b j f) E) (U.unit b f k) := by
      rw [unit_mul_same, ite_eq_left rfl, unit_mul_same, ite_eq_left rfl]
    have hE : C.prod z E = C.prod (C.prod E z) E := by
      conv_lhs => rw [← (show C.prod E E = E by rw [unit_mul_same, ite_eq_left rfl])]
      rw [← prod_assoc laws, hc E]
    rw [e1, ← prod_assoc laws, ← prod_assoc laws, hc, prod_assoc laws (U.unit b j f), hE, corner_unit,
      prod_smul_right, prod_smul_left]
  conv_lhs => rw [← prod_unit laws z, ← sum_blockUnit U]
  rw [prod_sum_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [blockUnit, prod_sum_right, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => hunit b j j

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
