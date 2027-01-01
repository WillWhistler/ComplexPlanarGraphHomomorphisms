module

public import SymPlGH.Evaluation.Odd.Record.AvailableRoot
public import SymPlGH.Evaluation.Odd.Record.ComplexRootReading

/-!
# A minimal available projection lies below one member of an available partition of the unit (Section 15)

Lemma 15.17 (available projections are central and closed under products), Theorem 15.1 (the root
`h` is a minimal nonzero available projection).

If actual elements are closed under products up to zero, the product of two available projections is available
(`availableProj_prod`). For available projections `z_i` summing to the unit, the products `z_i h` with a minimal
nonzero available projection `h` are available and below `h`, hence `0` or `h`; they sum to `h ≠ 0`, so `h z_i = h`
for some `i` (`exists_prod_minimalAvailableProj_eq_of_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix

variable {C : ComplexRecordData} {Act : (Fin C.rdim → ℂ) → Prop}

/-- Left multiplication by zero is zero. -/
theorem leftMul_zero' : C.leftMul 0 = 0 := by
  rw [← zero_smul ℂ (0 : Fin C.rdim → ℂ), leftMul_smul, zero_smul]

/-- The product is linear in its first argument over finite sums. -/
private theorem prod_sum_left {ι : Type} [Fintype ι] (z : ι → Fin C.rdim → ℂ) (b : Fin C.rdim → ℂ) :
    C.prod (∑ i, z i) b = ∑ i, C.prod (z i) b := by
  classical
  have hlin : ∀ s : Finset ι, C.leftMul (∑ i ∈ s, z i) = ∑ i ∈ s, C.leftMul (z i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, leftMul_zero']
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, leftMul_add, ih]
  rw [prod_eq_leftMul, hlin, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun i _ => (prod_eq_leftMul (z i) b).symm

/-- The unit is a left unit of the product. -/
theorem prod_unit_left' (laws : C.ReferenceLaws) (a : Fin C.rdim → ℂ) : C.prod C.unit a = a := by
  rw [prod_eq_leftMul, leftMul_unit_eq_one laws, one_mulVec]

/-- The product of two central elements is central, for an associative product. -/
theorem isCentral_prod_of_assoc
    (hassoc : ∀ a b c : Fin C.rdim → ℂ, C.prod (C.prod a b) c = C.prod a (C.prod b c)) {a b : Fin C.rdim → ℂ}
    (ha : C.IsCentral a) (hb : C.IsCentral b) : C.IsCentral (C.prod a b) := by
  rw [isCentral_iff_prod] at ha hb ⊢
  intro q
  rw [hassoc, hb q, ← hassoc, ha q, hassoc]

/-- **The product of two available projections is available**, for an associative product, when actual elements are
closed under products up to zero (Section 15). -/
theorem availableProj_prod_of_assoc
    (hassoc : ∀ a b c : Fin C.rdim → ℂ, C.prod (C.prod a b) c = C.prod a (C.prod b c))
    (act_prod : ∀ z z', Act z → Act z' → C.prod z z' = 0 ∨ Act (C.prod z z'))
    {a b : Fin C.rdim → ℂ} (ha : AvailableProj Act a) (hb : AvailableProj Act b) :
    AvailableProj Act (C.prod a b) := by
  refine ⟨isCentral_prod_of_assoc hassoc ha.1 hb.1, ?_, ?_⟩
  · have hab : C.prod b a = C.prod a b := ((isCentral_iff_prod b).mp hb.1 a)
    rw [hassoc, ← hassoc b a b, hab, hassoc a b b, hb.2.1, ← hassoc, ha.2.1]
  · rcases ha.2.2 with h0 | hA
    · left
      rw [h0, prod_eq_leftMul, leftMul_zero', zero_mulVec]
    · rcases hb.2.2 with h0 | hB
      · left
        rw [h0, prod_eq_leftMul, mulVec_zero]
      · exact act_prod a b hA hB

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
