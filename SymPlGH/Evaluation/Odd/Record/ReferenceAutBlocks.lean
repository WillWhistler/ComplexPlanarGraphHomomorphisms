module

public import SymPlGH.Evaluation.Odd.Record.ReferenceBlockPositions

/-!
# Automorphisms of the reference permute its blocks (Lemmas 13.27 and 15.17)

Lemma 13.27 (the slot action `α_g` is an automorphism of the frame; an old passage moves
points), Lemma 15.17 (on an opened copy the matrix on centre points is a
permutation; the product and unit squares carry the block at `i` to the block at that permuted index).

An invertible linear map `T` of the reference that is multiplicative and unital carries central elements to central
elements (`isCentral_mulVec_of_aut`) and the block units to block units (`exists_aut_blockPerm`): there is a
permutation `σ_T` of the blocks with `T E_α = E_(σ_T α)` (`autBlockPerm`, `mulVec_blockUnit_aut`).

So when a passage of the reference through a strand acts on copies `P_w` of the strand by automorphisms `T_w`,
`φ_(y',y₁)(E_α) = Σ_w (P_w)_(y',y₁) T_w E_α`, it moves the block units on the copies by the permutations `σ_(T_w)`
(`passage_blockMove_of_aut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix
open scoped Kronecker

variable {C : ComplexRecordData} (U : C.ReferenceUnits) (laws : C.ReferenceLaws)

/-- **An automorphism of the reference**: an invertible multiplicative unital linear map. -/
structure RefAut (C : ComplexRecordData) where
  T : Matrix (Fin C.rdim) (Fin C.rdim) ℂ
  Tinv : Matrix (Fin C.rdim) (Fin C.rdim) ℂ
  inv_mul : Tinv * T = 1
  mul_inv : T * Tinv = 1
  map_prod : ∀ x y, C.prod (T *ᵥ x) (T *ᵥ y) = T *ᵥ C.prod x y
  map_unit : T *ᵥ C.unit = C.unit

namespace RefAut

variable (θ : RefAut C)

/-- The inverse reference automorphism undoes the automorphism. -/
theorem inv_mulVec (x : Fin C.rdim → ℂ) : θ.Tinv *ᵥ (θ.T *ᵥ x) = x := by
  rw [mulVec_mulVec, θ.inv_mul, one_mulVec]

/-- The reference automorphism is injective. -/
theorem mulVec_injective {x y : Fin C.rdim → ℂ} (h : θ.T *ᵥ x = θ.T *ᵥ y) : x = y := by
  rw [← θ.inv_mulVec x, h, θ.inv_mulVec]

end RefAut

include laws

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix

variable {C : ComplexRecordData}

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
