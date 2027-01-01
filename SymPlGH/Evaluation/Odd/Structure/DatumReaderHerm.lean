module

public import SymPlGH.Evaluation.Odd.Structure.DatumReaders
public import SymPlGH.Evaluation.Odd.Structure.DatumComplex
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks

/-!
# The slot readers of the record datum are self-adjoint (Lemma 13.19)

Lemma 13.19: the readers `Θ_i` are orthogonal bimodule projections; Lemma 13.19: the point images
`z_i` are central self-adjoint projections.

The right action of `z ∈ K` on the opening is unitarily conjugate, through the passage, to right
multiplication on `K`: `R(z) = c^{-1} (I_Y ⊗ R_K(z)) c` (`rightActM_eq_conj`, from the inverse product
law and `c^{-1} c = 1`). For `z` central and self-adjoint in the special dagger Frobenius algebra `K`,
`R_K(z) = L_K(z)` and `L_K(z)^* = L_K(z^*) = L_K(z)` (`frobeniusLeftAction_adjoint_point`), so
`R(z)` is self-adjoint over `ℂ` (`rightActM_selfAdjoint`). Through the complex embedding of the record
field this gives `reader_herm` for the slot readers (`Laws.slotReader_herm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- **The right action on the opening is conjugate to right multiplication on `K`**:
`R(z) = c^{-1} (I ⊗ R_K(z)) c`. -/
theorem rightActM_eq_conj (m : Matrix G (G × G) 𝕜) (c : Matrix (Y × G) (G × Y) 𝕜)
    (c' : Matrix (G × Y) (Y × G) 𝕜) (left : c' * c = 1)
    (hcm : ∀ t y₅ y b s₄, ∑ u, c' (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * c' (s, y') (y, b) * c' (s₂, y₅) (y', s₄))
    (z : G → 𝕜) :
    rightActM m c' z = c' * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulM m z) * c := by
  have cc : ∀ s y'' a y, ∑ y₂, ∑ g', c' (s, y'') (y₂, g') * c (y₂, g') (a, y) =
      if s = a ∧ y'' = y then 1 else 0 := by
    intro s y'' a y
    have h := congrFun (congrFun left (s, y'')) (a, y)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] using h
  ext ⟨i, y'⟩ ⟨a, y⟩
  simp only [rightActM, rightMulM, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  symm
  calc
    _ = ∑ y₂, ∑ g', ∑ t, z t * c (y₂, g') (a, y) * ∑ g, c' (i, y') (y₂, g) * m g (g', t) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.1, x.2.2.2, x.2.2.1),
        fun z => (z.1, z.2.1, z.2.2.2, z.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ y₂, ∑ g', ∑ t, z t * c (y₂, g') (a, y) *
        ∑ s, ∑ s₂, ∑ y'', m i (s, s₂) * c' (s, y'') (y₂, g') * c' (s₂, y') (y'', t) := by
      simp only [hcm]
    _ = ∑ t, ∑ s, ∑ s₂, ∑ y'', z t * m i (s, s₂) * c' (s₂, y') (y'', t) *
        ∑ y₂, ∑ g', c' (s, y'') (y₂, g') * c (y₂, g') (a, y) := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.1, x.2.1),
        fun z => (z.2.2.2.2.1, z.2.2.2.2.2, z.1, z.2.1, z.2.2.1, z.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = _ := by
      simp only [cc, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

end SymPlGH.Evaluation.Odd.Record.RecordDatum
