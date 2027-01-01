module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCut

/-!
# The window operators of an interval from those of its halves

See Section 15.

An interval `I₁ I₂` with entering wires `v`, leaving wires `v'` and wires `x` crossing the cut acts by
`(1_{u₁} ⊗ g)(f ⊗ 1_{u₂})` with `f : v u₁ → u₁ x` and `g : x u₂ → u₂ v'` (`wireOp_append`). Its value at the unit is a
sum over the window `R × R × idx(x)` of products of an entry of the left factor sliced at the window index
(`wireLeftOp`) and an entry of the right factor read at it (`atUnit_wire_split`): the matrix of the interval at a
pair of boundary indices is a contraction of the matrices of its halves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The entries of a composite through wires crossing a cut** (Section 15): for opened maps `f : v u₁ → u₁ x` and
`g : x u₂ → u₂ v'`, the entry of `(1_{u₁} ⊗ g)(f ⊗ 1_{u₂})` at `(r, (a, b)), (r₁, (j, b₁))` is
`∑_{m ∈ R × R × idx(x)} (L_m f)((r, a), (r₁, j)) · ĝ((m₁, b), (m₂, (m₃, b₁)))`. -/
theorem atUnit_wire_split {v u₁ x u₂ v' : List (Fin R.letters)} (f : R.OMap (v ++ u₁) (u₁ ++ x))
    (g : R.OMap (x ++ u₂) (u₂ ++ v')) (r : R.Reg) (a : WordIdx R.letterDim u₁) (b : WordIdx R.letterDim (u₂ ++ v'))
    (r₁ : R.Reg) (j : WordIdx R.letterDim (v ++ u₁)) (b₁ : WordIdx R.letterDim u₂) :
    atUnit (R.regAlgebra laws) (ocomp laws (otensor laws (oid laws u₁) g)
        (ocast R rfl (List.append_assoc u₁ x u₂) (otensor laws f (oid laws u₂))))
        (r, (appendEquiv R.letterDim u₁ (u₂ ++ v')).symm (a, b))
        (r₁, (appendEquiv R.letterDim (v ++ u₁) u₂).symm (j, b₁)) =
      ∑ m : R.Reg × R.Reg × WordIdx R.letterDim x,
        (wireLeftOp laws u₁ x m * atUnit (R.regAlgebra laws) f) (r, a) (r₁, j) *
          atUnit (R.regAlgebra laws) g (m.1, b) (m.2.1, (appendEquiv R.letterDim x u₂).symm (m.2.2, b₁)) := by
  have e1 : atUnit (R.regAlgebra laws) (ocomp laws (otensor laws (oid laws u₁) g)
        (ocast R rfl (List.append_assoc u₁ x u₂) (otensor laws f (oid laws u₂)))) =
      atUnit (R.regAlgebra laws) (otensor laws (oid laws u₁) g) *
        atUnit (R.regAlgebra laws) (ocast R rfl (List.append_assoc u₁ x u₂) (otensor laws f (oid laws u₂))) :=
    atUnit_compNode _ _ _
  rw [e1, atUnit_ocast_right, Matrix.mul_apply, Fintype.sum_prod_type]
  -- the middle sum over `R × idx(u₁ (x u₂))`, reindexed by `(r₀, (a₀, (w, b₀)))`
  have hL : ∀ r₀ : R.Reg, (∑ k : WordIdx R.letterDim (u₁ ++ (x ++ u₂)),
      atUnit (R.regAlgebra laws) (otensor laws (oid laws u₁) g)
          (r, (appendEquiv R.letterDim u₁ (u₂ ++ v')).symm (a, b)) (r₀, k) *
        (atUnit (R.regAlgebra laws) (otensor laws f (oid laws u₂))).submatrix
          (fun (k : R.Reg × WordIdx R.letterDim (u₁ ++ (x ++ u₂))) =>
            (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc u₁ x u₂).symm) k.2)) id
          (r₀, k) (r₁, (appendEquiv R.letterDim (v ++ u₁) u₂).symm (j, b₁))) =
      ∑ a₀, ∑ w, ∑ y₁, ∑ s, ∑ s₂,
        (wordPassage (R.refPassage laws) u₁).cinv (r, a) (y₁, s₂) *
          atUnit (R.regAlgebra laws) g (s₂, b) (s, (appendEquiv R.letterDim x u₂).symm (w, b₁)) *
          (wordPassage (R.refPassage laws) u₁).c (y₁, s) (r₀, a₀) *
          atUnit (R.regAlgebra laws) f (r₀, (appendEquiv R.letterDim u₁ x).symm (a₀, w)) (r₁, j) := by
    intro r₀
    rw [← (appendEquiv R.letterDim u₁ (x ++ u₂)).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a₀ _
    rw [← (appendEquiv R.letterDim x u₂).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_eq_single b₁]
    · rw [atUnit_otensor]
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, tensorConj,
        Matrix.of_apply, atUnit_oid_one, Matrix.one_mul, Equiv.apply_symm_apply, appendEquiv_cast_assoc_split,
        atUnit_otensor_oid, ite_true, mul_one, Finset.sum_mul]
    · intro b₀ _ hb
      simp only [Matrix.submatrix_apply, id, appendEquiv_cast_assoc_split, atUnit_otensor_oid,
        Equiv.apply_symm_apply, hb, ite_false, mul_zero]
    · simp
  rw [Finset.sum_congr rfl fun r₀ _ => hL r₀]
  -- the right side
  have hR : ∀ m : R.Reg × R.Reg × WordIdx R.letterDim x,
      (wireLeftOp laws u₁ x m * atUnit (R.regAlgebra laws) f) (r, a) (r₁, j) *
          atUnit (R.regAlgebra laws) g (m.1, b) (m.2.1, (appendEquiv R.letterDim x u₂).symm (m.2.2, b₁)) =
        ∑ r₀, ∑ a₀, ∑ y₁, (wordPassage (R.refPassage laws) u₁).cinv (r, a) (y₁, m.1) *
          atUnit (R.regAlgebra laws) g (m.1, b) (m.2.1, (appendEquiv R.letterDim x u₂).symm (m.2.2, b₁)) *
          (wordPassage (R.refPassage laws) u₁).c (y₁, m.2.1) (r₀, a₀) *
          atUnit (R.regAlgebra laws) f (r₀, (appendEquiv R.letterDim u₁ x).symm (a₀, m.2.2)) (r₁, j) := by
    intro m
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r₀ _
    rw [← (appendEquiv R.letterDim u₁ x).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a₀ _
    rw [Finset.sum_eq_single m.2.2 (fun w _ hw => by simp [wireLeftOp, hw]) (by simp)]
    simp only [wireLeftOp, Matrix.of_apply, Equiv.apply_symm_apply, ite_true, mul_one, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro y₁ _
    ring
  rw [Finset.sum_congr rfl fun m _ => hR m]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun v => ((v.2.2.2.2.2, v.2.2.2.2.1, v.2.2.1), (v.1, (v.2.1, v.2.2.2.1)))
      invFun := fun u => (u.2.1, (u.2.2.1, (u.1.2.2, (u.2.2.2, (u.1.2.1, u.1.1)))))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
