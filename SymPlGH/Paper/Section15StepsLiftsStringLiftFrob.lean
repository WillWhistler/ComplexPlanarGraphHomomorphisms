module

public import SymPlGH.Paper.Section15StepsLiftsStringLiftHost

/-!
# Section 15.11, Lemma 15.43(iv): the Frobenius laws of the insertion and the contraction through `T⁺`

* `kappa_zig`: `∑ c(a, b) (l(e_a) ⊗ M) κ κ^* (l(e_b) Q ⊗ M) = ev^* ev`, the cup and the cap through the balance;
* `strIns_frob`, `strCon_frob`, `strIns_coassoc`: three fields of `StrLiftLaws`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


section PadX

variable {Z Gh Gm : Type} [Fintype Z] [DecidableEq Z] [Fintype Gh] [DecidableEq Gh] [Fintype Gm] [DecidableEq Gm]

/-- A map of the last two factors of `(Z ⊗ H) ⊗ M`. -/
def padX (X : Matrix (Gh × Gm) (Gh × Gm) ℂ) : Matrix ((Z × Gh) × Gm) ((Z × Gh) × Gm) ℂ :=
  ((1 : Matrix Z Z ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Z Gh Gm) (Equiv.prodAssoc Z Gh Gm)

theorem padX_mul (A B : Matrix (Gh × Gm) (Gh × Gm) ℂ) : padX (Z := Z) A * padX B = padX (A * B) := by
  rw [padX, padX, padX, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem padX_comm (X : Matrix (Gh × Gm) (Gh × Gm) ℂ) (A : Matrix Z Z ℂ) :
    padX X * ((A ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      ((A ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * padX X := by
  ext ⟨⟨z, h⟩, m⟩ ⟨⟨z', h'⟩, m'⟩
  simp only [padX, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact mul_comm _ _

theorem padX_kron (L : Matrix Gh Gh ℂ) :
    padX (Z := Z) (L ⊗ₖ (1 : Matrix Gm Gm ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ L) ⊗ₖ (1 : Matrix Gm Gm ℂ) := by
  ext ⟨⟨z, h⟩, m⟩ ⟨⟨z', h'⟩, m'⟩
  simp only [padX, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, mul_assoc]

theorem padX_one_kron (Lm : Matrix Gm Gm ℂ) :
    padX (Z := Z) ((1 : Matrix Gh Gh ℂ) ⊗ₖ Lm) = (1 : Matrix (Z × Gh) (Z × Gh) ℂ) ⊗ₖ Lm := by
  ext ⟨⟨z, h⟩, m⟩ ⟨⟨z', h'⟩, m'⟩
  simp only [padX, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

theorem padX_sum {ι : Type} [Fintype ι] (X : ι → Matrix (Gh × Gm) (Gh × Gm) ℂ) :
    padX (Z := Z) (∑ k, X k) = ∑ k, padX (X k) := by
  ext i j
  simp only [padX, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem padX_smul (a : ℂ) (X : Matrix (Gh × Gm) (Gh × Gm) ℂ) : padX (Z := Z) (a • X) = a • padX X := by
  ext i j
  simp only [padX, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem kapInsW_mul_adj (κ₀ : Gh × Gm → ℂ) :
    kapInsW (Z := Z) κ₀ * (kapInsW (Z := Z) κ₀)ᴴ = padX (Matrix.vecMulVec κ₀ (star κ₀)) := by
  ext ⟨⟨z, h⟩, m⟩ ⟨⟨z', h'⟩, m'⟩
  simp only [kapInsW, padX, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  split_ifs <;> simp_all


end PadX

section PadXL

variable {Gh Gm V H' : Type} [Fintype Gh] [DecidableEq Gh] [Fintype Gm] [DecidableEq Gm] [Fintype V] [DecidableEq V]
  [Fintype H'] [DecidableEq H']

/-- The reordering `H ⊗ ((M ⊗ V) ⊗ H') ≃ (H ⊗ M) ⊗ (V ⊗ H')`. -/
def padLEquiv (Gh Gm V H' : Type) : Gh × ((Gm × V) × H') ≃ (Gh × Gm) × (V × H') where
  toFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  invFun q := (q.1.1, ((q.1.2, q.2.1), q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A map of the first two factors of `H ⊗ ((M ⊗ V) ⊗ H')`. -/
def padXL (X : Matrix (Gh × Gm) (Gh × Gm) ℂ) : Matrix (Gh × ((Gm × V) × H')) (Gh × ((Gm × V) × H')) ℂ :=
  (X ⊗ₖ (1 : Matrix (V × H') (V × H') ℂ)).submatrix (padLEquiv Gh Gm V H') (padLEquiv Gh Gm V H')

theorem padXL_mul (A B : Matrix (Gh × Gm) (Gh × Gm) ℂ) :
    padXL (V := V) (H' := H') A * padXL B = padXL (A * B) := by
  rw [padXL, padXL, padXL, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem padXL_one_eq (A : Matrix (V × H') (V × H') ℂ) :
    (1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc Gm V H') (Equiv.prodAssoc Gm V H') =
      ((1 : Matrix (Gh × Gm) (Gh × Gm) ℂ) ⊗ₖ A).submatrix (padLEquiv Gh Gm V H') (padLEquiv Gh Gm V H') := by
  ext ⟨h, ⟨m, v⟩, h'⟩ ⟨h₂, ⟨m₂, v₂⟩, h₂'⟩
  simp only [padLEquiv, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.coe_fn_mk, Equiv.prodAssoc_apply,
    Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem padXL_comm (X : Matrix (Gh × Gm) (Gh × Gm) ℂ) (A : Matrix (V × H') (V × H') ℂ) :
    padXL X * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc Gm V H')
      (Equiv.prodAssoc Gm V H')) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ A).submatrix
        (Equiv.prodAssoc Gm V H') (Equiv.prodAssoc Gm V H')) * padXL X := by
  rw [padXL, padXL_one_eq, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

theorem padXL_kron (L : Matrix Gm Gm ℂ) :
    padXL (V := V) (H' := H') ((1 : Matrix Gh Gh ℂ) ⊗ₖ L) =
      (1 : Matrix Gh Gh ℂ) ⊗ₖ ((L ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix H' H' ℂ)) := by
  ext ⟨h, ⟨m, v⟩, h'⟩ ⟨h₂, ⟨m₂, v₂⟩, h₂'⟩
  simp only [padXL, padLEquiv, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.one_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

theorem padXL_sum {ι : Type} [Fintype ι] (X : ι → Matrix (Gh × Gm) (Gh × Gm) ℂ) :
    padXL (V := V) (H' := H') (∑ k, X k) = ∑ k, padXL (X k) := by
  ext i j
  simp only [padXL, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem padXL_smul (a : ℂ) (X : Matrix (Gh × Gm) (Gh × Gm) ℂ) :
    padXL (V := V) (H' := H') (a • X) = a • padXL X := by
  ext i j
  simp only [padXL, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem kapInsL_mul_adj (κ₀ : Gh × Gm → ℂ) :
    kapInsL (V := V) (H' := H') κ₀ * (kapInsL (V := V) (H' := H') κ₀)ᴴ = padXL (Matrix.vecMulVec κ₀ (star κ₀)) := by
  ext ⟨h, ⟨m, v⟩, h'⟩ ⟨h₂, ⟨m₂, v₂⟩, h₂'⟩
  simp only [kapInsL, padXL, padLEquiv, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.vecMulVec_apply,
    Pi.star_apply, apply_ite star, star_zero, ite_and, ite_mul, mul_ite, zero_mul, mul_zero, Fintype.sum_prod_type,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq]
  split_ifs <;> simp_all

end PadXL

section Reassoc

variable {Tp E₀ W V Gm A Gh : Type} [Fintype Tp] [DecidableEq Tp] [Fintype E₀] [DecidableEq E₀] [Fintype W]
  [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype Gm] [DecidableEq Gm] [Fintype A] [DecidableEq A]
  [Fintype Gh] [DecidableEq Gh]

theorem act_ins_reassoc (ρ : Matrix Tp (Tp × E₀) ℂ) (J : Matrix Tp W ℂ) (eh : Matrix E₀ V ℂ)
    (k : Matrix (V × Gm) Gm ℂ) :
    (ρ ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Tp E₀ Gm).symm *
        (J ⊗ₖ ((eh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * k)) =
      ((ρ * (J ⊗ₖ eh)) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc W V Gm).symm *
        ((1 : Matrix W W ℂ) ⊗ₖ k) := by
  ext ⟨t, m⟩ ⟨w, m'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2, x.1, x.2.1)
      invFun := fun x => (x.2.1, x.2.2, x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

theorem cap_one_reassoc (β : Matrix Gh (Gh × E₀) ℂ) (eh : Matrix E₀ V ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ β).submatrix id (Equiv.prodAssoc A Gh E₀) * ((1 : Matrix (A × Gh) (A × Gh) ℂ) ⊗ₖ eh) =
      ((1 : Matrix A A ℂ) ⊗ₖ (β * ((1 : Matrix Gh Gh ℂ) ⊗ₖ eh))).submatrix id (Equiv.prodAssoc A Gh V) := by
  ext a ⟨⟨a', h⟩, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum, Prod.mk.injEq, ite_and]

theorem cap_ins_padX (J : Matrix Tp (A × Gh) ℂ) (X : Matrix Gh (Gh × V) ℂ) (k : Matrix (V × Gm) Gm ℂ) :
    ((J * ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix id (Equiv.prodAssoc A Gh V)) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id
        (Equiv.prodAssoc (A × Gh) V Gm).symm * ((1 : Matrix (A × Gh) (A × Gh) ℂ) ⊗ₖ k) =
      (J ⊗ₖ (1 : Matrix Gm Gm ℂ)) * padX (Z := A) ((X ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id
        (Equiv.prodAssoc Gh V Gm).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ k)) := by
  ext ⟨t, m⟩ ⟨⟨a, h⟩, m'⟩
  simp only [padX, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun x => by
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring)

theorem act_ins_cutR (ρ : Matrix Tp (Tp × E₀) ℂ) (X : Matrix Tp Tp ℂ) (ι : Matrix (E₀ × Gm) Gm ℂ) :
    (ρ ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Tp E₀ Gm).symm * ((1 : Matrix Tp Tp ℂ) ⊗ₖ ι) *
        (X ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      ((ρ * (X ⊗ₖ (1 : Matrix E₀ E₀ ℂ))) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Tp E₀ Gm).symm *
        ((1 : Matrix Tp Tp ℂ) ⊗ₖ ι) := by
  ext ⟨t, m⟩ ⟨t', m'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun x => by
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring)

theorem act_ins_cutE (ρ : Matrix Tp (Tp × E₀) ℂ) (Y : Matrix E₀ E₀ ℂ) (ι : Matrix (E₀ × Gm) Gm ℂ) :
    (ρ ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Tp E₀ Gm).symm *
        ((1 : Matrix Tp Tp ℂ) ⊗ₖ ((Y ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ι)) =
      ((ρ * ((1 : Matrix Tp Tp ℂ) ⊗ₖ Y)) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Tp E₀ Gm).symm *
        ((1 : Matrix Tp Tp ℂ) ⊗ₖ ι) := by
  ext ⟨t, m⟩ ⟨t', m'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun x => by
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring)

theorem cap_beside_pad (β : Matrix Gh (Gh × E₀) ℂ) (J : Matrix Tp W ℂ) :
    (β ⊗ₖ (1 : Matrix Tp Tp ℂ)).submatrix id (Equiv.prodAssoc Gh E₀ Tp).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix E₀ E₀ ℂ) ⊗ₖ J)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) * (β ⊗ₖ (1 : Matrix W W ℂ)).submatrix id (Equiv.prodAssoc Gh E₀ W).symm := by
  ext ⟨h, t⟩ ⟨h', e, w⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact mul_comm _ _

theorem cap_ins_padXL {U H' : Type} [Fintype U] [DecidableEq U] [Fintype H'] [DecidableEq H'] (β : Matrix Gh (Gh × E₀) ℂ)
    (ι : Matrix (E₀ × Gm) Gm ℂ) :
    (β ⊗ₖ (1 : Matrix ((Gm × U) × H') ((Gm × U) × H') ℂ)).submatrix id (Equiv.prodAssoc Gh E₀ ((Gm × U) × H')).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((ι ⊗ₖ (1 : Matrix U U ℂ)) ⊗ₖ (1 : Matrix H' H' ℂ)).submatrix
          (padInsEquiv E₀ Gm U H').symm id) =
      padXL (V := U) (H' := H') ((β ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh E₀ Gm).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ι)) := by
  ext ⟨h, ⟨m, u⟩, h'⟩ ⟨h₂, ⟨m₂, u₂⟩, h₂'⟩
  simp only [padXL, padLEquiv, padInsEquiv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum, Prod.mk.injEq, ite_and]

end Reassoc

section InsMap

variable {E₀ Gm U Hh Tp : Type} [Fintype E₀] [DecidableEq E₀] [Fintype Gm] [DecidableEq Gm] [Fintype U] [DecidableEq U]
  [Fintype Hh] [DecidableEq Hh] [Fintype Tp] [DecidableEq Tp]

/-- `ι ⊗ U ⊗ H : M ⊗ U ⊗ H → E ⊗ (M ⊗ U ⊗ H)`. -/
def insMap (ι : Matrix (E₀ × Gm) Gm ℂ) : Matrix (E₀ × ((Gm × U) × Hh)) ((Gm × U) × Hh) ℂ :=
  ((ι ⊗ₖ (1 : Matrix U U ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (padInsEquiv E₀ Gm U Hh).symm id

theorem insMap_kron (ι : Matrix (E₀ × Gm) Gm ℂ) (A : Matrix Gm Gm ℂ) (B : Matrix U U ℂ) (C : Matrix Hh Hh ℂ) :
    insMap (U := U) (Hh := Hh) ι * ((A ⊗ₖ B) ⊗ₖ C) =
      ((1 : Matrix E₀ E₀ ℂ) ⊗ₖ (((1 : Matrix Gm Gm ℂ) ⊗ₖ B) ⊗ₖ C)) * insMap (ι * A) := by
  ext ⟨e, ⟨m, u⟩, h⟩ ⟨⟨m', u'⟩, h'⟩
  simp only [insMap, padInsEquiv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.coe_fn_symm_mk, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem insMap_comm (ι : Matrix (E₀ × Gm) Gm ℂ) (X : Matrix (U × Hh) (U × Hh) ℂ) :
    insMap (U := U) (Hh := Hh) ι * ((1 : Matrix Gm Gm ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Gm U Hh)
        (Equiv.prodAssoc Gm U Hh) =
      ((1 : Matrix E₀ E₀ ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Gm U Hh)
        (Equiv.prodAssoc Gm U Hh)) * insMap ι := by
  ext ⟨e, ⟨m, u⟩, h⟩ ⟨⟨m', u'⟩, h'⟩
  simp only [insMap, padInsEquiv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.coe_fn_symm_mk, Equiv.prodAssoc_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  exact mul_comm _ _

theorem insMap_left (ι : Matrix (E₀ × Gm) Gm ℂ) (R : Matrix Gm Gm ℂ) :
    insMap (U := U) (Hh := Hh) (((1 : Matrix E₀ E₀ ℂ) ⊗ₖ R) * ι) =
      ((1 : Matrix E₀ E₀ ℂ) ⊗ₖ ((R ⊗ₖ (1 : Matrix U U ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ))) * insMap ι := by
  ext ⟨e, ⟨m, u⟩, h⟩ ⟨⟨m', u'⟩, h'⟩
  simp only [insMap, padInsEquiv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Equiv.coe_fn_symm_mk, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]

theorem insMap_coassoc_reassoc {Gh' : Type} [Fintype Gh'] [DecidableEq Gh'] (ι : Matrix (E₀ × Gm) Gm ℂ)
    (J : Matrix Tp ((Gm × U) × Gh') ℂ) (κ₀ : Gh' × Gm → ℂ) :
    ((((1 : Matrix E₀ E₀ ℂ) ⊗ₖ J) * insMap (U := U) (Hh := Gh') ι) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        kapInsW (Z := Gm × U) κ₀ =
      ((1 : Matrix E₀ E₀ ℂ) ⊗ₖ ((J ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapInsW (Z := Gm × U) κ₀)).submatrix
          (Equiv.prodAssoc E₀ Tp Gm) id * (ι ⊗ₖ (1 : Matrix U U ℂ)).submatrix (Equiv.prodAssoc E₀ Gm U).symm id := by
  ext ⟨⟨e, t⟩, m⟩ ⟨m', u'⟩
  simp only [insMap, padInsEquiv, kapInsW, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.submatrix_apply, id, Equiv.coe_fn_symm_mk, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Matrix.of_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum, Prod.mk.injEq, ite_and]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end InsMap

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "κ" => legKappa M sort pc
local notation "lcap" => legCap (shoreKindCharts M) sort pc

/-- `∑_b c(a, b) 𝟙^* l(e_b) = e_a^*`. -/
theorem coUnit_unitRow_listLeft (a w : Gs) :
    ∑ b, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) (a, b) * ∑ z, listLeft (shoreFamily M) sort (Pi.single b 1) z w = (Pi.single a (1 : ℂ) : Gs → ℂ) w := by
  simp only [listLeft, leftMulM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [coUnit_central_right, ← star_sum, (shoreFamily M).frame_mul_unit sort]
  by_cases h : w = a <;> simp [h]

theorem star_legKappa (r : Gh × Gm) : star (κ r) = ∑ g, lcap g r := by
  simp only [legKappa, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one,
    star_sum, star_star]

/-- **The cup and the cap through the balance**: `∑ c(a, b) (l(e_a) ⊗ M) κ κ^* (l(e_b) Q ⊗ M) = ev^* ev`. -/
theorem kappa_zig (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p • ((lH (Pi.single p.1 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * Matrix.vecMulVec κ (star κ) *
      ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ))) = lcapᴴ * lcap := by
  have hQ1 : lcap * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = lcap := by
    conv_lhs => rw [← legCap_cut M sort pc hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, legCap_cut M sort pc hQi hPi]
  have KL : ∀ (a : Gs) (s : Gh × Gm), ∑ k, (lH (Pi.single a 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) s k * κ k =
      ∑ x, star (lcap x s) * (Pi.single a (1 : ℂ) : Gs → ℂ) x := by
    intro a s
    have := congrFun (kappa_left (M := M) (sort := sort) (pc := pc) (Pi.single a 1)) s
    simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using this
  have KR : ∀ (b : Gs) (r' : Gh × Gm), ∑ k, star (κ k) * ((lH (Pi.single b 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) k r' =
      ∑ w, (∑ z, listLeft (shoreFamily M) sort (Pi.single b 1) z w) * lcap w r' := by
    intro b r'
    have e : lcap * ((lH (Pi.single b 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
        listLeft (shoreFamily M) sort (Pi.single b 1) * lcap := by
      rw [show (lH (Pi.single b 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
          (lH (Pi.single b 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], ← Matrix.mul_assoc, legCap_left M sort pc,
        Matrix.mul_assoc, hQ1]
    simp only [star_legKappa, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e'' : ∀ g, ∑ k, lcap g k * ((lH (Pi.single b 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) k r' =
        ∑ w, listLeft (shoreFamily M) sort (Pi.single b 1) g w * lcap w r' := by
      intro g
      have := congrFun (congrFun e g) r'
      simpa only [Matrix.mul_apply] using this
    simp only [e'']
    rw [Finset.sum_comm]
  ext r r'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply, Pi.star_apply]
  have e1 : ∀ p : Gs × Gs, ∑ k', (∑ k, (lH (Pi.single p.1 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) r k * (κ k * star (κ k'))) *
      ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) k' r' =
      (∑ k, (lH (Pi.single p.1 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) r k * κ k) *
        ∑ k', star (κ k') * ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) k' r' := by
    intro p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [e1, KL, KR, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, ← mul_assoc]
  have e2 : ∀ a w, ∑ b, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) (a, b) * star (lcap a r) * (∑ z, listLeft (shoreFamily M) sort (Pi.single b 1) z w) =
      star (lcap a r) * (Pi.single a (1 : ℂ) : Gs → ℂ) w := by
    intro a w
    rw [← coUnit_unitRow_listLeft a w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e2, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]


theorem strJ_bal_MU (T : List Bool) :
    (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *
      (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (Y := strType q T) (shoreFamily M) sort) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T := by
  have hB : strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (Y := strType q T) (shoreFamily M) sort) = strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl :=
    strConcat_mul_balance (K := shoreKindCharts M) (sort := sort) [true] T
  unfold padConc
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hB, Matrix.one_mul]

theorem strJ_P (hPi : Pm * Pm = Pm) (T : List Bool) :
    (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *
      ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T := by
  rw [returning_padConc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hPi,
    Matrix.mul_one, Matrix.mul_one]

theorem strJ_gram (hp : (shoreFamily M).frameProd sort pc pc = pc) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ *
      (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) =
      (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (Y := strType q T) (shoreFamily M) sort) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
        lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh) := by
  rw [conjTranspose_mul, hET, Matrix.mul_assoc, ← Matrix.mul_assoc (returning (shoreKindCharts M) sort pc (padded T)),
    returning_idem (shoreKindCharts M) sort pc (padded T) hp, returning_padConc, ← Matrix.mul_assoc,
    padConc_gram (shoreKindCharts M) sort T]

/-- **The padding absorbs the balance around a map of `H ⊗ M`**:
`(J ⊗ M)(MU ⊗ X)(J^* J ⊗ M) = (J ⊗ M)(MU ⊗ ∑ c(a, b) (l(e_a) ⊗ M) X (l(e_b) Q ⊗ M))`. -/
theorem strJ_absorb (hp : (shoreFamily M).frameProd sort pc pc = pc) (hPi : Pm * Pm = Pm) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T))
    (X : Matrix (Gh × Gm) (Gh × Gm) ℂ) :
    ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
      padX (Z := Gm × (Gs × strType q T)) X *
      (((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ *
        (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)) ⊗ₖ
          (1 : Matrix Gm Gm ℂ)) =
    ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
      padX (∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        ((lH (Pi.single p.1 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * X * ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)))) := by
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  set rU := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) with hrU
  have hJb := strJ_bal_MU (M := M) (pc := pc) T
  have hJP := strJ_P (M := M) hPi T
  have hJU : ∀ η, J * (((1 : Matrix Gm Gm ℂ) ⊗ₖ rU η) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) := fun η => by
    rw [hJ, Matrix.mul_assoc, padConc_bal_UH, ← Matrix.mul_assoc]
  have term : ∀ p : Gs × Gs, (J ⊗ₖ (1 : Matrix Gm Gm ℂ)) * padX (Z := Gm × (Gs × strType q T)) X *
      (((((1 : Matrix Gm Gm ℂ) ⊗ₖ rU (Pi.single p.1 1)) ⊗ₖ lH (Pi.single p.2 1)) *
        ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (J ⊗ₖ (1 : Matrix Gm Gm ℂ)) * padX ((lH (Pi.single p.1 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * X *
        ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ))) := by
    intro p
    have hsplit : ((((1 : Matrix Gm Gm ℂ) ⊗ₖ rU (Pi.single p.1 1)) ⊗ₖ lH (Pi.single p.2 1)) *
        ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh)) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        (((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ
          (1 : Matrix Gm Gm ℂ)) * ((((1 : Matrix Gm Gm ℂ) ⊗ₖ rU (Pi.single p.1 1)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ
          (1 : Matrix Gm Gm ℂ)) * padX (Z := Gm × (Gs × strType q T))
            ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [padX_kron]
      simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hsplit, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (J ⊗ₖ (1 : Matrix Gm Gm ℂ)), padX_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJP, Matrix.mul_assoc (J ⊗ₖ (1 : Matrix Gm Gm ℂ)),
      padX_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJU,
      show (J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH (Pi.single p.1 1))) ⊗ₖ
          (1 : Matrix Gm Gm ℂ) = (J ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
            padX (Z := Gm × (Gs × strType q T)) (lH (Pi.single p.1 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [padX_kron, ← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc, Matrix.mul_assoc, padX_mul, padX_mul, Matrix.mul_assoc]
  rw [strJ_gram hp T hET,
    show ((balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (Y := strType q T) (shoreFamily M) sort) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh)) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      ((balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (Y := strType q T) (shoreFamily M) sort) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
      ((((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc],
    ← Matrix.mul_assoc, Matrix.mul_assoc (J ⊗ₖ (1 : Matrix Gm Gm ℂ)), padX_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJb, one_kron_balance_assoc_str, Matrix.sum_mul, kron_sum_factor_left,
    Matrix.mul_sum, padX_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_kronecker, Matrix.mul_smul, term, padX_smul, Matrix.mul_smul]

local notation "aN" => normCapN M sort pc c
local notation "rtci" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))

theorem capConN_mulVec_prod (v : Gh → ℂ) (x : Gm → ℂ) (y : Gh → ℂ) :
    capConN M sort pc c *ᵥ (fun p => v p.1 * (x p.2.1 * y p.2.2)) =
      lH (fun g => (aN *ᵥ fun r => v r.1 * x r.2) (nilPt M sort g)) *ᵥ y := by
  rw [← capCon_absorb M sort pc c, ← Matrix.mulVec_mulVec, one_kron_conc_mulVec, capCon_mulVec]

/-- **The cap after the insertion of the cup**: `(Φ ⊗ M)(H ⊗ M ⊗ κ) = c^{-1/2} ev^* ev`, `Φ` the contraction
of `H ⊗ M ⊗ H`. -/
theorem capConN_kapIns :
    (capConN M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh (Gm × Gh) Gm).symm *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ kapIns κ) = rtci • (lcapᴴ * lcap) := by
  refine matrix_ext_prod2 fun y x => ?_
  set lam : Gs → ℂ := fun g => (aN *ᵥ fun r => y r.1 * x r.2) (nilPt M sort g) with hlam
  have hk : kapIns κ *ᵥ x = fun q => x q.1.1 * κ (q.1.2, q.2) := by
    funext q
    simp only [kapIns, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  have hR : (rtci • (lcapᴴ * lcap)) *ᵥ (fun p => y p.1 * x p.2) = lcapᴴ *ᵥ lam := by
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, hlam, normCapN_nil]
  rw [hR, ← kappa_left, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, Matrix.one_mulVec, hk,
    Matrix.submatrix_mulVec_equiv, Function.comp_id]
  funext ⟨h₀, m₀⟩
  rw [kron_one_mulVec_apply, kron_one_mulVec_apply]
  have hv : (fun p : Gh × (Gm × Gh) => ((fun p' : Gh × ((Gm × Gh) × Gm) => y p'.1 * (x p'.2.1.1 * κ (p'.2.1.2, p'.2.2))) ∘
      (Equiv.prodAssoc Gh (Gm × Gh) Gm).symm.symm) (p, m₀)) =
      fun p => y p.1 * (x p.2.1 * (fun h₁ : Gh => κ (h₁, m₀)) p.2.2) := by
    funext p
    rfl
  rw [hv]
  exact congrFun (capConN_mulVec_prod y x (fun h₁ => κ (h₁, m₀))) h₀

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "ιN" => cupIns M sort pc c
local notation "βN" => capCon M sort pc c

/-- **The Frobenius law of the insertion through `T⁺`**: `ι_T ι_T^* (E_T ⊗ M) = (ρ_T ⊗ M)(T⁺ ⊗ ι)`. -/
theorem strIns_frob (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (h : lcap * lcapᴴ = (c : ℂ) • 1)
    (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    strIns M sort pc c T * (strIns M sort pc c T)ᴴ *
        (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (strRho M sort pc c T ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc _ Eh Gm).symm *
        ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ ιN) := by
  set ET := returning (shoreKindCharts M) sort pc (padded T) with hETd
  set J := ET * padConc (shoreKindCharts M) sort T with hJ
  have hEE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) hp
  have hEE0 : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hJJ : J * Jᴴ = ET := strJ_coiso hp T hET
  have hEJ : ET * J = J := by rw [hJ, ← Matrix.mul_assoc, hEE]
  have hJE : Jᴴ * ET = Jᴴ := by
    have := congrArg conjTranspose hEJ
    rwa [conjTranspose_mul, hET] at this
  have hJJJ : Jᴴ * J * Jᴴ = Jᴴ := by rw [Matrix.mul_assoc, hJJ, hJE]
  have hreal : star rtci = rtci := by rw [Complex.star_def, Complex.conj_ofReal]
  have hP1 : lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = lcap := by
    conv_lhs => rw [← legCap_cut M sort pc hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, legCap_cut M sort pc hQi hPi]
  set L := lcapᴴ * lcap with hL
  -- the left side
  have hLHS : strIns M sort pc c T * (strIns M sort pc c T)ᴴ * (ET ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (rtci * rtci) • ((J ⊗ₖ (1 : Matrix Gm Gm ℂ)) * padX (Z := Gm × (Gs × strType q T)) L *
        (Jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ))) := by
    have hk := kapInsW_mul_adj (Z := Gm × (Gs × strType q T)) κ
    have hab := strJ_absorb (M := M) hp hPi T hET (Matrix.vecMulVec κ (star κ))
    rw [← hJ] at hab
    rw [kappa_zig hQi hPi] at hab
    rw [strIns, ← hJ, conjTranspose_mul, conjTranspose_smul, conjTranspose_kronecker, conjTranspose_one, hreal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (Jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) (ET ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hJE, Matrix.mul_assoc (J ⊗ₖ (1 : Matrix Gm Gm ℂ)) (kapInsW κ), hk, ← hJJJ,
      show (Jᴴ * J * Jᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ) = ((Jᴴ * J) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, hab, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJJJ]
  -- the right side, on the cut of `M`
  have hcutP : (strRho M sort pc c T ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc _ Eh Gm).symm *
      ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ ιN) =
      rtci • ((strRho M sort pc c T ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc _ Eh Gm).symm *
        ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ
          ((((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns κ) * Pm))) := by
    have hρE : strRho M sort pc c T * ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ E) =
        strRho M sort pc c T := by
      conv_lhs => rw [← strRho_cut (c := c) hp T]
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hEE0, strRho_cut hp T]
    have hιP : ιN * Pm = rtci • ((((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns κ) * Pm) := by
      have hrr : rtci * ((Real.sqrt c : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 hc).ne', Complex.ofReal_one]
      rw [cupIns_kappa hc hQi hPi hPh, smul_smul, hrr, one_smul]
    conv_lhs => rw [← hρE]
    rw [← act_ins_cutE, cupIns_cut hQi hPi hQh hPh, hιP, Matrix.kronecker_smul, Matrix.mul_smul]
  -- the right side is fixed by `E_T` on its input
  have hρT : strRho M sort pc c T * (ET ⊗ₖ (1 : Matrix Eh Eh ℂ)) = strRho M sort pc c T := by
    conv_lhs => rw [← strRho_cut (c := c) hp T]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hEE, strRho_cut hp T]
  have hRE : (strRho M sort pc c T ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc _ Eh Gm).symm *
      ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ ιN) =
      (strRho M sort pc c T ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc _ Eh Gm).symm *
      ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ ιN) * (J ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        (Jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    rw [Matrix.mul_assoc _ (J ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJJ, act_ins_cutR,
      hρT]
  -- the contraction after the insertion of the cup
  have hβe : βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) = Qh * capConN M sort pc c := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh,
      show (1 : Matrix Gh Gh ℂ) ⊗ₖ (E * εE) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, capCon_cut hQi hPi, Matrix.mul_assoc, capCon_absorb]
  have hJQ : J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ Qh) = J := by
    rw [hJ, returning_padConc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQi]
  have hρJe : strRho M sort pc c T * (J ⊗ₖ (εEᴴ * E)ᴴ) =
      J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ capConN M sort pc c).submatrix id
        (Equiv.prodAssoc _ Gh (Gm × Gh)) := by
    have hpc := strRho_padConc (c := c) hQi hPi T
    rw [← hETd, ← hJ] at hpc
    rw [show J ⊗ₖ (εEᴴ * E)ᴴ = (J ⊗ₖ (1 : Matrix Eh Eh ℂ)) *
        ((1 : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ) ⊗ₖ (εEᴴ * E)ᴴ) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, hpc, Matrix.mul_assoc, cap_one_reassoc, hβe,
      show ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ (Qh * capConN M sort pc c)).submatrix
          id (Equiv.prodAssoc _ Gh (Gm × Gh)) =
        ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ Qh) *
          ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ capConN M sort pc c).submatrix id
            (Equiv.prodAssoc _ Gh (Gm × Gh)) by
        rw [← Matrix.submatrix_id_id ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ Qh),
          ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, ← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hJQ]
  have hRJ : (strRho M sort pc c T ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc _ Eh Gm).symm *
      ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ ιN) * (J ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (rtci * rtci) • ((J ⊗ₖ (1 : Matrix Gm Gm ℂ)) * padX (Z := Gm × (Gs × strType q T)) L) := by
    rw [hcutP, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show J ⊗ₖ ((((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns κ) * Pm) =
        (J ⊗ₖ (((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns κ)) *
          ((1 : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ) ⊗ₖ Pm) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, act_ins_reassoc, hρJe, cap_ins_padX, capConN_kapIns, Matrix.mul_assoc,
      ← padX_one_kron (Z := Gm × (Gs × strType q T)), padX_smul, Matrix.smul_mul, padX_mul, ← hL,
      show L * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = L by rw [hL, Matrix.mul_assoc, hP1], Matrix.mul_smul, smul_smul]
  rw [hLHS, hRE, hRJ, Matrix.smul_mul]

theorem kron_assoc_sub_back {A₁ A₂ A₃ : Type} [Fintype A₁] [Fintype A₂] [Fintype A₃] (X : Matrix A₁ A₁ ℂ)
    (Y : Matrix A₂ A₂ ℂ) (Z' : Matrix A₃ A₃ ℂ) :
    (X ⊗ₖ (Y ⊗ₖ Z')).submatrix (Equiv.prodAssoc A₁ A₂ A₃) (Equiv.prodAssoc A₁ A₂ A₃) = (X ⊗ₖ Y) ⊗ₖ Z' := by
  ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩
  simp [Matrix.kroneckerMap_apply, mul_assoc]

local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])

/-- `∑_a c(a, b) 𝟙^* r(e_a) = e_b^*`. -/
theorem coUnit_unitRow_listRight (b w : Gs) :
    ∑ a, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) (a, b) *
      ∑ z, listRight (shoreFamily M) sort (Pi.single a 1) z w = (Pi.single b (1 : ℂ) : Gs → ℂ) w := by
  simp only [listRight, rightMulM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [coUnit_central_left, ← star_sum, (shoreFamily M).frame_unit_mul sort]
  by_cases h : w = b <;> simp [h]

/-- **The cup and the cap through the balance, on the other side**:
`∑ c(a, b) (H ⊗ r(e_b)) κ κ^* (H ⊗ r(e_a) P) = ev^* ev`. -/
theorem kappa_zag (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      (((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single p.2 1)) * Matrix.vecMulVec κ (star κ) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm))) = lcapᴴ * lcap := by
  have hP1 : lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = lcap := by
    conv_lhs => rw [← legCap_cut M sort pc hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, legCap_cut M sort pc hQi hPi]
  have KL : ∀ (b : Gs) (s : Gh × Gm), ∑ k, ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single b 1)) s k * κ k =
      ∑ x, star (lcap x s) * (Pi.single b (1 : ℂ) : Gs → ℂ) x := by
    intro b s
    have := congrFun (kappa_right (M := M) (sort := sort) (pc := pc) (Pi.single b 1)) s
    simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using this
  have KR : ∀ (a : Gs) (r' : Gh × Gm), ∑ k, star (κ k) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single a 1) * Pm)) k r' =
      ∑ w, (∑ z, listRight (shoreFamily M) sort (Pi.single a 1) z w) * lcap w r' := by
    intro a r'
    have e : lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single a 1) * Pm)) =
        listRight (shoreFamily M) sort (Pi.single a 1) * lcap := by
      rw [show (1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single a 1) * Pm) =
          ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single a 1)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mul_assoc, legCap_right M sort pc,
        Matrix.mul_assoc, hP1]
    simp only [star_legKappa, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e'' : ∀ g, ∑ k, lcap g k * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single a 1) * Pm)) k r' =
        ∑ w, listRight (shoreFamily M) sort (Pi.single a 1) g w * lcap w r' := by
      intro g
      have := congrFun (congrFun e g) r'
      simpa only [Matrix.mul_apply] using this
    simp only [e'']
    rw [Finset.sum_comm]
  ext r r'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply, Pi.star_apply]
  have e1 : ∀ p : Gs × Gs, ∑ k', (∑ k, ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single p.2 1)) r k * (κ k * star (κ k'))) *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm)) k' r' =
      (∑ k, ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single p.2 1)) r k * κ k) *
        ∑ k', star (κ k') * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm)) k' r' := by
    intro p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [e1, KL, KR, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.mul_sum, ← mul_assoc]
  have e2 : ∀ b w, ∑ a, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) (a, b) *
      star (lcap b r) * (∑ z, listRight (shoreFamily M) sort (Pi.single a 1) z w) =
      star (lcap b r) * (Pi.single b (1 : ℂ) : Gs → ℂ) w := by
    intro b w
    rw [← coUnit_unitRow_listRight b w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [← Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e2, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem strJ_bal_UH (T : List Bool) :
    (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
        lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T := by
  have hA : strConcatTo (shoreKindCharts M) sort (true :: T) [false] (padded T) rfl *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (true :: T))) lH =
      strConcatTo (shoreKindCharts M) sort (true :: T) [false] (padded T) rfl :=
    strConcat_mul_balance (K := shoreKindCharts M) (sort := sort) (true :: T) [false]
  have hB : ∀ η, strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (true :: T)) η *
        strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl := fun η =>
    strConcat_adjRight (shoreKindCharts M) sort [true] T η
  have hmid : (strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
        lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (true :: T))) lH *
        (strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [one_kron_balance_assoc_str, Matrix.mul_sum, balanceWith, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, hB, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  unfold padConc
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hmid, ← Matrix.mul_assoc _ (balanceWith _ _ _), hA]

/-- **The padding absorbs the balance around a map of `H ⊗ M`, on the left**:
`(H ⊗ J) padXL(X) (H ⊗ J^* J) = (H ⊗ J) padXL(∑ c(a, b) (H ⊗ r(e_b)) X (H ⊗ r(e_a) P))`. -/
theorem strJL_absorb (hp : (shoreFamily M).frameProd sort pc pc = pc) (hPi : Pm * Pm = Pm) (hQi : Qh * Qh = Qh)
    (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T))
    (X : Matrix (Gh × Gm) (Gh × Gm) ℂ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)) *
      padXL (V := Gs × strType q T) (H' := Gh) X *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ *
        (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T))) =
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)) *
      padXL (∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single p.2 1)) * X * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm)))) := by
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  set lU := adjLeft (Y := strType q T) (shoreFamily M) sort with hlU
  set BUH := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) lH with hBUH
  have hJU := strJ_bal_UH (M := M) (pc := pc) T
  rw [← hJ, ← hBUH] at hJU
  have hJP := strJ_P (M := M) hPi T
  rw [← hJ] at hJP
  have hJQ : J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ Qh) = J := by
    rw [hJ, returning_padConc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQi]
  have hJM : ∀ η, J * (((1 : Matrix Gm Gm ℂ) ⊗ₖ lU η) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      J * ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := fun η => by
    rw [hJ, Matrix.mul_assoc, padConc_bal_MU, ← Matrix.mul_assoc]
  -- the pieces of `J^* J` beside `H`
  have hG := strJ_gram (M := M) hp T hET
  rw [← hJ, ← hBUH] at hG
  have hQ' : (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh =
      ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Qh)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [kron_assoc_sub_back, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have term : ∀ p : Gs × Gs, ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) * padXL (V := Gs × strType q T) (H' := Gh) X *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((rM (Pi.single p.1 1) ⊗ₖ lU (Pi.single p.2 1)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ BUH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh))) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) * padXL (((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single p.2 1)) * X *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm))) := by
    intro p
    set A := rM (Pi.single p.1 1) with hA
    set Bm := lU (Pi.single p.2 1) with hBm
    set KU := (1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Bm ⊗ₖ (1 : Matrix Gh Gh ℂ))).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) with hKU
    set KB := (1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ BUH).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) with hKB
    set KQ := (1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ
      Qh)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) with hKQ
    have hmid : (1 : Matrix Gh Gh ℂ) ⊗ₖ (((A ⊗ₖ Bm) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ BUH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh)) =
        padXL (V := Gs × strType q T) (H' := Gh) ((1 : Matrix Gh Gh ℂ) ⊗ₖ A) * KU * (KB *
          (padXL ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) * KQ)) := by
      have e1 : padXL (V := Gs × strType q T) (H' := Gh) ((1 : Matrix Gh Gh ℂ) ⊗ₖ A) * KU =
          (1 : Matrix Gh Gh ℂ) ⊗ₖ ((A ⊗ₖ Bm) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
        rw [hKU, padXL_kron, kron_assoc_sub_back]
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have e2 : padXL (V := Gs × strType q T) (H' := Gh) ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) * KQ =
          (1 : Matrix Gh Gh ℂ) ⊗ₖ ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh) := by
        rw [hKQ, padXL_kron, kron_assoc_sub_back]
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [e1, e2, hKB]
      simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hJKU : ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) * KU = ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) *
        padXL (V := Gs × strType q T) (H' := Gh) ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single p.2 1)) := by
      rw [hKU, kron_assoc_sub_back, padXL_kron, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        hJM]
    have hJKB : ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) * KB = (1 : Matrix Gh Gh ℂ) ⊗ₖ J := by
      rw [hKB, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJU]
    have hJKQ : ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) * KQ = (1 : Matrix Gh Gh ℂ) ⊗ₖ J := by
      rw [hKQ, kron_assoc_sub_back, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_kronecker_one, hJQ]
    have cU : ∀ Y : Matrix (Gh × Gm) (Gh × Gm) ℂ, padXL (V := Gs × strType q T) (H' := Gh) Y * KU = KU * padXL Y :=
      fun Y => by rw [hKU]; exact padXL_comm Y _
    have cB : ∀ Y : Matrix (Gh × Gm) (Gh × Gm) ℂ, padXL (V := Gs × strType q T) (H' := Gh) Y * KB = KB * padXL Y :=
      fun Y => by rw [hKB]; exact padXL_comm Y _
    have cQ : ∀ Y : Matrix (Gh × Gm) (Gh × Gm) ℂ, padXL (V := Gs × strType q T) (H' := Gh) Y * KQ = KQ * padXL Y :=
      fun Y => by rw [hKQ]; exact padXL_comm Y _
    have cU' : ∀ (Z : Matrix (Gh × (Gs × strType q (padded T))) (Gh × ((Gm × (Gs × strType q T)) × Gh)) ℂ)
        (Y : Matrix (Gh × Gm) (Gh × Gm) ℂ), Z * padXL (V := Gs × strType q T) (H' := Gh) Y * KU =
          Z * KU * padXL (V := Gs × strType q T) (H' := Gh) Y := fun Z Y => by
      rw [Matrix.mul_assoc Z (padXL Y) KU, cU, ← Matrix.mul_assoc]
    have cB' : ∀ (Z : Matrix (Gh × (Gs × strType q (padded T))) (Gh × ((Gm × (Gs × strType q T)) × Gh)) ℂ)
        (Y : Matrix (Gh × Gm) (Gh × Gm) ℂ), Z * padXL (V := Gs × strType q T) (H' := Gh) Y * KB =
          Z * KB * padXL (V := Gs × strType q T) (H' := Gh) Y := fun Z Y => by
      rw [Matrix.mul_assoc Z (padXL Y) KB, cB, ← Matrix.mul_assoc]
    have cQ' : ∀ (Z : Matrix (Gh × (Gs × strType q (padded T))) (Gh × ((Gm × (Gs × strType q T)) × Gh)) ℂ)
        (Y : Matrix (Gh × Gm) (Gh × Gm) ℂ), Z * padXL (V := Gs × strType q T) (H' := Gh) Y * KQ =
          Z * KQ * padXL (V := Gs × strType q T) (H' := Gh) Y := fun Z Y => by
      rw [Matrix.mul_assoc Z (padXL Y) KQ, cQ, ← Matrix.mul_assoc]
    have mm' : ∀ (Z : Matrix (Gh × (Gs × strType q (padded T))) (Gh × ((Gm × (Gs × strType q T)) × Gh)) ℂ)
        (Y Y' : Matrix (Gh × Gm) (Gh × Gm) ℂ),
        Z * padXL (V := Gs × strType q T) (H' := Gh) Y * padXL Y' = Z * padXL (Y * Y') := fun Z Y Y' => by
      rw [Matrix.mul_assoc Z (padXL Y) (padXL Y'), padXL_mul]
    rw [hmid]
    simp only [← Matrix.mul_assoc, mm', cU', hJKU, mm', cB', hJKB, mm', cQ', hJKQ, mm']
    congr 2
    rw [Matrix.mul_assoc _ ((1 : Matrix Gh Gh ℂ) ⊗ₖ A), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hG, balanceWith, kron_sum_factor_left, Matrix.sum_mul, Matrix.sum_mul, kron_sum_factor_right, Matrix.mul_sum,
    padXL_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, Matrix.kronecker_smul, Matrix.mul_smul, term,
    padXL_smul, Matrix.mul_smul]

/-- **The Frobenius law of the contraction through `T⁺`**: `β_T^* β_T (H ⊗ E_T) = (β ⊗ T⁺)(H ⊗ λ_T^*)`. -/
theorem strCon_frob (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (h : lcap * lcapᴴ = (c : ℂ) • 1)
    (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    (strCon M sort pc c T)ᴴ * strCon M sort pc c T *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T)) =
      (βN ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)).submatrix id
          (Equiv.prodAssoc Gh Eh _).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (strLam M sort pc c T)ᴴ) := by
  set ET := returning (shoreKindCharts M) sort pc (padded T) with hETd
  set J := ET * padConc (shoreKindCharts M) sort T with hJ
  have hEE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) hp
  have hJJ : J * Jᴴ = ET := strJ_coiso hp T hET
  have hEJ : ET * J = J := by rw [hJ, ← Matrix.mul_assoc, hEE]
  have hJE : Jᴴ * ET = Jᴴ := by
    have := congrArg conjTranspose hEJ
    rwa [conjTranspose_mul, hET] at this
  have hJJJ : Jᴴ * J * Jᴴ = Jᴴ := by rw [Matrix.mul_assoc, hJJ, hJE]
  have hreal : star rtci = rtci := by rw [Complex.star_def, Complex.conj_ofReal]
  have hP1 : lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = lcap := by
    conv_lhs => rw [← legCap_cut M sort pc hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, legCap_cut M sort pc hQi hPi]
  have hQ1 : (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * lcapᴴ = lcapᴴ := by
    have e : lcap * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = lcap := by
      conv_lhs => rw [← legCap_cut M sort pc hQi hPi]
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, legCap_cut M sort pc hQi hPi]
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQh] at this
  set L := lcapᴴ * lcap with hL
  -- the left side
  have hLHS : (strCon M sort pc c T)ᴴ * strCon M sort pc c T * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ET) =
      (rtci * rtci) • (((1 : Matrix Gh Gh ℂ) ⊗ₖ J) * padXL (V := Gs × strType q T) (H' := Gh) L *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ Jᴴ)) := by
    have hk := kapInsL_mul_adj (V := Gs × strType q T) (H' := Gh) κ
    have hab := strJL_absorb (M := M) hp hPi hQi T hET (Matrix.vecMulVec κ (star κ))
    rw [← hJ] at hab
    rw [kappa_zag hQi hPi] at hab
    rw [strCon, conjTranspose_conjTranspose, strInsL, ← hJ, conjTranspose_mul, conjTranspose_smul,
      conjTranspose_kronecker, conjTranspose_one, hreal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Jᴴ) ((1 : Matrix Gh Gh ℂ) ⊗ₖ ET), ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hJE, Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) (kapInsL κ), hk, ← hJJJ,
      show (1 : Matrix Gh Gh ℂ) ⊗ₖ (Jᴴ * J * Jᴴ) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Jᴴ * J)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Jᴴ) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hab, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJJJ]
  -- the right side
  have hlam := strLam_adj_form (M := M) (c := c) hp hQi hPi T hET
  rw [← hETd, ← hJ] at hlam
  have hβe : βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) = Qh * capConN M sort pc c := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh,
      show (1 : Matrix Gh Gh ℂ) ⊗ₖ (E * εE) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, capCon_cut hQi hPi, Matrix.mul_assoc, capCon_absorb]
  have hιP : ιN * Pm = rtci • ((((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns κ) * Pm) := by
    have hrr : rtci * ((Real.sqrt c : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 hc).ne', Complex.ofReal_one]
    rw [cupIns_kappa hc hQi hPi hPh, smul_smul, hrr, one_smul]
  have hZ : (βN ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ιN) *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = (rtci * rtci) • L := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hιP, Matrix.kronecker_smul, Matrix.mul_smul,
      Matrix.mul_assoc _ (kapIns κ) Pm,
      show (1 : Matrix Gh Gh ℂ) ⊗ₖ (((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (kapIns κ * Pm)) =
        (1 : Matrix Gh Gh ℂ) ⊗ₖ (((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (kapIns κ * Pm)) from rfl,
      act_ins_reassoc βN (1 : Matrix Gh Gh ℂ) (εEᴴ * E)ᴴ (kapIns κ * Pm), hβe,
      show ((Qh * capConN M sort pc c) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh (Gm × Gh) Gm).symm =
        (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (capConN M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id
          (Equiv.prodAssoc Gh (Gm × Gh) Gm).symm by
        rw [show (Qh * capConN M sort pc c) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
          (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (capConN M sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
          Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id],
      show (1 : Matrix Gh Gh ℂ) ⊗ₖ (kapIns κ * Pm) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ kapIns κ) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      Matrix.mul_assoc (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_assoc _ ((1 : Matrix Gh Gh ℂ) ⊗ₖ kapIns κ),
      capConN_kapIns]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.mul_assoc lcapᴴ lcap, hP1, ← Matrix.mul_assoc (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) lcapᴴ, hQ1]
  have hJP : (1 : Matrix Gh Gh ℂ) ⊗ₖ Jᴴ = padXL (V := Gs × strType q T) (H' := Gh) ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ Jᴴ) := by
    have e := congrArg conjTranspose (strJ_P (M := M) hPi T)
    rw [← hETd, ← hJ, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_one, hPh] at e
    rw [padXL_kron, ← Matrix.mul_kronecker_mul, Matrix.one_mul, e]
  set Kh := ((ιN ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix
    (padInsEquiv Eh Gm (Gs × strType q T) Gh).symm id with hKh
  set Bt := (βN ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)).submatrix id
    (Equiv.prodAssoc Gh Eh _).symm with hBt
  set Zm := (βN ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ιN)
    with hZm
  have hR : Bt * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (strLam M sort pc c T)ᴴ) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) * padXL (V := Gs × strType q T) (H' := Gh) Zm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Jᴴ) := by
    have e1 : (1 : Matrix Gh Gh ℂ) ⊗ₖ (strLam M sort pc c T)ᴴ = ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Eh Eh ℂ) ⊗ₖ J)) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ Kh) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Jᴴ) := by
      rw [hlam]
      simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have e2 : Bt * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Eh Eh ℂ) ⊗ₖ J)) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ J) *
        (βN ⊗ₖ (1 : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ)).submatrix id
          (Equiv.prodAssoc Gh Eh ((Gm × (Gs × strType q T)) × Gh)).symm := by
      rw [hBt]
      exact cap_beside_pad βN J
    have e3 := cap_ins_padXL (U := Gs × strType q T) (H' := Gh) βN ιN
    rw [← hKh, ← hZm] at e3
    rw [e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ J), e3]
  rw [hLHS, hR]
  conv_rhs => rw [hJP, ← Matrix.mul_assoc, Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ J), padXL_mul, hZ, padXL_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- **The padding absorbs the balance after the insertion**: `(E ⊗ J)(ι ⊗ U ⊗ H) J^* J = (E ⊗ J)(ι P ⊗ U ⊗ H)`. -/
theorem strJ_insMap_absorb (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)) *
        insMap (U := Gs × strType q T) (Hh := Gh) ιN *
        ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ *
          (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)) *
        insMap (U := Gs × strType q T) (Hh := Gh) (ιN * Pm) := by
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  set lU := adjLeft (Y := strType q T) (shoreFamily M) sort with hlU
  have hJU := strJ_bal_UH (M := M) (pc := pc) T
  rw [← hJ] at hJU
  have hJM := strJ_bal_MU (M := M) (pc := pc) T
  rw [← hJ] at hJM
  have hJQ : J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ Qh) = J := by
    rw [hJ, returning_padConc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQi]
  have hG := strJ_gram (M := M) hp T hET
  rw [← hJ] at hG
  have term : ∀ p : Gs × Gs, insMap (U := Gs × strType q T) (Hh := Gh) ιN *
      ((rM (Pi.single p.1 1) ⊗ₖ lU (Pi.single p.2 1)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ ((rM (Pi.single p.1 1) ⊗ₖ lU (Pi.single p.2 1)) ⊗ₖ (1 : Matrix Gh Gh ℂ))) *
        insMap ιN := by
    intro p
    rw [insMap_kron, cupIns_right, insMap_left, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one]
  have hBc : insMap (U := Gs × strType q T) (Hh := Gh) ιN * (balanceWith sort rM lU ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ (balanceWith sort rM lU ⊗ₖ (1 : Matrix Gh Gh ℂ))) * insMap ιN := by
    rw [balanceWith, kron_sum_factor_left, kron_sum_factor_right, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, term]
  rw [hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc ((1 : Matrix Eh Eh ℂ) ⊗ₖ J) (insMap ιN), hBc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hJM, Matrix.mul_assoc ((1 : Matrix Eh Eh ℂ) ⊗ₖ J) (insMap ιN), insMap_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJU, Matrix.mul_assoc, insMap_kron, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_kronecker_one, hJQ]

/-- **Coassociativity of the insertion through `T⁺`**: `(λ_T^* ⊗ M) ι_T = (E ⊗ ι_T)(ι ⊗ U)(P ⊗ U)`. -/
theorem strIns_coassoc (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    ((strLam M sort pc c T)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * strIns M sort pc c T =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ strIns M sort pc c T).submatrix (Equiv.prodAssoc Eh _ Gm) id *
        (ιN ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)).submatrix (Equiv.prodAssoc Eh Gm _).symm id *
        (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) := by
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  have hlam0 := strLam_adj_form (M := M) (c := c) hp hQi hPi T hET
  rw [← hJ] at hlam0
  have hlam : (strLam M sort pc c T)ᴴ = ((1 : Matrix Eh Eh ℂ) ⊗ₖ J) * insMap (U := Gs × strType q T) (Hh := Gh) ιN *
      Jᴴ := hlam0
  have habs := strJ_insMap_absorb (M := M) (c := c) hp hQi hPi T hET
  rw [← hJ] at habs
  have hP : (ιN ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)).submatrix (Equiv.prodAssoc Eh Gm _).symm id *
      (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) =
      ((ιN * Pm) ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)).submatrix (Equiv.prodAssoc Eh Gm _).symm id := by
    rw [← Matrix.submatrix_id_id (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  set X := ((1 : Matrix Eh Eh ℂ) ⊗ₖ J) * insMap (U := Gs × strType q T) (Hh := Gh) ιN with hX
  rw [Matrix.mul_assoc _ _ (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)), hP, strIns, ← hJ,
    Matrix.smul_mul, Matrix.kronecker_smul, submatrix_smul', Matrix.smul_mul, Matrix.mul_smul, hlam,
    show (X * Jᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ) = (X ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc (X ⊗ₖ (1 : Matrix Gm Gm ℂ)) (Jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)),
    ← Matrix.mul_assoc (Jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) (J ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, ← Matrix.mul_assoc (X ⊗ₖ (1 : Matrix Gm Gm ℂ)),
    show (X ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((Jᴴ * J) ⊗ₖ (1 : Matrix Gm Gm ℂ)) = (X * (Jᴴ * J)) ⊗ₖ (1 : Matrix Gm Gm ℂ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    habs, insMap_coassoc_reassoc]

end Shores

end SymPlGH.Paper.Section15Steps
