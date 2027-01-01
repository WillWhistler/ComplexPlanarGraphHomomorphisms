module

public import SymPlGH.Paper.Section15StepsLiftsStringLiftBlocksGram

/-!
# Section 15.11, Lemma 15.43(iv): the padding of `R_{X,T}`

With `J = E_T C_T : M ⊗ U ⊗ H → T⁺` and the legs `W`, `V` of the lift:

* `strVV_block`: **`∑_{y'} (U ⊗ V(a, y'))(R̃(y', y) ⊗ H) = β_T (H ⊗ c_T(a, y) J)`**, from the associativity of `β_T`,
  the passage of `ρ_T` and the contraction of `ι_T`;
* `strWW_block`: **`J ∑_y (M ⊗ β_T (H ⊗ c_T(a, y) J))(W(y, x) ⊗ U ⊗ H) = c_T(a, x) J`**, from the contraction of
  `β_T`, the insertion of `λ_T^*` and the passage of `λ_T`;
* `strLiftPass_pad`: **the padding of `R_{X,T}`**, read through `φ`, `ψ` and `C_T`, is the passage `c_{X,T⁺}`.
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

/-- The reordering `U ⊗ (H ⊗ (M ⊗ H')) ≃ ((U ⊗ H) ⊗ M) ⊗ H'`. -/
def padEA (Uo Hh Mm : Type) : Uo × (Hh × (Mm × Hh)) ≃ ((Uo × Hh) × Mm) × Hh where
  toFun p := (((p.1, p.2.1), p.2.2.1), p.2.2.2)
  invFun q := (q.1.1.1, (q.1.1.2, (q.1.2, q.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reordering `H ⊗ ((M ⊗ U) ⊗ H') ≃ (H ⊗ (M ⊗ U)) ⊗ H'`. -/
def padEB (Hh Mm Uo : Type) : Hh × ((Mm × Uo) × Hh) ≃ (Hh × (Mm × Uo)) × Hh where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun q := (q.1.1, (q.1.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reordering `M ⊗ (H ⊗ ((M' ⊗ U) ⊗ H')) → ((M ⊗ H) ⊗ M') ⊗ (U ⊗ H')`. -/
def padEG (Mm Hh Uo : Type) : Mm × (Hh × ((Mm × Uo) × Hh)) ≃ ((Mm × Hh) × Mm) × (Uo × Hh) where
  toFun p := (((p.1, p.2.1), p.2.2.1.1), (p.2.2.1.2, p.2.2.2))
  invFun q := (q.1.1.1, (q.1.1.2, ((q.1.2, q.2.1), q.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

section PadReassoc

variable {Uo Hh Ee Mm Tt Wt : Type} [Fintype Uo] [DecidableEq Uo] [Fintype Hh] [DecidableEq Hh] [Fintype Ee]
  [DecidableEq Ee] [Fintype Mm] [DecidableEq Mm] [Fintype Tt] [DecidableEq Tt] [Fintype Wt] [DecidableEq Wt]

local macro "pad_simp" : tactic => `(tactic| simp only [Matrix.mul_apply, Matrix.submatrix_apply, id,
  Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
  Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
  Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
  Finset.sum_mul, Prod.mk.injEq, ite_and, padEA, padEB, padEG, padInsEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk])

/-- The leg `V` against an entry of `R̃`, reassociated: the contraction `β` and the passage `S` move past `β_T`. -/
theorem vv_blk_interchange (βN : Matrix Hh (Hh × Ee) ℂ) (S : Matrix Ee Ee ℂ) (eh : Matrix Ee (Mm × Hh) ℂ)
    (βT : Matrix (Uo × Hh) (Hh × Tt) ℂ) (X : Matrix Tt Tt ℂ) (ιt : Matrix (Tt × Mm) (Mm × Uo) ℂ) :
    ((1 : Matrix Uo Uo ℂ) ⊗ₖ (βN * ((1 : Matrix Hh Hh ℂ) ⊗ₖ S) * ((1 : Matrix Hh Hh ℂ) ⊗ₖ eh))) *
        (((βT ⊗ₖ (1 : Matrix Mm Mm ℂ)).submatrix id (Equiv.prodAssoc Hh Tt Mm).symm *
          ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((X ⊗ₖ (1 : Matrix Mm Mm ℂ)) * ιt))) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix
          (padEA Uo Hh Mm) (padEB Hh Mm Uo) =
      ((1 : Matrix Uo Uo ℂ) ⊗ₖ βN).submatrix id (Equiv.prodAssoc Uo Hh Ee) *
        (βT ⊗ₖ (1 : Matrix Ee Ee ℂ)).submatrix id (Equiv.prodAssoc Hh Tt Ee).symm *
        ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((X ⊗ₖ S) * ((1 : Matrix Tt Tt ℂ) ⊗ₖ eh) *
          (ιt ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (Equiv.prodAssoc Tt Mm Hh).symm id)) := by
  ext ⟨u, h⟩ ⟨h₁, ⟨m, u'⟩, h'⟩
  pad_simp
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.2.2, p.2.2.2.1, p.2.1, p.2.2.2.2.1, p.1)
      invFun := fun p => (p.2.2.2.2.2, p.2.2.2.1, p.1, p.2.2.1, p.2.2.2.2.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun p => by simp only [Equiv.coe_fn_mk]; ring)

/-- The contraction `β_T` beside `M` against the leg `W`, reassociated. -/
theorem ww_blk_interchange (βT : Matrix (Uo × Hh) (Hh × Tt) ℂ) (Z : Matrix Tt ((Mm × Uo) × Hh) ℂ)
    (e : Matrix (Mm × Hh) Ee ℂ) (S : Matrix Ee Ee ℂ) (ι : Matrix (Ee × Mm) Mm ℂ) :
    ((1 : Matrix Mm Mm ℂ) ⊗ₖ (βT * ((1 : Matrix Hh Hh ℂ) ⊗ₖ Z))).submatrix (Equiv.prodAssoc Mm Uo Hh) id *
        (((e ⊗ₖ (1 : Matrix Mm Mm ℂ)) * ((S ⊗ₖ (1 : Matrix Mm Mm ℂ)) * ι)) ⊗ₖ
          (1 : Matrix (Uo × Hh) (Uo × Hh) ℂ)).submatrix (padEG Mm Hh Uo) (Equiv.prodAssoc Mm Uo Hh) =
      ((1 : Matrix Mm Mm ℂ) ⊗ₖ βT).submatrix (Equiv.prodAssoc Mm Uo Hh) (Equiv.prodAssoc Mm Hh Tt) *
        (e ⊗ₖ (1 : Matrix Tt Tt ℂ)) * (S ⊗ₖ Z) *
        ((ι ⊗ₖ (1 : Matrix Uo Uo ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (padInsEquiv Ee Mm Uo Hh).symm id := by
  ext ⟨⟨m, u⟩, h⟩ ⟨⟨m', u'⟩, h'⟩
  pad_simp
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.2, p.1)
      invFun := fun p => (p.2.2.2.2, p.2.1, p.2.2.1, p.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun p => by simp only [Equiv.coe_fn_mk]; ring)

/-- Cuts of the output of a padded entry move to the two legs. -/
theorem pad_cut_move (A : Matrix Mm Mm ℂ) (B : Matrix Hh Hh ℂ) (V₀ : Matrix (Uo × Hh) (Hh × ((Mm × Uo) × Hh)) ℂ)
    (WW : Matrix ((Mm × Hh) × Mm) Mm ℂ) :
    ((A ⊗ₖ (1 : Matrix Uo Uo ℂ)) ⊗ₖ B) * (((1 : Matrix Mm Mm ℂ) ⊗ₖ V₀).submatrix (Equiv.prodAssoc Mm Uo Hh) id *
        (WW ⊗ₖ (1 : Matrix (Uo × Hh) (Uo × Hh) ℂ)).submatrix (padEG Mm Hh Uo) (Equiv.prodAssoc Mm Uo Hh)) =
      ((1 : Matrix Mm Mm ℂ) ⊗ₖ (((1 : Matrix Uo Uo ℂ) ⊗ₖ B) * V₀)).submatrix (Equiv.prodAssoc Mm Uo Hh) id *
        ((((A ⊗ₖ (1 : Matrix Hh Hh ℂ)) ⊗ₖ (1 : Matrix Mm Mm ℂ)) * WW) ⊗ₖ
          (1 : Matrix (Uo × Hh) (Uo × Hh) ℂ)).submatrix (padEG Mm Hh Uo) (Equiv.prodAssoc Mm Uo Hh) := by
  ext ⟨⟨m, u⟩, h⟩ ⟨⟨m', u'⟩, h'⟩
  pad_simp
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun p => by simp only [Equiv.coe_fn_mk]; ring)

/-- An insertion beside `U ⊗ H`, against a map of `M ⊗ U ⊗ H`. -/
theorem pins_kron (ι : Matrix (Ee × Mm) Mm ℂ) (A : Matrix Mm Mm ℂ) (B : Matrix Uo Uo ℂ) (D' : Matrix Hh Hh ℂ) :
    ((ι ⊗ₖ (1 : Matrix Uo Uo ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (padInsEquiv Ee Mm Uo Hh).symm id *
        ((A ⊗ₖ B) ⊗ₖ D') =
      ((1 : Matrix Ee Ee ℂ) ⊗ₖ (((1 : Matrix Mm Mm ℂ) ⊗ₖ B) ⊗ₖ D')) *
        (((ι * A) ⊗ₖ (1 : Matrix Uo Uo ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (padInsEquiv Ee Mm Uo Hh).symm id := by
  ext ⟨e, ⟨m, u⟩, h⟩ ⟨⟨m', u'⟩, h'⟩
  pad_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- A map of `E ⊗ M` after an insertion beside `U ⊗ H`. -/
theorem pins_left (ι : Matrix (Ee × Mm) Mm ℂ) (Z : Matrix Ee Ee ℂ) (A : Matrix Mm Mm ℂ) :
    ((((Z ⊗ₖ A) * ι) ⊗ₖ (1 : Matrix Uo Uo ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (padInsEquiv Ee Mm Uo Hh).symm id =
      (Z ⊗ₖ ((A ⊗ₖ (1 : Matrix Uo Uo ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ))) *
        ((ι ⊗ₖ (1 : Matrix Uo Uo ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (padInsEquiv Ee Mm Uo Hh).symm id := by
  ext ⟨e, ⟨m, u⟩, h⟩ ⟨⟨m', u'⟩, h'⟩
  pad_simp

/-- An insertion beside `U ⊗ H` commutes with a map of `U ⊗ H`. -/
theorem pins_right (ι : Matrix (Ee × Mm) Mm ℂ) (X : Matrix (Uo × Hh) (Uo × Hh) ℂ) :
    ((ι ⊗ₖ (1 : Matrix Uo Uo ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (padInsEquiv Ee Mm Uo Hh).symm id *
        ((1 : Matrix Mm Mm ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Mm Uo Hh) (Equiv.prodAssoc Mm Uo Hh) =
      ((1 : Matrix Ee Ee ℂ) ⊗ₖ ((1 : Matrix Mm Mm ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Mm Uo Hh)
        (Equiv.prodAssoc Mm Uo Hh)) *
        ((ι ⊗ₖ (1 : Matrix Uo Uo ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix (padInsEquiv Ee Mm Uo Hh).symm id := by
  ext ⟨e, ⟨m, u⟩, h⟩ ⟨⟨m', u'⟩, h'⟩
  pad_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]

end PadReassoc

section PadLegs

variable {M₁ U₁ H₁ X₁ L L' L₂ : Type} [Fintype M₁] [DecidableEq M₁] [Fintype U₁] [DecidableEq U₁] [Fintype H₁]
  [DecidableEq H₁] [Fintype X₁] [DecidableEq X₁] [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
  [Fintype L₂] [DecidableEq L₂]

local macro "leg_simp" : tactic => `(tactic| simp only [Matrix.mul_apply, Matrix.submatrix_apply, id,
  Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
  Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
  Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
  Finset.sum_mul, Prod.mk.injEq, ite_and, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
  Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_trans_apply])

/-- The leg `ψ = V (i ⊗ H)`, split. -/
theorem padLeg_psi (V : Matrix (H₁ × X₁) (L' × H₁) ℂ) (j : Matrix L' L ℂ) :
    ((1 : Matrix M₁ M₁ ℂ) ⊗ₖ ((1 : Matrix U₁ U₁ ℂ) ⊗ₖ (V * (j ⊗ₖ (1 : Matrix H₁ H₁ ℂ))))).submatrix
        ((Equiv.prodAssoc (M₁ × U₁) H₁ X₁).trans (Equiv.prodAssoc M₁ U₁ (H₁ × X₁))) id =
      ((1 : Matrix M₁ M₁ ℂ) ⊗ₖ ((1 : Matrix U₁ U₁ ℂ) ⊗ₖ V)).submatrix
        ((Equiv.prodAssoc (M₁ × U₁) H₁ X₁).trans (Equiv.prodAssoc M₁ U₁ (H₁ × X₁))) id *
        ((1 : Matrix M₁ M₁ ℂ) ⊗ₖ ((1 : Matrix U₁ U₁ ℂ) ⊗ₖ (j ⊗ₖ (1 : Matrix H₁ H₁ ℂ)))) := by
  rw [sub_mul_right, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

/-- A map of the lift beside `M`, `U` and `H` moves into the passage. -/
theorem padLeg_pass_left (R : Matrix (U₁ × L) (L₂ × U₁) ℂ) (j : Matrix L' L ℂ) :
    ((1 : Matrix M₁ M₁ ℂ) ⊗ₖ ((1 : Matrix U₁ U₁ ℂ) ⊗ₖ (j ⊗ₖ (1 : Matrix H₁ H₁ ℂ)))) *
        (((1 : Matrix M₁ M₁ ℂ) ⊗ₖ R) ⊗ₖ (1 : Matrix H₁ H₁ ℂ)).submatrix
          ((Equiv.prodCongr (Equiv.refl M₁) (Equiv.prodAssoc U₁ L H₁)).symm.trans
            (Equiv.prodAssoc M₁ (U₁ × L) H₁).symm)
          (Equiv.prodCongr (Equiv.prodAssoc M₁ L₂ U₁) (Equiv.refl H₁)) =
      (((1 : Matrix M₁ M₁ ℂ) ⊗ₖ (((1 : Matrix U₁ U₁ ℂ) ⊗ₖ j) * R)) ⊗ₖ (1 : Matrix H₁ H₁ ℂ)).submatrix
          ((Equiv.prodCongr (Equiv.refl M₁) (Equiv.prodAssoc U₁ L' H₁)).symm.trans
            (Equiv.prodAssoc M₁ (U₁ × L') H₁).symm)
          (Equiv.prodCongr (Equiv.prodAssoc M₁ L₂ U₁) (Equiv.refl H₁)) := by
  ext ⟨m, u, l, h⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  leg_simp

/-- A map of the lift before the passage moves into the leg `φ`. -/
theorem padLeg_pass_right (R : Matrix (U₁ × L₂) (L × U₁) ℂ) (j : Matrix L L' ℂ) (φ : Matrix (M₁ × L') (X₁ × M₁) ℂ) :
    (((1 : Matrix M₁ M₁ ℂ) ⊗ₖ R) ⊗ₖ (1 : Matrix H₁ H₁ ℂ)).submatrix
          ((Equiv.prodCongr (Equiv.refl M₁) (Equiv.prodAssoc U₁ L₂ H₁)).symm.trans
            (Equiv.prodAssoc M₁ (U₁ × L₂) H₁).symm)
          (Equiv.prodCongr (Equiv.prodAssoc M₁ L U₁) (Equiv.refl H₁)) *
        (((((1 : Matrix M₁ M₁ ℂ) ⊗ₖ j) * φ) ⊗ₖ (1 : Matrix U₁ U₁ ℂ)) ⊗ₖ (1 : Matrix H₁ H₁ ℂ)).submatrix id
          ((Equiv.prodAssoc X₁ (M₁ × U₁) H₁).symm.trans
            (Equiv.prodCongr (Equiv.prodAssoc X₁ M₁ U₁).symm (Equiv.refl H₁))) =
      (((1 : Matrix M₁ M₁ ℂ) ⊗ₖ (R * (j ⊗ₖ (1 : Matrix U₁ U₁ ℂ)))) ⊗ₖ (1 : Matrix H₁ H₁ ℂ)).submatrix
          ((Equiv.prodCongr (Equiv.refl M₁) (Equiv.prodAssoc U₁ L₂ H₁)).symm.trans
            (Equiv.prodAssoc M₁ (U₁ × L₂) H₁).symm)
          (Equiv.prodCongr (Equiv.prodAssoc M₁ L' U₁) (Equiv.refl H₁)) *
        ((φ ⊗ₖ (1 : Matrix U₁ U₁ ℂ)) ⊗ₖ (1 : Matrix H₁ H₁ ℂ)).submatrix id
          ((Equiv.prodAssoc X₁ (M₁ × U₁) H₁).symm.trans
            (Equiv.prodCongr (Equiv.prodAssoc X₁ M₁ U₁).symm (Equiv.refl H₁))) := by
  ext ⟨m, u, l, h⟩ ⟨x, ⟨m', u'⟩, h'⟩
  leg_simp
  split_ifs
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rfl

variable (M₁ U₁ H₁) in
/-- The entries `T(a, x)` of the padding of `R̃` through the legs `W`, `V`. -/
def padTT (WW : X₁ → X₁ → Matrix ((M₁ × H₁) × M₁) M₁ ℂ) (VV : X₁ → X₁ → Matrix H₁ (H₁ × (M₁ × H₁)) ℂ)
    (RB : X₁ → X₁ → Matrix ((U₁ × H₁) × M₁) (H₁ × (M₁ × U₁)) ℂ) (a x : X₁) :
    Matrix ((M₁ × U₁) × H₁) ((M₁ × U₁) × H₁) ℂ :=
  ∑ y, ((1 : Matrix M₁ M₁ ℂ) ⊗ₖ ∑ y', ((1 : Matrix U₁ U₁ ℂ) ⊗ₖ VV a y') *
      (RB y' y ⊗ₖ (1 : Matrix H₁ H₁ ℂ)).submatrix (padEA U₁ H₁ M₁) (padEB H₁ M₁ U₁)).submatrix
        (Equiv.prodAssoc M₁ U₁ H₁) id *
    (WW y x ⊗ₖ (1 : Matrix (U₁ × H₁) (U₁ × H₁) ℂ)).submatrix (padEG M₁ H₁ U₁) (Equiv.prodAssoc M₁ U₁ H₁)

/-- **The padding of `R̃` through the legs, on its entries.** -/
theorem pad_legs_entries (WW : X₁ → X₁ → Matrix ((M₁ × H₁) × M₁) M₁ ℂ)
    (VV : X₁ → X₁ → Matrix H₁ (H₁ × (M₁ × H₁)) ℂ) (RB : X₁ → X₁ → Matrix ((U₁ × H₁) × M₁) (H₁ × (M₁ × U₁)) ℂ) :
    ((1 : Matrix M₁ M₁ ℂ) ⊗ₖ ((1 : Matrix U₁ U₁ ℂ) ⊗ₖ
          (blkMat VV).submatrix (Equiv.prodComm H₁ X₁) (legEquivV X₁ H₁ M₁))).submatrix
        ((Equiv.prodAssoc (M₁ × U₁) H₁ X₁).trans (Equiv.prodAssoc M₁ U₁ (H₁ × X₁))) id *
      ((((1 : Matrix M₁ M₁ ℂ) ⊗ₖ blkPass (fun a x => (RB a x).submatrix (Equiv.prodAssoc U₁ H₁ M₁).symm
          (Equiv.prodAssoc H₁ M₁ U₁))) ⊗ₖ (1 : Matrix H₁ H₁ ℂ)).submatrix
        ((Equiv.prodCongr (Equiv.refl M₁) (Equiv.prodAssoc U₁ (X₁ × (H₁ × M₁)) H₁)).symm.trans
          (Equiv.prodAssoc M₁ (U₁ × (X₁ × (H₁ × M₁))) H₁).symm)
        (Equiv.prodCongr (Equiv.prodAssoc M₁ (X₁ × (H₁ × M₁)) U₁) (Equiv.refl H₁))) *
      ((((blkMat WW).submatrix (legEquivW M₁ X₁ H₁ M₁) id ⊗ₖ (1 : Matrix U₁ U₁ ℂ)) ⊗ₖ
          (1 : Matrix H₁ H₁ ℂ)).submatrix id
        ((Equiv.prodAssoc X₁ (M₁ × U₁) H₁).symm.trans
          (Equiv.prodCongr (Equiv.prodAssoc X₁ M₁ U₁).symm (Equiv.refl H₁)))) =
    Matrix.of fun p q => padTT M₁ U₁ H₁ WW VV RB p.2 q.1 p.1 q.2 := by
  ext ⟨⟨⟨m', u'⟩, h'⟩, a⟩ ⟨x, ⟨m, u⟩, h⟩
  simp only [padTT, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.sum_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.symm_trans_apply, blkMat, blkPass, legEquivV, legEquivW, padEA, padEB, padEG,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul, Prod.mk.injEq,
    ite_and]
  simp only [Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_and, eq_comm (a := m'), eq_comm (a := u')]

/-- **The padding of a passage with blocks**: if `C T(a, x) = c(a, x) C`, the padding is `c (X ⊗ C)`. -/
theorem pad_blocks_of_entries {Tt : Type} [Fintype Tt] [DecidableEq Tt]
    (Cc : Matrix Tt ((M₁ × U₁) × H₁) ℂ) (cX : Matrix (Tt × X₁) (X₁ × Tt) ℂ)
    (TT : X₁ → X₁ → Matrix ((M₁ × U₁) × H₁) ((M₁ × U₁) × H₁) ℂ)
    (h : ∀ a x, Cc * TT a x = passageBlock cX a x * Cc) :
    (Cc ⊗ₖ (1 : Matrix X₁ X₁ ℂ)) * Matrix.of (fun p q => TT p.2 q.1 p.1 q.2) = cX * ((1 : Matrix X₁ X₁ ℂ) ⊗ₖ Cc) := by
  ext ⟨t, a⟩ ⟨x, w⟩
  have hb := congrFun (congrFun (h a x) t) w
  simp only [Matrix.mul_apply, passageBlock] at hb
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [← hb]
  simp only [Fintype.sum_prod_type]

end PadLegs

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}
  {T : List Bool}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Up" => CodeFamily.Tup (shoreFamily M) sort × strType q T
local notation "Tp" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)
local notation "ET" => returning (shoreKindCharts M) sort pc (padded T)
local notation "JT" => returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T
local notation "CT" => padConc (shoreKindCharts M) sort T
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ιN" => cupIns M sort pc c
local notation "βN" => capCon M sort pc c
local notation "βT" => strCon M sort pc c T
local notation "ιT" => strIns M sort pc c T
local notation "lamT" => strLam M sort pc c T
local notation "rhoT" => strRho M sort pc c T

variable {cT : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
  (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The insertion of `λ_T^*`** against `J = E_T C_T`: `λ_T^* J = (E ⊗ J)(ι ⊗ U ⊗ H)`. -/
theorem strLam_ins (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T) (hEh : ETᴴ = ET) :
    lamTᴴ * JT = (E ⊗ₖ JT) *
      ((ιN ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (padInsEquiv Eh Gm Up Gh).symm id := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  have hETE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) H.hp
  obtain ⟨-, hl2⟩ := strLam_cuts (M := M) (c := c) (T := T) H.hp
  set Pins := ((ιN ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (padInsEquiv Eh Gm Up Gh).symm id
    with hPins
  have hco : CT * CTᴴ = 1 := padConc_coisometry_gen (shoreKindCharts M) sort T
  have hEC : ET * CT = CT * ((Pm ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ Qh) := returning_padConc (shoreKindCharts M) sort pc T
  -- `Pins` commutes with `C^* C`
  have hBMU : Pins * (balanceWith sort rM (adjLeft (shoreFamily M) sort) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ (balanceWith sort rM (adjLeft (shoreFamily M) sort) ⊗ₖ
          (1 : Matrix Gh Gh ℂ))) * Pins := by
    rw [balanceWith, kron_sum_factor_left, Matrix.mul_sum, kron_sum_factor_right, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.kronecker_smul, Matrix.smul_mul, hPins, pins_kron,
      cupIns_right M sort pc c, pins_left]
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hBUH : Pins * ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort
        (KindCharts.strCarrier (shoreKindCharts M) T)) (adjLeft (shoreFamily M) sort)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort
        (KindCharts.strCarrier (shoreKindCharts M) T)) (adjLeft (shoreFamily M) sort)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) * Pins := pins_right _ _
  have hCC : Pins * (CTᴴ * CT) = ((1 : Matrix Eh Eh ℂ) ⊗ₖ (CTᴴ * CT)) * Pins := by
    rw [padConc_gram, ← Matrix.mul_assoc, hBMU, Matrix.mul_assoc, hBUH, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hPQ : Pins * ((Pm ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ Qh) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ Qh)) * ((E ⊗ₖ
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ))) * Pins) := by
    rw [hPins, pins_kron, ← cupIns_cut H.hQi H.hPi H.hQh H.hPh, pins_left]
  have hJQ : JT * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ Qh) = JT := by
    rw [hEC, Matrix.mul_assoc]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, H.hQi]
  have hJC : JT * (CTᴴ * CT) = JT := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc CT, hco, Matrix.one_mul]
  have hJJ : JTᴴ * JT = CTᴴ * CT * ((Pm ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ Qh) := by
    rw [conjTranspose_mul, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc ET ET CT, hETE, hEC, Matrix.mul_assoc]
  have hadj : lamTᴴ = (E ⊗ₖ ET) * lamTᴴ := by
    have := congrArg conjTranspose hl2
    rw [conjTranspose_mul, conjTranspose_kronecker, H.hEh, hEh] at this
    exact this.symm
  rw [hadj, hL.lam_adj, ← hPins]
  simp only [Matrix.mul_assoc]
  rw [hJJ, ← Matrix.mul_assoc Pins, hCC, Matrix.mul_assoc, hPQ, one_kron_mul_one_kron_mul, one_kron_mul_one_kron_mul,
    ← Matrix.mul_assoc (E ⊗ₖ ET), ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, hEE, hJC, hJQ, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one,
    ← Matrix.mul_assoc, hETE]

variable (M sort pc c s) in
/-- The leg `V` against the entries of `R̃`: `∑_{y'} (U ⊗ V(a, y'))(R̃(y', y) ⊗ H)`. -/
def strVVsum (cT : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ) (a y : Xo) :
    Matrix (Up × Gh) (Gh × ((Gm × Up) × Gh)) ℂ :=
  ∑ y', ((1 : Matrix Up Up ℂ) ⊗ₖ hostVV pc c s a y') *
    (strBlk M sort pc c cT y' y ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (padEA Up Gh Gm) (padEB Gh Gm Up)

/-- **The leg `V` against the entries of `R̃`**: `∑_{y'} (U ⊗ V(a, y'))(R̃(y', y) ⊗ H) = β_T (H ⊗ c_T(a, y) J)`. -/
theorem strVV_block (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T) (hX : StrPassHyps M sort pc s cT)
    (a y : Xo) :
    strVVsum M sort pc c s cT a y = βT * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (passageBlock cT a y * JT)) := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  have hETE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) H.hp
  obtain ⟨-, hr2⟩ := strRho_cuts (M := M) (c := c) (T := T) H.hp
  have hr3 : rhoT * (ET ⊗ₖ (1 : Matrix Eh Eh ℂ)) = rhoT := by
    conv_lhs => rw [← hr2]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hETE, Matrix.mul_one, hr2]
  set Kc := ((1 : Matrix Tp Tp ℂ) ⊗ₖ (εEᴴ * E)ᴴ) *
    (ιT ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Tp Gm Gh).symm id with hKc
  have hterm : ∀ y', ((1 : Matrix Up Up ℂ) ⊗ₖ hostVV pc c s a y') *
      (strBlk M sort pc c cT y' y ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (padEA Up Gh Gm) (padEB Gh Gm Up) =
      βT * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rhoT * ((passageBlock cT y' y ⊗ₖ passageBlock s a y') * Kc))) := by
    intro y'
    rw [hostVV, hostV, strBlk, vv_blk_interchange, Matrix.mul_assoc (passageBlock cT y' y ⊗ₖ passageBlock s a y'),
      ← hKc, show passageBlock cT y' y ⊗ₖ passageBlock s a y' =
        ((1 : Matrix Tp Tp ℂ) ⊗ₖ E) * (passageBlock cT y' y ⊗ₖ passageBlock s a y') by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hostBlock_cut_left H.hU H.hEh hEE],
      Matrix.mul_assoc ((1 : Matrix Tp Tp ℂ) ⊗ₖ E),
      show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Tp Tp ℂ) ⊗ₖ E) *
          ((passageBlock cT y' y ⊗ₖ passageBlock s a y') * Kc))) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Tp Tp ℂ) ⊗ₖ E)) *
          ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((passageBlock cT y' y ⊗ₖ passageBlock s a y') * Kc)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hL.con_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.mul_assoc ((1 : Matrix Tp Tp ℂ) ⊗ₖ E), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      hostBlock_cut_left H.hU H.hEh hEE]
  rw [strVVsum, Finset.sum_congr rfl fun y' _ => hterm y', ← Matrix.mul_sum, ← kron_sum_factor_right]
  congr 2
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_assoc, ← hX.rho_block, Matrix.mul_assoc, ← hr3, Matrix.mul_assoc, hKc,
    ← Matrix.mul_assoc (ET ⊗ₖ (1 : Matrix Eh Eh ℂ)), hL.ins_contract, ← Matrix.mul_assoc rhoT, hL.rho_coiso,
    ← Matrix.mul_assoc, hX.cut_right H.hp]

/-- **The leg `W` against the contraction `β_T`**: `J ∑_y (M ⊗ β_T (H ⊗ c_T(a, y) J))(W(y, x) ⊗ U ⊗ H)
= c_T(a, x) J`. -/
theorem strWW_block (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T) (hX : StrPassHyps M sort pc s cT)
    (hlamIns : lamTᴴ * JT = (E ⊗ₖ JT) *
      ((ιN ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (padInsEquiv Eh Gm Up Gh).symm id)
    (a x : Xo) :
    JT * ∑ y, ((1 : Matrix Gm Gm ℂ) ⊗ₖ (βT * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (passageBlock cT a y * JT)))).submatrix
        (Equiv.prodAssoc Gm Up Gh) id *
        (hostWW pc c s y x ⊗ₖ (1 : Matrix (Up × Gh) (Up × Gh) ℂ)).submatrix (padEG Gm Gh Up) (Equiv.prodAssoc Gm Up Gh) =
      passageBlock cT a x * JT := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  have hETE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) H.hp
  have hterm : ∀ y, JT * (((1 : Matrix Gm Gm ℂ) ⊗ₖ (βT * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (passageBlock cT a y * JT)))).submatrix
      (Equiv.prodAssoc Gm Up Gh) id *
      (hostWW pc c s y x ⊗ₖ (1 : Matrix (Up × Gh) (Up × Gh) ℂ)).submatrix (padEG Gm Gh Up) (Equiv.prodAssoc Gm Up Gh)) =
      lamT * (passageBlock s y x ⊗ₖ passageBlock cT a y) * (lamTᴴ * JT) := by
    intro y
    rw [hostWW, hostInsW, ww_blk_interchange, hlamIns,
      show passageBlock s y x ⊗ₖ (passageBlock cT a y * JT) =
        (passageBlock s y x ⊗ₖ passageBlock cT a y) * (E ⊗ₖ JT) by
          rw [← Matrix.mul_kronecker_mul, hostBlock_cut_right H.hU H.hEh hEE],
      ← hL.con_contract]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sum, Finset.sum_congr rfl fun y _ => hterm y, ← Matrix.sum_mul, ← Matrix.mul_sum,
    ← hX.lam_block, Matrix.mul_assoc, ← Matrix.mul_assoc lamT, hL.lam_coiso, ← Matrix.mul_assoc ET, hETE]

theorem hostVV_Qcut (H : HostHyps pc c s) (a y : Xo) : Qh * hostVV pc c s a y = hostVV pc c s a y := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  have hv : hostV pc c s a y = Qh * hostV pc c s a y := by
    rw [hostV, ← hostBlock_cut_left H.hU H.hEh hEE a y,
      show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (E * passageBlock s a y)) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s a y) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, capCon_cut H.hQi H.hPi]
    simp only [← Matrix.mul_assoc, H.hQi]
  rw [hostVV, ← Matrix.mul_assoc, ← hv]

theorem hostWW_Pcut (H : HostHyps pc c s) (y x : Xo) :
    ((Pm ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostWW pc c s y x = hostWW pc c s y x := by
  have he : εEᴴ * E = (Pm ⊗ₖ Qh) * εEᴴ := by
    have := congrArg conjTranspose (returning_host_concat (M := M) (sort := sort) (pc := pc))
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, H.hPh, H.hQh, H.hEh] at this
  have hP : (Pm ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (εEᴴ * E) = εEᴴ * E := by
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, H.hPi, Matrix.one_mul]
  rw [hostWW, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hP, Matrix.mul_one]

/-- **The entries of the padding of `R̃` against `C_T`**: `C_T T(a, x) = c_T(a, x) C_T`. -/
theorem strPad_block (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T) (hX : StrPassHyps M sort pc s cT)
    (a x : Xo) :
    CT * padTT Gm Up Gh (hostWW pc c s) (hostVV pc c s) (strBlk M sort pc c cT) a x = passageBlock cT a x * CT := by
  have hEC : ET * CT = CT * ((Pm ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ Qh) := returning_padConc (shoreKindCharts M) sort pc T
  have hcut : ((Pm ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ Qh) *
      padTT Gm Up Gh (hostWW pc c s) (hostVV pc c s) (strBlk M sort pc c cT) a x =
      padTT Gm Up Gh (hostWW pc c s) (hostVV pc c s) (strBlk M sort pc c cT) a x := by
    have hV : ∀ y, ((1 : Matrix Up Up ℂ) ⊗ₖ Qh) * strVVsum M sort pc c s cT a y = strVVsum M sort pc c s cT a y := by
      intro y
      rw [strVVsum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hostVV_Qcut H]
    rw [padTT, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [pad_cut_move, hostWW_Pcut H]
    exact congrArg (fun Z => ((1 : Matrix Gm Gm ℂ) ⊗ₖ Z).submatrix (Equiv.prodAssoc Gm Up Gh) id *
      (hostWW pc c s y x ⊗ₖ (1 : Matrix (Up × Gh) (Up × Gh) ℂ)).submatrix (padEG Gm Gh Up)
        (Equiv.prodAssoc Gm Up Gh)) (hV y)
  have hTT : padTT Gm Up Gh (hostWW pc c s) (hostVV pc c s) (strBlk M sort pc c cT) a x =
      ∑ y, ((1 : Matrix Gm Gm ℂ) ⊗ₖ (βT * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (passageBlock cT a y * JT)))).submatrix
        (Equiv.prodAssoc Gm Up Gh) id *
        (hostWW pc c s y x ⊗ₖ (1 : Matrix (Up × Gh) (Up × Gh) ℂ)).submatrix (padEG Gm Gh Up)
          (Equiv.prodAssoc Gm Up Gh) := by
    rw [padTT]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← strVV_block H hL hX a y]
    rfl
  rw [← hcut, ← Matrix.mul_assoc, ← hEC, hTT, strWW_block H hL hX (strLam_ins H hL hX.herm) a x, ← Matrix.mul_assoc,
    hX.cut_right H.hp]

/-- **The padding of `R_{X,T}`** (Lemma 15.43(iv)): read through `φ`, `ψ` and the concatenation onto `T⁺`, the
padding of `R_{X,T}` is the passage `c_{X,T⁺}`. -/
theorem strLiftPass_pad (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T) (hX : StrPassHyps M sort pc s cT)
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × ((CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) :
    (CT ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix Up Up ℂ) ⊗ₖ liftPsi pc c s i)).submatrix
        ((Equiv.prodAssoc (Gm × Up) Gh Xo).trans (Equiv.prodAssoc Gm Up (Gh × Xo))) id) *
      ((((1 : Matrix Gm Gm ℂ) ⊗ₖ strLiftPass M sort pc c cT i) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix
        ((Equiv.prodCongr (Equiv.refl Gm) (Equiv.prodAssoc Up L Gh)).symm.trans
          (Equiv.prodAssoc Gm (Up × L) Gh).symm)
        (Equiv.prodCongr (Equiv.prodAssoc Gm L Up) (Equiv.refl Gh))) *
      (((liftPhi pc c s i ⊗ₖ (1 : Matrix Up Up ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id
        ((Equiv.prodAssoc Xo (Gm × Up) Gh).symm.trans
          (Equiv.prodCongr (Equiv.prodAssoc Xo Gm Up).symm (Equiv.refl Gh)))) =
    cT * ((1 : Matrix Xo Xo ℂ) ⊗ₖ CT) := by
  have hR : ((1 : Matrix Up Up ℂ) ⊗ₖ i) * strLiftPass M sort pc c cT i * (iᴴ ⊗ₖ (1 : Matrix Up Up ℂ)) =
      strPassT M sort pc c cT := by
    rw [strLiftPass, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hii,
      strPassT_cut_left H hL hX, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hii,
      strPassT_cut_right H hL hX]
  rw [liftPsi, padLeg_psi, liftPhi]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix Up Up ℂ) ⊗ₖ (i ⊗ₖ (1 : Matrix Gh Gh ℂ)))),
    padLeg_pass_left, padLeg_pass_right, hR]
  refine (congrArg (fun Z => (CT ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Z) ?_).trans
    (pad_blocks_of_entries CT cT _ (fun a x => strPad_block H hL hX a x))
  rw [← Matrix.mul_assoc]
  exact pad_legs_entries _ _ _

end Shores

end SymPlGH.Paper.Section15Steps
