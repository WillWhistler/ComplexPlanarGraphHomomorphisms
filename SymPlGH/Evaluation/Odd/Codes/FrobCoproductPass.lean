module

public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints

/-!
# Every code passes the coproduct of the unit of a code literally (Section 13)

Section 13.

In a family of Frobenius codes, take two codes `c` and `z` on their whole spaces. Passing `c` through the two legs of
the coproduct of the unit of `z`, `v = m_z^* η_z`, first the left leg and then the right, gives `v` beside the
unchanged point of `c` (`coproduct_unit_pass`, and `coproduct_unit_pass_of_eq` for a code given as the code
of a sort). The proof uses the naturality of the crossing of `z` through `c` for
the product and the unit of `z`, its adjoint, and the opposite crossing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

/-- The passage across the empty cable is a coisometry. -/
theorem unitCarrierPassage_mul_conjTranspose {H : Type} [Fintype H] [DecidableEq H] :
    (unitCarrierPassage (H := H)) * (unitCarrierPassage (H := H))ᴴ = 1 := by
  ext ⟨y, u⟩ ⟨y', u'⟩
  simp only [unitCarrierPassage, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  cases u
  cases u'
  by_cases h : y = y'
  · subst h
    simp
  · simp [h]

/-- **The coproduct of the unit passing a crossing, in matrix form**: for a passage `A` of a code through a space
natural for the product and the unit of the code, the adjoint of the successive passage through the two legs of
`m^* η` gives `m^* η` beside the space. -/
theorem conjTranspose_successive_mul_coproductUnit (K : FrobCode) {Y : Type} [Fintype Y] [DecidableEq Y]
    {A : Matrix (Y × K.H) (K.H × Y) ℂ} (L : FrobPassLaws K A) :
    (successiveCablePassage A A)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (K.mᴴ * K.η)) =
      ((K.mᴴ * K.η) ⊗ₖ (1 : Matrix Y Y ℂ)) * (unitCarrierPassage (H := Y))ᴴ := by
  have hm : (K.mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Aᴴ =
      (successiveCablePassage A A)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ K.mᴴ) := by
    have e := congrArg Matrix.conjTranspose L.mul
    simp only [Matrix.conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at e
    exact e
  have hu : Aᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ K.η) = (K.η ⊗ₖ (1 : Matrix Y Y ℂ)) * (unitCarrierPassage (H := Y))ᴴ := by
    have e : A * (K.η ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ K.η) * unitCarrierPassage (H := Y) := L.unit
    calc Aᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ K.η)
        = Aᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ K.η) * (unitCarrierPassage (H := Y) * (unitCarrierPassage (H := Y))ᴴ)) := by
          rw [unitCarrierPassage_mul_conjTranspose, Matrix.mul_one]
      _ = Aᴴ * (A * (K.η ⊗ₖ (1 : Matrix Y Y ℂ))) * (unitCarrierPassage (H := Y))ᴴ := by
          rw [e]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, L.iso, Matrix.one_mul]
  have e1 : (1 : Matrix Y Y ℂ) ⊗ₖ (K.mᴴ * K.η) = ((1 : Matrix Y Y ℂ) ⊗ₖ K.mᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ K.η) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : (K.mᴴ * K.η) ⊗ₖ (1 : Matrix Y Y ℂ) = (K.mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (K.η ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, ← Matrix.mul_assoc, ← hm, Matrix.mul_assoc, hu, ← Matrix.mul_assoc, ← e2]

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **Every code passes the coproduct of the unit of a code literally** (Section 13): for codes `c` and `z` on their
whole spaces, passing a point `a` of `c` through the left and then the right leg of `v = m_z^* η_z` gives `v` beside
`a`. -/
theorem coproduct_unit_pass (c z : σ) (hPc : (F.code c).P = 1) (hPz : (F.code z).P = 1)
    (h₁ h₂ : (F.code z).H) (a a₂ : (F.code c).H) :
    ∑ h, ∑ h', ∑ a₁, ((F.code z).mᴴ * (F.code z).η) (h, h') () * F.T c z (h₁, a₁) (a, h) *
        F.T c z (h₂, a₂) (a₁, h') =
      ((F.code z).mᴴ * (F.code z).η) (h₁, h₂) () * if a₂ = a then 1 else 0 := by
  have hB : F.T c z = (F.T z c)ᴴ := by
    have e := F.opposite z c
    rw [hPc, hPz, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at e
    exact e
  have key := congrFun (congrFun (conjTranspose_successive_mul_coproductUnit (F.code z) (F.laws z c))
    ((h₁, h₂), a₂)) (a, ())
  rw [hB]
  generalize (F.code z).mᴴ * (F.code z).η = v at key ⊢
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, unitCarrierPassage, Matrix.submatrix_apply, successiveCablePassage, passageBlock] at key ⊢
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)] at key
  have r : ∑ x : Unit, ∑ x₁, (v (h₁, h₂) x * if a₂ = x₁ then 1 else 0) * star (if a = x₁ then (1 : ℂ) else 0) =
      v (h₁, h₂) () * if a₂ = a then 1 else 0 := by
    rw [Fintype.sum_unique, Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  simp only [ite_true, one_mul, star_sum, star_mul'] at key
  rw [← r, ← key]
  refine Finset.sum_congr rfl ?_
  intro h _
  refine Finset.sum_congr rfl ?_
  intro h' _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a₁ _
  ring

/-- **Every code passes the coproduct of the unit of a code literally**, for a code given as the code of a sort. -/
theorem coproduct_unit_pass_of_eq (c z : σ) {Kc : FrobCode} (hz : F.code z = Kc) (hPc : (F.code c).P = 1)
    (hPK : Kc.P = 1) (h₁ h₂ : Kc.H) (a a₂ : (F.code c).H) :
    ∑ h, ∑ h', ∑ a₁, (Kc.mᴴ * Kc.η) (h, h') () *
        F.T c z (cast (congrArg FrobCode.H hz).symm h₁, a₁) (a, cast (congrArg FrobCode.H hz).symm h) *
        F.T c z (cast (congrArg FrobCode.H hz).symm h₂, a₂) (a₁, cast (congrArg FrobCode.H hz).symm h') =
      (Kc.mᴴ * Kc.η) (h₁, h₂) () * if a₂ = a then 1 else 0 := by
  subst hz
  simp only [cast_eq]
  exact F.coproduct_unit_pass c z hPc hPK h₁ h₂ a a₂

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
