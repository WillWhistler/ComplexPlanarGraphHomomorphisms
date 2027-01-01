module

public import SymPlGH.Paper.Section15StepsBundlesLiftTauLaws
public import SymPlGH.Paper.Section15StepsReader

/-!
# Section 15.11, Lemma 15.58 ((11c) Products): the passage equations of a bundled product, the algebra

Let `c_X : X ⊗ Z → Z ⊗ X` and `c_Y : Y ⊗ Z → Z ⊗ Y` be passages of two wires through a third, and `c_P` the passage of
a wire `P` identified by an isometry `U : P → X ⊗ Y` (onto the range of `E = U U^*`) with the product, in the form

  `(1_Z ⊗ U) c_P = (c_X ⊗ 1_Y)(1_X ⊗ c_Y)(U ⊗ 1_Z)`.

With `c_P` unitary this carries `E ⊗ 1_Z` onto `1_Z ⊗ E` (`successivePass_balance`), and gives
`c_P (U^* ⊗ 1) = (1 ⊗ U^*)(c_X ⊗ 1)(1 ⊗ c_Y)` on all inputs (`successivePass_adj`). So a map `m^♮ : P → X'` with
`c_{X'} (m^♮ ⊗ 1) = (1 ⊗ m^♮) c_P` gives, for `m̲ = m^♮ U^*` (zero on the orthogonal complement of `E`), the passage
equation `c_{X'} (m̲ ⊗ 1) = (1 ⊗ m̲)(c_X ⊗ 1)(1 ⊗ c_Y)` of (15.abstractpass) (`productMap_pass`), and the same for the
inverse passages (`productMap_pass_inv`).

For the unit: a map `u : 𝒪 → X` with `c (u ⊗ 1) = (1 ⊗ u) P_Z`, `P_Z` a passage of the list through `Z` that carries
its unit across, gives `c (u̲ ⊗ y) = y ⊗ u̲` for `u̲ = u(𝟙)` (`unit_pass_of_lift`), and `a(α) = u(α)` commutes with the
passages (`unitMap_pass`); if `m̲ (u ⊗ u) = u μ`, `μ` the entrywise product, `a` is a homomorphism (`unitMap_mul`).

* `successivePass`: `(c_X ⊗ 1_Y)(1_X ⊗ c_Y) : (X ⊗ Y) ⊗ Z → Z ⊗ (X ⊗ Y)`;
* `successivePass_adj_mul`, `successivePass_mul_adj`: it is unitary;
* `successivePass_balance`, `successivePass_adj`, `productMap_pass`, `productMap_pass_inv`;
* `listEntryProduct`, `unit_pass_of_lift`, `unitMap_pass`, `unitMap_mul`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Pair

variable {X Y Z W X' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype W] [DecidableEq W] [Fintype X'] [DecidableEq X']

/-- **Two passages one after the other**: `(c_X ⊗ 1_Y)(1_X ⊗ c_Y) : (X ⊗ Y) ⊗ Z → Z ⊗ (X ⊗ Y)`. -/
def successivePass (cX : Matrix (Z × X) (X × Z) ℂ) (cY : Matrix (Z × Y) (Y × Z) ℂ) :
    Matrix (Z × (X × Y)) ((X × Y) × Z) ℂ :=
  (cX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Z X Y).symm (Equiv.prodAssoc X Z Y).symm *
    ((1 : Matrix X X ℂ) ⊗ₖ cY).submatrix id (Equiv.prodAssoc X Y Z)

theorem successivePass_adj_mul {cX : Matrix (Z × X) (X × Z) ℂ} {cY : Matrix (Z × Y) (Y × Z) ℂ} (hX : cXᴴ * cX = 1)
    (hY : cYᴴ * cY = 1) : (successivePass cX cY)ᴴ * successivePass cX cY = 1 := by
  set S1 := (cX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Z X Y).symm (Equiv.prodAssoc X Z Y).symm with hS1
  set S2 := ((1 : Matrix X X ℂ) ⊗ₖ cY).submatrix (Equiv.refl _) (Equiv.prodAssoc X Y Z) with hS2
  have hp : successivePass cX cY = S1 * S2 := rfl
  have h1 : S1ᴴ * S1 = 1 := by
    rw [hS1, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, hX, Matrix.mul_one, one_kronecker_one, Matrix.submatrix_one_equiv]
  have h2 : S2ᴴ * S2 = 1 := by
    rw [hS2, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, hY, Matrix.mul_one, one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [hp, conjTranspose_mul, show S2ᴴ * S1ᴴ * (S1 * S2) = S2ᴴ * (S1ᴴ * S1) * S2 by simp only [Matrix.mul_assoc],
    h1, Matrix.mul_one, h2]

theorem successivePass_mul_adj {cX : Matrix (Z × X) (X × Z) ℂ} {cY : Matrix (Z × Y) (Y × Z) ℂ} (hX : cX * cXᴴ = 1)
    (hY : cY * cYᴴ = 1) : successivePass cX cY * (successivePass cX cY)ᴴ = 1 := by
  set S1 := (cX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Z X Y).symm (Equiv.prodAssoc X Z Y).symm with hS1
  set S2 := ((1 : Matrix X X ℂ) ⊗ₖ cY).submatrix (Equiv.refl _) (Equiv.prodAssoc X Y Z) with hS2
  have hp : successivePass cX cY = S1 * S2 := rfl
  have h1 : S1 * S1ᴴ = 1 := by
    rw [hS1, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, hX, Matrix.mul_one, one_kronecker_one, Matrix.submatrix_one_equiv]
  have h2 : S2 * S2ᴴ = 1 := by
    rw [hS2, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, hY, Matrix.mul_one, one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [hp, conjTranspose_mul, show S1 * S2 * (S2ᴴ * S1ᴴ) = S1 * (S2 * S2ᴴ) * S1ᴴ by simp only [Matrix.mul_assoc],
    h2, Matrix.mul_one, h1]

variable {cX : Matrix (Z × X) (X × Z) ℂ} {cY : Matrix (Z × Y) (Y × Z) ℂ} {cP : Matrix (Z × W) (W × Z) ℂ}
  {U : Matrix (X × Y) W ℂ}

/-- **The product passage carries the projection onto the product**: from
`(1 ⊗ U) c_P = (c_X ⊗ 1)(1 ⊗ c_Y)(U ⊗ 1)` and unitarity, `(c_X ⊗ 1)(1 ⊗ c_Y)(E ⊗ 1) = (1 ⊗ E)(c_X ⊗ 1)(1 ⊗ c_Y)`,
`E = U U^*`. -/
theorem successivePass_balance
    (hZ : ((1 : Matrix Z Z ℂ) ⊗ₖ U) * cP = successivePass cX cY * (U ⊗ₖ (1 : Matrix Z Z ℂ)))
    (hP : cP * cPᴴ = 1) (hPp : (successivePass cX cY)ᴴ * successivePass cX cY = 1) :
    successivePass cX cY * ((U * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ (U * Uᴴ)) * successivePass cX cY := by
  have e : successivePass cX cY * ((U * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * (successivePass cX cY)ᴴ =
      (1 : Matrix Z Z ℂ) ⊗ₖ (U * Uᴴ) := by
    have k : (U * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ) = (U ⊗ₖ (1 : Matrix Z Z ℂ)) * (U ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    have h1 : successivePass cX cY * ((U * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * (successivePass cX cY)ᴴ =
        (successivePass cX cY * (U ⊗ₖ (1 : Matrix Z Z ℂ))) * (successivePass cX cY * (U ⊗ₖ (1 : Matrix Z Z ℂ)))ᴴ := by
      rw [k, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, ← hZ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc cP, hP, Matrix.one_mul,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  calc successivePass cX cY * ((U * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ))
      = successivePass cX cY * ((U * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * ((successivePass cX cY)ᴴ * successivePass cX cY) := by
        rw [hPp, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, e]

/-- **The product passage read back through `U^*`**: `c_P (U^* ⊗ 1) = (1 ⊗ U^*)(c_X ⊗ 1)(1 ⊗ c_Y)` on all inputs. -/
theorem successivePass_adj (hU : Uᴴ * U = 1)
    (hZ : ((1 : Matrix Z Z ℂ) ⊗ₖ U) * cP = successivePass cX cY * (U ⊗ₖ (1 : Matrix Z Z ℂ)))
    (hP : cP * cPᴴ = 1) (hPp : (successivePass cX cY)ᴴ * successivePass cX cY = 1) :
    cP * (Uᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ Uᴴ) * successivePass cX cY := by
  have hB := successivePass_balance hZ hP hPp
  have hc : cP = ((1 : Matrix Z Z ℂ) ⊗ₖ Uᴴ) * (successivePass cX cY * (U ⊗ₖ (1 : Matrix Z Z ℂ))) := by
    rw [← hZ, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hU, one_kronecker_one, Matrix.one_mul]
  have hUE : Uᴴ * (U * Uᴴ) = Uᴴ := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc cP * (Uᴴ ⊗ₖ (1 : Matrix Z Z ℂ))
      = ((1 : Matrix Z Z ℂ) ⊗ₖ Uᴴ) * (successivePass cX cY * ((U * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ))) := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    _ = ((1 : Matrix Z Z ℂ) ⊗ₖ (Uᴴ * (U * Uᴴ))) * successivePass cX cY := by
        rw [hB, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by rw [hUE]

/-- **(15.abstractpass) for a product**: a map `m^♮ : P → X'` with `c_{X'} (m^♮ ⊗ 1) = (1 ⊗ m^♮) c_P` gives, for
`m̲ = m^♮ U^*`, `c_{X'} (m̲ ⊗ 1) = (1 ⊗ m̲)(c_X ⊗ 1)(1 ⊗ c_Y)`. -/
theorem productMap_pass (hU : Uᴴ * U = 1)
    (hZ : ((1 : Matrix Z Z ℂ) ⊗ₖ U) * cP = successivePass cX cY * (U ⊗ₖ (1 : Matrix Z Z ℂ)))
    (hP : cP * cPᴴ = 1) (hPp : (successivePass cX cY)ᴴ * successivePass cX cY = 1)
    (cX' : Matrix (Z × X') (X' × Z) ℂ) (ml : Matrix X' W ℂ)
    (hm : cX' * (ml ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ ml) * cP) :
    cX' * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ (ml * Uᴴ)) * successivePass cX cY := by
  calc cX' * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ))
      = cX' * (ml ⊗ₖ (1 : Matrix Z Z ℂ)) * (Uᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    _ = ((1 : Matrix Z Z ℂ) ⊗ₖ ml) * (cP * (Uᴴ ⊗ₖ (1 : Matrix Z Z ℂ))) := by rw [hm, Matrix.mul_assoc]
    _ = _ := by rw [successivePass_adj hU hZ hP hPp, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

/-- **(15.abstractpass) for a product, the inverse passages**: with `c_{X'}` unitary and `c_X`, `c_Y` coisometric,
`(m̲ ⊗ 1)((c_X ⊗ 1)(1 ⊗ c_Y))^* = c_{X'}^* (1 ⊗ m̲)`. -/
theorem productMap_pass_inv (hU : Uᴴ * U = 1)
    (hZ : ((1 : Matrix Z Z ℂ) ⊗ₖ U) * cP = successivePass cX cY * (U ⊗ₖ (1 : Matrix Z Z ℂ)))
    (hP : cP * cPᴴ = 1) (hPp : (successivePass cX cY)ᴴ * successivePass cX cY = 1)
    (hPp' : successivePass cX cY * (successivePass cX cY)ᴴ = 1)
    (cX' : Matrix (Z × X') (X' × Z) ℂ) (hX' : cX'ᴴ * cX' = 1) (ml : Matrix X' W ℂ)
    (hm : cX' * (ml ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ ml) * cP) :
    ((ml * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * (successivePass cX cY)ᴴ = cX'ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (ml * Uᴴ)) := by
  have h := productMap_pass hU hZ hP hPp cX' ml hm
  calc ((ml * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * (successivePass cX cY)ᴴ
      = cX'ᴴ * (cX' * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Z Z ℂ))) * (successivePass cX cY)ᴴ := by
        rw [← Matrix.mul_assoc, hX', Matrix.one_mul]
    _ = _ := by rw [h, Matrix.mul_assoc, Matrix.mul_assoc, hPp', Matrix.mul_one]

end Pair

section Unit

variable {X Z G : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype G] [DecidableEq G]

/-- **The entrywise product** `μ : 𝒪 ⊗ 𝒪 → 𝒪`, `e_a ⊗ e_b ↦ δ_{ab} e_a`. -/
def listEntryProduct (G : Type) [DecidableEq G] : Matrix G (G × G) ℂ :=
  Matrix.of fun g p => if p.1 = g ∧ p.2 = g then 1 else 0

/-- **The map `a = u` commutes with the passages**: `c (a(α) ⊗ y) = (1 ⊗ a) P_Z (α ⊗ y)`. -/
theorem unitMap_pass (c : Matrix (Z × X) (X × Z) ℂ) (u : Matrix X G ℂ) (PZ : Matrix (Z × G) (G × Z) ℂ)
    (hu : c * (u ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ u) * PZ) (α : G → ℂ) (y : Z → ℂ) :
    c *ᵥ (fun p => (u *ᵥ α) p.1 * y p.2) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ u) *ᵥ (PZ *ᵥ fun p => α p.1 * y p.2) := by
  rw [show (fun p : X × Z => (u *ᵥ α) p.1 * y p.2) = (u ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ fun p => α p.1 * y p.2 by
    rw [kron_mulVec_prod, Matrix.one_mulVec], Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec]

/-- **The unit passes**: for `P_Z` carrying the unit of the list across, `c (u̲ ⊗ y) = y ⊗ u̲`, `u̲ = u(𝟙)`. -/
theorem unit_pass_of_lift (c : Matrix (Z × X) (X × Z) ℂ) (u : Matrix X G ℂ) (PZ : Matrix (Z × G) (G × Z) ℂ)
    (hu : c * (u ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ u) * PZ) (hPZ : UnitAcross PZ) (y : Z → ℂ) :
    c *ᵥ (fun p => (u *ᵥ fun _ => 1) p.1 * y p.2) = fun p => y p.1 * (u *ᵥ fun _ => 1) p.2 := by
  rw [unitMap_pass c u PZ hu]
  have e : (PZ *ᵥ fun p : G × Z => (1 : ℂ) * y p.2) = fun p => y p.1 := by
    funext ⟨z, g⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, one_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have h : ∀ z', ∑ a, PZ (z, g) (a, z') = if z = z' then 1 else 0 := fun z' => hPZ z g z'
    simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [e, show (fun p : Z × G => y p.1) = fun p => y p.1 * (fun _ : G => (1 : ℂ)) p.2 by funext p; simp]
  exact (kron_mulVec_prod (1 : Matrix Z Z ℂ) u y (fun _ => (1 : ℂ))).trans (by rw [Matrix.one_mulVec])

/-- **`a` is a homomorphism for the entrywise product**: if `m̲ (u ⊗ u) = u μ` then
`m̲ (a(α) ⊗ a(β)) = a(α β)`. -/
theorem unitMap_mul (mb : Matrix X (X × X) ℂ) (u : Matrix X G ℂ)
    (hmu : mb * (u ⊗ₖ u) = u * listEntryProduct G) (α β : G → ℂ) :
    mb *ᵥ (fun p => (u *ᵥ α) p.1 * (u *ᵥ β) p.2) = u *ᵥ fun g => α g * β g := by
  have e1 : (fun p : X × X => (u *ᵥ α) p.1 * (u *ᵥ β) p.2) = (u ⊗ₖ u) *ᵥ fun p => α p.1 * β p.2 :=
    (kron_mulVec_prod u u α β).symm
  have e2 : (listEntryProduct G *ᵥ fun p : G × G => α p.1 * β p.2) = fun g => α g * β g := by
    funext g
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, listEntryProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single g (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e1, Matrix.mulVec_mulVec, hmu, ← Matrix.mulVec_mulVec, e2]

end Unit

end SymPlGH.Paper.Section15Steps
