module

public import SymPlGH.Paper.Section15StepsBundlesThreeYBAlgebra
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsLiftsCalculusSums

@[expose] public section
/-!
# Section 15.11, Lemma 15.49 ((10e)): three lifts satisfy the Yang–Baxter relation; the symmetric calculus

The passage `c_{X,Z}` of a lift through a lift `Z^♮`, read through the realisation `ρ_Z` of the third lift, is the passage
through its string, `(ρ_Z ⊗ 1) c_{X,Z} = R_{X,T_Z} (1 ⊗ ρ_Z)` (by (L4), `liftCross_compress_eq`). So the Yang–Baxter
relation of three lifts follows from that of `c_{X,Y}` with the passages through the string `T_Z` (15.liftyb) and
`ρ_Z^* ρ_Z = ν_Z 1`.

* `ybStep_s1`, `ybStep_s2`, `ybStep_s3`, `ybStep_t2`, `kron_one_assoc_comm`: the rearrangements.
* `yb_three_of_compress`: the Yang–Baxter relation of three passages from the compressions by a realisation.
* `liftCross_compress_eq`, `liftCross_yb_three_of`.
* `Corner.bothSides_liftCross_yb_three`: **Lemma 15.49, the Yang–Baxter relation of three lifts**.
* `Corner.LiftPt`, `Corner.IsLiftedMap`, `Corner.ptCross`: a lift at a place, the lifted maps of `𝔉₀` between two lifts at
  the same place, and the passage `c_{X,Y}` read through the realisation of the second lift.
* `Corner.liftCalc`: the calculus of any family of lifts at places, with these maps and passages.
* `Corner.bothSides_symmetricCalculus` (`Corner.lemma_15_49`): **Lemma 15.49, second sentence**: the lifts at all places,
  with the lifted maps and these passages, are a symmetric calculus of bimodules over the list algebra
  (`LiftCalculus.LiftCalc.IsSymmetricCalculus`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {A B Zt S : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Zt] [DecidableEq Zt]
  [Fintype S] [DecidableEq S]

theorem ybStep_s1 (cBZ : Matrix (Zt × B) (B × Zt) ℂ) (RB : Matrix (S × B) (B × S) ℂ) (z : Matrix S Zt ℂ)
    (hB : (z ⊗ₖ (1 : Matrix B B ℂ)) * cBZ = RB * ((1 : Matrix B B ℂ) ⊗ₖ z)) :
    (z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)) * (cBZ ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc Zt B A).symm id =
      (RB ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc S B A).symm id *
        (((1 : Matrix B B ℂ) ⊗ₖ z) ⊗ₖ (1 : Matrix A A ℂ)) := by
  have e := congrArg (fun X => X ⊗ₖ (1 : Matrix A A ℂ)) hB
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one] at e
  ext ⟨t, b, a⟩ ⟨⟨b0, zz⟩, a0⟩
  have e' := congrFun (congrFun e ((t, b), a)) ((b0, zz), a0)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id] at e' ⊢
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero] at e' ⊢
  by_cases ha : a = a0
  · subst ha
    simp only [Prod.mk.injEq, and_true, ite_true] at e' ⊢
    rw [Finset.sum_comm] at e' ⊢
    simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using e'
  · simp [ha]

theorem ybStep_s2 (cAZ : Matrix (Zt × A) (A × Zt) ℂ) (RA : Matrix (S × A) (A × S) ℂ) (z : Matrix S Zt ℂ)
    (hA : (z ⊗ₖ (1 : Matrix A A ℂ)) * cAZ = RA * ((1 : Matrix A A ℂ) ⊗ₖ z)) :
    (((1 : Matrix B B ℂ) ⊗ₖ z) ⊗ₖ (1 : Matrix A A ℂ)) *
        ((1 : Matrix B B ℂ) ⊗ₖ cAZ).submatrix (Equiv.prodAssoc B Zt A) (Equiv.prodAssoc B A Zt) =
      ((1 : Matrix B B ℂ) ⊗ₖ RA).submatrix (Equiv.prodAssoc B S A) (Equiv.prodAssoc B A S) *
        ((1 : Matrix (B × A) (B × A) ℂ) ⊗ₖ z) := by
  ext ⟨⟨b, t⟩, a⟩ ⟨⟨b0, a0⟩, zz⟩
  have e' := congrFun (congrFun hA (t, a)) (a0, zz)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, id] at e' ⊢
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e' ⊢
  by_cases lcHb : b = b0
  · subst lcHb
    simp only [Prod.mk.injEq, true_and, ite_true] at e' ⊢
    simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using e'
  · simp [lcHb, Ne.symm lcHb, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem ybStep_s3 (cAB : Matrix (B × A) (A × B) ℂ) (z : Matrix S Zt ℂ) :
    ((1 : Matrix (B × A) (B × A) ℂ) ⊗ₖ z) *
        (cAB ⊗ₖ (1 : Matrix Zt Zt ℂ)).submatrix id (Equiv.prodAssoc A B Zt).symm =
      (cAB ⊗ₖ (1 : Matrix S S ℂ)).submatrix id (Equiv.prodAssoc A B S).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ z)) := by
  ext ⟨⟨b, a⟩, t⟩ ⟨a0, b0, zz⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Prod.mk.injEq, ite_and, mul_comm]

theorem ybStep_t2 (cAZ : Matrix (Zt × A) (A × Zt) ℂ) (RA : Matrix (S × A) (A × S) ℂ) (z : Matrix S Zt ℂ)
    (hA : (z ⊗ₖ (1 : Matrix A A ℂ)) * cAZ = RA * ((1 : Matrix A A ℂ) ⊗ₖ z)) :
    (z ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) *
        (cAZ ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc Zt A B).symm (Equiv.prodAssoc A Zt B).symm =
      (RA ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ (z ⊗ₖ (1 : Matrix B B ℂ))) := by
  ext ⟨t, a, b⟩ ⟨a0, zz, b0⟩
  have e' := congrFun (congrFun hA (t, a)) (a0, zz)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id] at e' ⊢
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e' ⊢
  by_cases lcHb : b = b0
  · subst lcHb
    simp only [Prod.mk.injEq, and_true, ite_true] at e' ⊢
    simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using e'
  · simp [lcHb]

/-- **The Yang–Baxter relation of three passages from the compressions by a realisation of the third**: let `R_A`, `R_B`
be passages of `A`, `B` through `S`, `z : Z → S` with `z^* z = ν 1`, `ν ≠ 0`, and `c_{A,Z}`, `c_{B,Z}` passages through
`Z` read through `z` as the passages through `S`: `(z ⊗ 1) c_{A,Z} = R_A (1 ⊗ z)`. If `c_{A,B}`, `R_A`, `R_B` satisfy the
Yang–Baxter relation on a domain `dom_S`, and `1 ⊗ 1 ⊗ z` carries the domain `dom_Z` into `dom_S`, then `c_{A,B}`,
`c_{A,Z}`, `c_{B,Z}` satisfy the Yang–Baxter relation on `dom_Z`. -/
theorem yb_three_of_compress (cAB : Matrix (B × A) (A × B) ℂ) (cAZ : Matrix (Zt × A) (A × Zt) ℂ)
    (cBZ : Matrix (Zt × B) (B × Zt) ℂ) (RA : Matrix (S × A) (A × S) ℂ) (RB : Matrix (S × B) (B × S) ℂ)
    (z : Matrix S Zt ℂ) (ν : ℂ) (domS : Matrix (A × (B × S)) (A × (B × S)) ℂ)
    (domZ : Matrix (A × (B × Zt)) (A × (B × Zt)) ℂ)
    (hA : (z ⊗ₖ (1 : Matrix A A ℂ)) * cAZ = RA * ((1 : Matrix A A ℂ) ⊗ₖ z))
    (hB : (z ⊗ₖ (1 : Matrix B B ℂ)) * cBZ = RB * ((1 : Matrix B B ℂ) ⊗ₖ z))
    (hdom : ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ z)) * domZ =
      domS * ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ z)))
    (hT : (RB ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc S B A).symm id *
        ((1 : Matrix B B ℂ) ⊗ₖ RA).submatrix (Equiv.prodAssoc B S A) (Equiv.prodAssoc B A S) *
        (cAB ⊗ₖ (1 : Matrix S S ℂ)).submatrix id (Equiv.prodAssoc A B S).symm * domS =
      ((1 : Matrix S S ℂ) ⊗ₖ cAB) *
        (RA ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ RB) * domS)
    (hz : zᴴ * z = ν • 1) (hν : ν ≠ 0) :
    (cBZ ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc Zt B A).symm id *
        ((1 : Matrix B B ℂ) ⊗ₖ cAZ).submatrix (Equiv.prodAssoc B Zt A) (Equiv.prodAssoc B A Zt) *
        (cAB ⊗ₖ (1 : Matrix Zt Zt ℂ)).submatrix id (Equiv.prodAssoc A B Zt).symm * domZ =
      ((1 : Matrix Zt Zt ℂ) ⊗ₖ cAB) *
        (cAZ ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc Zt A B).symm (Equiv.prodAssoc A Zt B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ cBZ) * domZ := by
  set W := (1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ z) with hW
  have hi : (z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)) *
      ((cBZ ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc Zt B A).symm id *
        ((1 : Matrix B B ℂ) ⊗ₖ cAZ).submatrix (Equiv.prodAssoc B Zt A) (Equiv.prodAssoc B A Zt) *
        (cAB ⊗ₖ (1 : Matrix Zt Zt ℂ)).submatrix id (Equiv.prodAssoc A B Zt).symm) =
      (RB ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc S B A).symm id *
        ((1 : Matrix B B ℂ) ⊗ₖ RA).submatrix (Equiv.prodAssoc B S A) (Equiv.prodAssoc B A S) *
        (cAB ⊗ₖ (1 : Matrix S S ℂ)).submatrix id (Equiv.prodAssoc A B S).symm * W := by
    simp only [← Matrix.mul_assoc]
    rw [ybStep_s1 cBZ RB z hB, Matrix.mul_assoc _ (((1 : Matrix B B ℂ) ⊗ₖ z) ⊗ₖ (1 : Matrix A A ℂ)),
      ybStep_s2 cAZ RA z hA, ← Matrix.mul_assoc, Matrix.mul_assoc _ ((1 : Matrix (B × A) (B × A) ℂ) ⊗ₖ z),
      ybStep_s3 cAB z, ← Matrix.mul_assoc]
  have hii : (z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)) *
      (((1 : Matrix Zt Zt ℂ) ⊗ₖ cAB) *
        (cAZ ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc Zt A B).symm (Equiv.prodAssoc A Zt B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ cBZ)) =
      ((1 : Matrix S S ℂ) ⊗ₖ cAB) *
        (RA ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ RB) * W := by
    have t1 : (z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)) * ((1 : Matrix Zt Zt ℂ) ⊗ₖ cAB) =
        ((1 : Matrix S S ℂ) ⊗ₖ cAB) * (z ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
    have t3 : ((1 : Matrix A A ℂ) ⊗ₖ (z ⊗ₖ (1 : Matrix B B ℂ))) * ((1 : Matrix A A ℂ) ⊗ₖ cBZ) =
        ((1 : Matrix A A ℂ) ⊗ₖ RB) * W := by
      rw [hW, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hB]
    simp only [← Matrix.mul_assoc]
    rw [t1, Matrix.mul_assoc _ (z ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)), ybStep_t2 cAZ RA z hA, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ ((1 : Matrix A A ℂ) ⊗ₖ (z ⊗ₖ (1 : Matrix B B ℂ))), t3, ← Matrix.mul_assoc]
  have key : (z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)) *
      ((cBZ ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc Zt B A).symm id *
        ((1 : Matrix B B ℂ) ⊗ₖ cAZ).submatrix (Equiv.prodAssoc B Zt A) (Equiv.prodAssoc B A Zt) *
        (cAB ⊗ₖ (1 : Matrix Zt Zt ℂ)).submatrix id (Equiv.prodAssoc A B Zt).symm * domZ) =
      (z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)) *
      (((1 : Matrix Zt Zt ℂ) ⊗ₖ cAB) *
        (cAZ ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc Zt A B).symm (Equiv.prodAssoc A Zt B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ cBZ) * domZ) := by
    rw [← Matrix.mul_assoc, hi, Matrix.mul_assoc _ W, hdom, ← Matrix.mul_assoc, hT, Matrix.mul_assoc _ domS W,
      ← hdom, ← Matrix.mul_assoc, ← hii, Matrix.mul_assoc]
  have hZ : (z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ))ᴴ * (z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)) = ν • 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hz, Matrix.mul_one,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have k2 := congrArg (fun X => (z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ))ᴴ * X) key
  simp only [← Matrix.mul_assoc _ (z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ))] at k2
  rw [hZ, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at k2
  simpa only [Matrix.mul_assoc] using smul_right_injective _ hν k2

end Generic

theorem kron_one_assoc_comm {A B S Zt : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype S]
    [DecidableEq S] [Fintype Zt] [DecidableEq Zt] (Xm : Matrix (A × B) (A × B) ℂ) (z : Matrix S Zt ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ z)) *
        (Xm ⊗ₖ (1 : Matrix Zt Zt ℂ)).submatrix (Equiv.prodAssoc A B Zt).symm (Equiv.prodAssoc A B Zt).symm =
      (Xm ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc A B S).symm (Equiv.prodAssoc A B S).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ z)) := by
  ext ⟨a, b, t⟩ ⟨a0, b0, zz⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Prod.mk.injEq, ite_and, mul_comm]

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}

/-- **The passage through a lift, read through its realisation, is the passage through the string** (by (L4)):
`(ρ_Y ⊗ 1) c_{X,Y} = R_{X,T_Y} (1 ⊗ ρ_Y)`. -/
theorem liftCross_compress_eq {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo]
    [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
      (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (pc := pc) Xo cX) (Y₂ : PlaceLift (pc := pc') Yo cY) (hL4 : rule_L4 Y₁) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (h : IsRealisation Y₂ n ρ ν) :
    (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * liftCross Y₁ Y₂ n ρ ν =
      Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) := by
  have hE := relRule_realisation hL4 h
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h.1
  have hEρ : ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * ρ = ρ := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, h.2.1, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hν,
      one_smul]
  unfold relRule at hE
  calc (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * liftCross Y₁ Y₂ n ρ ν
      = (((ν : ℂ)⁻¹ • (ρ * ρᴴ)) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * Y₁.R (realPow n) *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) := by
        unfold liftCross
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul]
    _ = Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ((ν : ℂ)⁻¹ • (ρ * ρᴴ))) *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) := by rw [hE]
    _ = Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEρ]

/-- **The Yang–Baxter relation of three lifts, from their realisations** (Lemma 15.49): for lifts `X^♮`, `Y^♮`, `Z^♮`
with (L4) for the first two, a realisation `ρ_Z` of the third, a realisation `ρ_Y` of the second, and the Yang–Baxter
relation of `c_{X,Y}` with the passages through the string `T_Z`, the passages `c_{X,Y}`, `c_{X,Z}`, `c_{Y,Z}` satisfy
the Yang–Baxter relation on `X^♮ ⊗_𝒩 Y^♮ ⊗_𝒩 Z^♮`. -/
theorem liftCross_yb_three_of {pc pc' pc'' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo Zo : Type} [Fintype Xo]
    [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo] [Fintype Zo] [DecidableEq Zo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
      (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cZ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Zo)
      (Zo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (pc := pc) Xo cX) (Y₂ : PlaceLift (pc := pc') Yo cY) (Y₃ : PlaceLift (pc := pc'') Zo cZ)
    (hL4₁ : rule_L4 Y₁) (hL4₂ : rule_L4 Y₂) (n₂ : ℕ)
    (ρ₂ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₂)) Y₂.Λ.L ℂ) (ν₂ : ℝ) (n₃ : ℕ)
    (ρ₃ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃)) Y₃.Λ.L ℂ) (ν₃ : ℝ)
    (h₃ : IsRealisation Y₃ n₃ ρ₃ ν₃)
    (hT : (Y₂.R (realPow n₃) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix
          (Equiv.prodAssoc (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃)) Y₂.Λ.L Y₁.Λ.L).symm id *
        ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.R (realPow n₃)).submatrix
          (Equiv.prodAssoc Y₂.Λ.L (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃)) Y₁.Λ.L)
          (Equiv.prodAssoc Y₂.Λ.L Y₁.Λ.L (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃))) *
        (liftCross Y₁ Y₂ n₂ ρ₂ ν₂ ⊗ₖ
          (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃))
            (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃)) ℂ)).submatrix id
          (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃))).symm *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ
          (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃))
            (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃)) ℂ)).submatrix
          (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃))).symm
          (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃))).symm *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ
          balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q (realPow n₃)) (shoreFamily M) sort))) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃))
          (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃)) ℂ) ⊗ₖ liftCross Y₁ Y₂ n₂ ρ₂ ν₂) *
        (Y₁.R (realPow n₃) ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix
          (Equiv.prodAssoc (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃)) Y₁.Λ.L Y₂.Λ.L).symm
          (Equiv.prodAssoc Y₁.Λ.L (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃)) Y₂.Λ.L).symm *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.R (realPow n₃)) *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ
          (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃))
            (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃)) ℂ)).submatrix
          (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃))).symm
          (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n₃))).symm *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ
          balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q (realPow n₃)) (shoreFamily M) sort)))) :
    (liftCross Y₂ Y₃ n₃ ρ₃ ν₃ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix
          (Equiv.prodAssoc Y₃.Λ.L Y₂.Λ.L Y₁.Λ.L).symm id *
        ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ liftCross Y₁ Y₃ n₃ ρ₃ ν₃).submatrix
          (Equiv.prodAssoc Y₂.Λ.L Y₃.Λ.L Y₁.Λ.L) (Equiv.prodAssoc Y₂.Λ.L Y₁.Λ.L Y₃.Λ.L) *
        (liftCross Y₁ Y₂ n₂ ρ₂ ν₂ ⊗ₖ (1 : Matrix Y₃.Λ.L Y₃.Λ.L ℂ)).submatrix id
          (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix Y₃.Λ.L Y₃.Λ.L ℂ)).submatrix
            (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r Y₃.Λ.bim.l)) =
      ((1 : Matrix Y₃.Λ.L Y₃.Λ.L ℂ) ⊗ₖ liftCross Y₁ Y₂ n₂ ρ₂ ν₂) *
        (liftCross Y₁ Y₃ n₃ ρ₃ ν₃ ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix
          (Equiv.prodAssoc Y₃.Λ.L Y₁.Λ.L Y₂.Λ.L).symm (Equiv.prodAssoc Y₁.Λ.L Y₃.Λ.L Y₂.Λ.L).symm *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ liftCross Y₂ Y₃ n₃ ρ₃ ν₃) *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix Y₃.Λ.L Y₃.Λ.L ℂ)).submatrix
            (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r Y₃.Λ.bim.l)) := by
  have hν : ((ν₃ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h₃.1
  refine yb_three_of_compress _ _ _ _ _ ρ₃ (ν₃ : ℂ) _ _ (liftCross_compress_eq Y₁ Y₃ hL4₁ n₃ ρ₃ ν₃ h₃)
    (liftCross_compress_eq Y₂ Y₃ hL4₂ n₃ ρ₃ ν₃ h₃) ?_ hT h₃.2.1 hν
  have p2 : ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ ρ₃) * balanceWith sort Y₂.Λ.bim.r Y₃.Λ.bim.l =
      balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q (realPow n₃)) (shoreFamily M) sort) *
        ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ ρ₃) :=
    balanceWith_intertwine_right _ _ _ ρ₃ fun g => (h₃.2.2.1 (Pi.single g 1)).1
  rw [← Matrix.mul_assoc, kron_one_assoc_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    p2, Matrix.mul_kronecker_mul]

end Lifts

section Concrete

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

variable {N : ℕ} {sort : Fin (N + 1) → Bool}

include lxfer in
/-- **Lemma 15.49 ((10e)), the Yang–Baxter relation of three lifts**, at the passages of Lemma 15.39: for objects
`X`, `Y`, `Z` of grade zero lifted at any three places `c`, `c'`, `c''`, with the realisations read out of their strings
by the readouts at the places, the passages `c_{X,Y}`, `c_{X,Z}`, `c_{Y,Z}` satisfy
`(c_{Y,Z} ⊗ 1)(1 ⊗ c_{X,Z})(c_{X,Y} ⊗ 1) = (1 ⊗ c_{X,Y})(c_{X,Z} ⊗ 1)(1 ⊗ c_{Y,Z})` on `X^♮ ⊗_𝒩 Y^♮ ⊗_𝒩 Z^♮`. -/
theorem bothSides_liftCross_yb_three {pc pc' pc'' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (hpc' : IsPlace M sort pc') (hpc'' : IsPlace M sort pc'')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    {X'' : GradeZeroRange M d sort pc'' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc'' (padded T))}
    (Y₁ : Lifted X) (Y₂ : Lifted X') (Y₃ : Lifted X'') :
    let c₁₂ := liftCross Y₁ Y₂ (wordLen X'.word)
      (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
      (placeScale pair X'.word)
    let c₁₃ := liftCross Y₁ Y₃ (wordLen X''.word)
      (realOf (placeReadout M d sort pc'' (bothSidesFP M xfer roots conj keep positive d sort hpc'')) Y₃)
      (placeScale pair X''.word)
    let c₂₃ := liftCross Y₂ Y₃ (wordLen X''.word)
      (realOf (placeReadout M d sort pc'' (bothSidesFP M xfer roots conj keep positive d sort hpc'')) Y₃)
      (placeScale pair X''.word)
    let dom := (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix Y₃.Λ.L Y₃.Λ.L ℂ)).submatrix
        (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm *
      ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r Y₃.Λ.bim.l)
    (c₂₃ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix (Equiv.prodAssoc Y₃.Λ.L Y₂.Λ.L Y₁.Λ.L).symm id *
        ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ c₁₃).submatrix
          (Equiv.prodAssoc Y₂.Λ.L Y₃.Λ.L Y₁.Λ.L) (Equiv.prodAssoc Y₂.Λ.L Y₁.Λ.L Y₃.Λ.L) *
        (c₁₂ ⊗ₖ (1 : Matrix Y₃.Λ.L Y₃.Λ.L ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm * dom =
      ((1 : Matrix Y₃.Λ.L Y₃.Λ.L ℂ) ⊗ₖ c₁₂) *
        (c₁₃ ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix
          (Equiv.prodAssoc Y₃.Λ.L Y₁.Λ.L Y₂.Λ.L).symm (Equiv.prodAssoc Y₁.Λ.L Y₃.Λ.L Y₂.Λ.L).symm *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ c₂₃) * dom := by
  intro c₁₂ c₁₃ c₂₃ dom
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  have hu₂ := (bothSides_liftCross M lxfer xfer roots conj keep positive d hpc hpc' Y₁ Y₂).1
  have hu₃ := (bothSides_liftCross M lxfer xfer roots conj keep positive d hpc hpc'' Y₁ Y₃).1
  have hT := bothSides_liftYB M xfer roots conj keep positive d hR hC lxfer hpc hpc' Y₁ Y₂ hu₂
    (realPow (wordLen X''.word))
  exact liftCross_yb_three_of Y₁ Y₂ Y₃ (rule_L4_shore lxfer xfer roots conj keep positive hpc Y₁)
    (rule_L4_shore lxfer xfer roots conj keep positive hpc' Y₂) _ _ _ _ _ _ hu₃.1 hT

/-! ### The calculus of the lifts -/

/-- **A lift at a place** (Lemma 15.43(iv)) at the passages of Lemma 15.39: a place `c`, an object `X` of grade zero
and its lift `X^♮_c`. -/
structure LiftPt where
  pc : (shoreFamily M).Tup sort → ℂ
  hpc : IsPlace M sort pc
  X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))
  Y : Lifted X

/-- **The lifted maps** between two lifts at the same place: the lifts `f^♮` of the maps `f` of `𝔉₀`. -/
inductive IsLiftedMap : (Lp Q : LiftPt M xfer roots conj keep positive d (sort := sort)) →
    Matrix Q.Y.Λ.L Lp.Y.Λ.L ℂ → Prop
  | mk {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
      {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
      (Y : Lifted X) (Y₁ : Lifted X₁) (f : Matrix X₁.Xo X.Xo ℂ) (fl : Matrix Y₁.Λ.L Y.Λ.L ℂ) :
      F0Map X X₁ f → IsLiftOf Y Y₁ f fl → IsLiftedMap ⟨pc, hpc, X, Y⟩ ⟨pc, hpc, X₁, Y₁⟩ fl

/-- **The passage `c_{X,Y}` of one lift through another**, read through the realisation of the second lift. -/
def ptCross (Lp Q : LiftPt M xfer roots conj keep positive d (sort := sort)) :
    Matrix (Q.Y.Λ.L × Lp.Y.Λ.L) (Lp.Y.Λ.L × Q.Y.Λ.L) ℂ :=
  liftCross Lp.Y Q.Y (wordLen Q.X.word)
    (realOf (placeReadout M d sort Q.pc (bothSidesFP M xfer roots conj keep positive d sort Q.hpc)) Q.Y)
    (placeScale pair Q.X.word)

include lxfer in
theorem ptCross_laws (Lp Q : LiftPt M xfer roots conj keep positive d (sort := sort)) :
    (ptCross M xfer roots conj keep positive d Lp Q)ᴴ * ptCross M xfer roots conj keep positive d Lp Q =
        balanceWith sort Lp.Y.Λ.bim.r Q.Y.Λ.bim.l ∧
      ptCross M xfer roots conj keep positive d Lp Q * (ptCross M xfer roots conj keep positive d Lp Q)ᴴ =
        balanceWith sort Q.Y.Λ.bim.r Lp.Y.Λ.bim.l ∧
      ∀ η, ptCross M xfer roots conj keep positive d Lp Q * (Lp.Y.Λ.bim.l η ⊗ₖ (1 : Matrix Q.Y.Λ.L Q.Y.Λ.L ℂ)) =
          (Q.Y.Λ.bim.l η ⊗ₖ (1 : Matrix Lp.Y.Λ.L Lp.Y.Λ.L ℂ)) * ptCross M xfer roots conj keep positive d Lp Q ∧
        ptCross M xfer roots conj keep positive d Lp Q * ((1 : Matrix Lp.Y.Λ.L Lp.Y.Λ.L ℂ) ⊗ₖ Q.Y.Λ.bim.r η) =
          ((1 : Matrix Q.Y.Λ.L Q.Y.Λ.L ℂ) ⊗ₖ Lp.Y.Λ.bim.r η) * ptCross M xfer roots conj keep positive d Lp Q := by
  have h := bothSides_liftCross M lxfer xfer roots conj keep positive d Lp.hpc Q.hpc Lp.Y Q.Y
  obtain ⟨h1, h2, h3, -⟩ := h.2 h.1
  exact ⟨h1, h2, h3⟩

include lxfer in
theorem ptCross_inv (Lp Q : LiftPt M xfer roots conj keep positive d (sort := sort)) :
    ptCross M xfer roots conj keep positive d Q Lp * ptCross M xfer roots conj keep positive d Lp Q =
      balanceWith sort Lp.Y.Λ.bim.r Q.Y.Λ.bim.l := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  exact bothSides_liftCross_inverse_holds M lxfer xfer roots conj keep positive d Lp.hpc Q.hpc Lp.Y Q.Y Lp.hpc Q.hpc
    (bothSides_stringReadout M xfer roots conj keep positive d Lp.hpc
      (bothSides_lifts_exist M xfer roots conj keep positive d hR hC Lp.hpc).2)
    (bothSides_stringReadout M xfer roots conj keep positive d Q.hpc
      (bothSides_lifts_exist M xfer roots conj keep positive d hR hC Q.hpc).2)

include lxfer in
theorem ptCross_natural :
    ∀ (Q Q' : LiftPt M xfer roots conj keep positive d (sort := sort)) (fl : Matrix Q'.Y.Λ.L Q.Y.Λ.L ℂ),
      IsLiftedMap M xfer roots conj keep positive d Q Q' fl →
      ∀ Lp : LiftPt M xfer roots conj keep positive d (sort := sort),
      ptCross M xfer roots conj keep positive d Lp Q' * ((1 : Matrix Lp.Y.Λ.L Lp.Y.Λ.L ℂ) ⊗ₖ fl) =
        (fl ⊗ₖ (1 : Matrix Lp.Y.Λ.L Lp.Y.Λ.L ℂ)) * ptCross M xfer roots conj keep positive d Lp Q := by
  intro Q Q' fl h
  obtain ⟨hpc, Y, Y₁, f, fl, hF, hL⟩ := h
  intro Lp
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  simp only [ptCross]
  exact (bothSides_naturality_yb_core M lxfer xfer roots conj keep positive d hpc Lp.hpc Y Y₁ Lp.Y).2.1 hpc Lp.hpc
    (bothSides_stringReadout M xfer roots conj keep positive d hpc
      (bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc).2) f fl hF hL

theorem isLiftedMap_bimod :
    ∀ (Q Q' : LiftPt M xfer roots conj keep positive d (sort := sort)) (fl : Matrix Q'.Y.Λ.L Q.Y.Λ.L ℂ),
      IsLiftedMap M xfer roots conj keep positive d Q Q' fl → ∀ η,
      (fl * Q.Y.Λ.bim.l η = Q'.Y.Λ.bim.l η * fl ∧ fl * Q.Y.Λ.bim.r η = Q'.Y.Λ.bim.r η * fl) ∧
        (flᴴ * Q'.Y.Λ.bim.l η = Q.Y.Λ.bim.l η * flᴴ ∧ flᴴ * Q'.Y.Λ.bim.r η = Q.Y.Λ.bim.r η * flᴴ) := by
  intro Q Q' fl h η
  obtain ⟨hpc, Y, Y₁, f, fl, hF, hL⟩ := h
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  have hA := ((bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc Y Y₁).2.1 f fl hF hL).1
  exact ⟨hL.1 η, hA η⟩

include lxfer in
/-- **The calculus of a family of lifts at places**: the lifts, the lifted maps between lifts at the same place, and
the passages `c_{X,Y}`. -/
def liftCalc {ι : Type} (lift : ι → LiftPt M xfer roots conj keep positive d (sort := sort)) :
    LiftCalculus.LiftCalc (shoreFamily M) sort where
  A := { ι := ι
         L := fun i => (lift i).Y.Λ.L
         bim := fun i => (lift i).Y.Λ.bim
         bal_herm := fun i j => by
           rw [← (ptCross_laws M lxfer xfer roots conj keep positive d (lift i) (lift j)).1, Matrix.conjTranspose_mul,
             Matrix.conjTranspose_conjTranspose] }
  gen i j := {fl | IsLiftedMap M xfer roots conj keep positive d (lift i) (lift j) fl}
  gen_bimod {i j fl} h η := isLiftedMap_bimod M xfer roots conj keep positive d (lift i) (lift j) fl h η
  cross i j := ptCross M xfer roots conj keep positive d (lift i) (lift j)
  cross_left i j η := ((ptCross_laws M lxfer xfer roots conj keep positive d (lift i) (lift j)).2.2 η).1
  cross_right i j η := ((ptCross_laws M lxfer xfer roots conj keep positive d (lift i) (lift j)).2.2 η).2
  cross_iso i j := (ptCross_laws M lxfer xfer roots conj keep positive d (lift i) (lift j)).1
  cross_coiso i j := (ptCross_laws M lxfer xfer roots conj keep positive d (lift i) (lift j)).2.1
  cross_inv i j := ptCross_inv M lxfer xfer roots conj keep positive d (lift i) (lift j)
  cross_natural i {j j' fl} h := ptCross_natural M lxfer xfer roots conj keep positive d (lift j) (lift j') fl h (lift i)
  cross_yb i j k := bothSides_liftCross_yb_three M lxfer xfer roots conj keep positive d (lift i).hpc (lift j).hpc
    (lift k).hpc (lift i).Y (lift j).Y (lift k).Y

include lxfer in
/-- **Lemma 15.49, the symmetric calculus**: at the passages of Lemma 15.39, the lifts of the objects of grade zero at all
places, with the lifted maps and the passages `c_{X,Y}` (read through the realisations of the strings), are a symmetric
calculus of bimodules over the list algebra: each `c_{X,Y}` is a unitary from `X^♮ ⊗_𝒩 Y^♮` onto `Y^♮ ⊗_𝒩 X^♮` that
commutes with the two actions and carries both lifted units across (Lemma 15.47); `c_{Y,X} c_{X,Y} = 1`
(Lemma 15.49); the passages are natural for the lifted maps in either argument and satisfy the Yang–Baxter relation with
the passages through every string of legs; any three satisfy the Yang–Baxter relation; and for every family of lifts at
places, the calculus with these passages and the lifted maps as generators is a symmetric calculus in the sense of
Section 13.4 (`LiftCalculus.LiftCalc.IsSymmetricCalculus`): its wires, the ranges of the projections on the finite sums
of strings of the lifts, contain the empty string and are closed under strings, finite sums and ranges; the maps between
two wires form a finite-dimensional space with a faithful positive trace; the passage of any two wires is unitary and
inverse to the opposite passage, passes a string one wire after the other in either argument, commutes with all maps,
and is `c_{X,Y}` on two lifts. -/
theorem bothSides_symmetricCalculus :
    (∀ {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
      {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
      {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
      (Y₁ : Lifted X) (Y₂ : Lifted X'),
      IsUnitRealisation Y₂ (X'.inclᴴ *ᵥ fun _ => 1) (wordLen X'.word)
          (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
          (placeScale pair X'.word) ∧
        liftCross_statement Y₁ Y₂ (wordLen X'.word)
          (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
          (placeScale pair X'.word) ∧
        liftCross_inverse_statement (bothSidesFP M xfer roots conj keep positive d sort hpc)
          (bothSidesFP M xfer roots conj keep positive d sort hpc') Y₁ Y₂
          (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc))
          (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc'))
          (placeScale pair) (placeScale pair)) ∧
    (∀ {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
      {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
      {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
      (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X'),
      liftCross_natural_statement Y Y₁ Y₂ (wordLen X'.word)
          (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
          (placeScale pair X'.word) ∧
        liftCross_natural_right_statement (bothSidesFP M xfer roots conj keep positive d sort hpc)
          (bothSidesFP M xfer roots conj keep positive d sort hpc') Y Y₁ Y₂
          (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) ∧
        liftCross_yb_statement Y Y₂ (wordLen X'.word)
          (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
          (placeScale pair X'.word)) ∧
    (∀ {pc pc' pc'' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
      (hpc'' : IsPlace M sort pc'')
      {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
      {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
      {X'' : GradeZeroRange M d sort pc'' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc'' (padded T))}
      (Y₁ : Lifted X) (Y₂ : Lifted X') (Y₃ : Lifted X''),
      let c₁₂ := liftCross Y₁ Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word)
      let c₁₃ := liftCross Y₁ Y₃ (wordLen X''.word)
        (realOf (placeReadout M d sort pc'' (bothSidesFP M xfer roots conj keep positive d sort hpc'')) Y₃)
        (placeScale pair X''.word)
      let c₂₃ := liftCross Y₂ Y₃ (wordLen X''.word)
        (realOf (placeReadout M d sort pc'' (bothSidesFP M xfer roots conj keep positive d sort hpc'')) Y₃)
        (placeScale pair X''.word)
      let dom := (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix Y₃.Λ.L Y₃.Λ.L ℂ)).submatrix
          (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm *
        ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r Y₃.Λ.bim.l)
      (c₂₃ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)).submatrix (Equiv.prodAssoc Y₃.Λ.L Y₂.Λ.L Y₁.Λ.L).symm id *
          ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ c₁₃).submatrix
            (Equiv.prodAssoc Y₂.Λ.L Y₃.Λ.L Y₁.Λ.L) (Equiv.prodAssoc Y₂.Λ.L Y₁.Λ.L Y₃.Λ.L) *
          (c₁₂ ⊗ₖ (1 : Matrix Y₃.Λ.L Y₃.Λ.L ℂ)).submatrix id (Equiv.prodAssoc Y₁.Λ.L Y₂.Λ.L Y₃.Λ.L).symm * dom =
        ((1 : Matrix Y₃.Λ.L Y₃.Λ.L ℂ) ⊗ₖ c₁₂) *
          (c₁₃ ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)).submatrix
            (Equiv.prodAssoc Y₃.Λ.L Y₁.Λ.L Y₂.Λ.L).symm (Equiv.prodAssoc Y₁.Λ.L Y₃.Λ.L Y₂.Λ.L).symm *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ c₂₃) * dom) ∧
    (∀ {ι : Type} (lift : ι → LiftPt M xfer roots conj keep positive d (sort := sort)),
      (∀ i j, (liftCalc M lxfer xfer roots conj keep positive d lift).cross i j =
        ptCross M xfer roots conj keep positive d (lift i) (lift j)) ∧
      (∀ i j, (liftCalc M lxfer xfer roots conj keep positive d lift).gen i j =
        {fl | IsLiftedMap M xfer roots conj keep positive d (lift i) (lift j) fl}) ∧
      (liftCalc M lxfer xfer roots conj keep positive d lift).IsSymmetricCalculus) := by
  have hR := bothSides_capConcat_rows M xfer roots conj keep positive
  have hC := bothSides_capConcat_cols M xfer roots conj keep positive
  exact ⟨fun {pc pc'} hpc hpc' {X X'} Y₁ Y₂ => ⟨(bothSides_liftCross M lxfer xfer roots conj keep positive d hpc hpc' Y₁ Y₂).1,
      (bothSides_liftCross M lxfer xfer roots conj keep positive d hpc hpc' Y₁ Y₂).2,
      bothSides_liftCross_inverse_holds M lxfer xfer roots conj keep positive d hpc hpc' Y₁ Y₂⟩,
    fun {pc pc'} hpc hpc' {X X₁ X'} Y Y₁ Y₂ => bothSides_naturality_yb_core M lxfer xfer roots conj keep positive d hpc hpc' Y Y₁ Y₂,
    fun {pc pc' pc''} hpc hpc' hpc'' {X X' X''} Y₁ Y₂ Y₃ => bothSides_liftCross_yb_three M lxfer xfer roots conj keep positive d hpc hpc' hpc''
      Y₁ Y₂ Y₃,
    fun {ι} lift => ⟨fun _ _ => rfl, fun _ _ => rfl,
      LiftCalculus.LiftCalc.isSymmetricCalculus (liftCalc M lxfer xfer roots conj keep positive d lift)⟩⟩

/-- **Lemma 15.49** (second sentence). -/
alias lemma_15_49 := bothSides_symmetricCalculus

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
