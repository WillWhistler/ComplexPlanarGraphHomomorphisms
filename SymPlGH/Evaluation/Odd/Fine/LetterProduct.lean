module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorNat
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit
public import SymPlGH.Evaluation.Odd.Fine.OpenedLetter
public import SymPlGH.Evaluation.Odd.Chains.BalBim

/-!
# The product of an opened letter is the opened product through the tensor comparison (Section 15)

See Section 15.

* `openedMul_eq_jt`: the opened product `(m ⊗ μ)(1 ⊗ cᴴ ⊗ 1)` is `(1 ⊗ μ) J` with `J` the record's
  multiplication map;
* `OpenedLetterData.mF_eq_jt`: hence the corner product of an opened letter is `(1 ⊗ μ)` after the
  comparison of the openings;
* `letterMul_eq`: on a slot resolution, the product of the opened letter of a carrier with a natural
  product `μ` and unit `u`, as a Frobenius algebra of `BimCat`, is
  `carrierTensorIso.hom ≫ F(μ)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

section Generic

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The opened product is `(1 ⊗ μ)` after the multiplication map.** -/
theorem openedMul_eq_jt (laws : SpecialDaggerFrobeniusMatrix m η 1) (c : Matrix (Y × X) (X × Y) ℂ) (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    (μ : Matrix Y (Y × Y) ℂ) :
    openedMul m cᴴ μ = ((1 : Matrix X X ℂ) ⊗ₖ μ) *
      Record.jt (refRegAlgebra laws) (refPassageOf c cu cu') Y := by
  have hρ : ∀ z, Record.passRightAct (refRegAlgebra laws) (refPassageOf c cu cu') z =
      rightActM m cᴴ z := by
    intro z
    rw [rightActM_eq_conj m c cᴴ cu (inverse_productLaw m c cᴴ cu cu' passMul)]
    rfl
  ext ⟨i, y''⟩ ⟨⟨a, x⟩, ⟨t, x'⟩⟩
  simp only [openedMul, Record.jt, hρ, rightActM, Matrix.mul_apply, of_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Pi.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Generic

namespace OpenedLetterData

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws} (D : OpenedLetterData laws std hV hp)

/-- **The corner product of an opened letter is `(1 ⊗ μ)` after the comparison.** -/
theorem mF_eq_jt :
    D.mF = ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ D.μ) *
      ((Vᴴ ⊗ₖ (1 : Matrix (D.Y × D.Y) (D.Y × D.Y) ℂ)) *
        Record.jt (refRegAlgebra laws) (refPassageOf D.c D.cu D.cu') D.Y * (D.W ⊗ₖ D.W)) := by
  unfold mF N
  rw [openedMul_eq_jt laws D.c D.cu D.cu' D.passMul D.μ, W_adj]
  have e : (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ D.μ) =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ D.μ) * (Vᴴ ⊗ₖ (1 : Matrix (D.Y × D.Y) (D.Y × D.Y) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [← Matrix.mul_assoc, e]
  simp only [Matrix.mul_assoc]

end OpenedLetterData

/-- **A map of bimodules carries the unit columns of a vector to those of its image.** -/
theorem mat_comp_unitColumns {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K}
    {M N : BimCat Fr} (f : M ⟶ N) (ε : Matrix M.bim.ι Unit ℂ) :
    BimCat.mat f * unitColumns Fr M.bim ε = unitColumns Fr N.bim (BimCat.mat f * ε) := by
  ext q j
  have h : BimCat.mat f * (M.bim.left (Fr.b j) * ε) = N.bim.left (Fr.b j) * (BimCat.mat f * ε) := by
    rw [← Matrix.mul_assoc, f.left_comm, Matrix.mul_assoc]
  calc (BimCat.mat f * unitColumns Fr M.bim ε) q j = (BimCat.mat f * (M.bim.left (Fr.b j) * ε)) q () := by
        simp only [Matrix.mul_apply, unitColumns, of_apply]
    _ = _ := by rw [h]; rfl

/-- The opened unit vector: `(V ⊗ 1)^* (η ⊗ u) = (1 ⊗ u)((V^* η) ⊗ 1)`. -/
theorem unit_vec_eq {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Frames.CodeFamily σ}
    {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y]
    [DecidableEq Y] {r : ℕ} (V : Matrix (Fin k) (Fin r) ℂ) (u : Matrix Y Unit ℂ) :
    (V ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * columnTensor R.unitCol u =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ u) *
        ((Vᴴ * R.unitCol) ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix id (fun _ => ((), ())) := by
  ext ⟨i, y⟩ ⟨⟩
  rw [conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, columnTensor_apply,
    submatrix_apply, Matrix.one_apply, id, Fintype.univ_punit, Finset.sum_singleton]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

section Resolution

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
  {μ : Matrix Y (Y × Y) ℂ} {u : Matrix Y Unit ℂ} (hS : SpecialDaggerFrobeniusMatrix μ u 1)
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- The opened letter of `P` as a Frobenius algebra of `BimCat`. -/
abbrev letterAlg (hμ : CodeFamily.Carrier.Hom (P.tensor P) P μ)
    (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P u)
    (pass : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ)) :
    FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  BalObj.toBimFrobenius (openedFrobeniusAlgebra (fun _ : Unit => unitLetterData R P hS hV hp hμ hu pass) ())

/-- **The product of the opened letter is the opened product after the tensor comparison**
(Lemma 15.17, Lemma 13.19). -/
theorem letterMul_eq (hμ : CodeFamily.Carrier.Hom (P.tensor P) P μ) (hu pass passPP) :
    (letterAlg R P hS hV hp hμ hu pass).mul =
      (carrierTensorIso R P P hV hp pass pass passPP).hom ≫ carrierHom R hV hp hμ passPP pass := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp, mat_carrierTensorIso_hom]
  change BimCat.mat (BalObj.hom (openedFrobeniusAlgebra
      (fun _ : Unit => unitLetterData R P hS hV hp hμ hu pass) ()).mul) = _
  rw [BalObj.mat_eq_bflat, bflat_openedFrobeniusAlgebra_mul]
  rw [(unitLetterData R P hS hV hp hμ hu pass).mF_eq_jt]
  dsimp only [openedFrobeniusAlgebra, FlatFrobeniusData.frobeniusAlgebra, letterObj, balTree,
    MonoidalCategoryStruct.tensorObj, BalObj.bQ, BimTree.Q]
  simp only [conjTranspose_one, one_kronecker_one]
  erw [Matrix.one_mul, Matrix.one_mul]
  exact Matrix.mul_assoc _ _ _

/-- **The unit of the opened letter is the opened unit after the unit comparison.** -/
theorem letterUnit_eq (hμ : CodeFamily.Carrier.Hom (P.tensor P) P μ)
    (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P u) (pass passU) :
    (letterAlg R P hS hV hp hμ hu pass).unit =
      (unitCarrierIso R hV hp passU).hom ≫ carrierHom R hV hp hu passU pass := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp]
  show BimCat.mat (BalObj.hom (openedFrobeniusAlgebra
      (fun _ : Unit => unitLetterData R P hS hV hp hμ hu pass) ()).unit) =
    BimCat.mat (carrierHom R hV hp hu passU pass) * unitColumns (cornerRefFrobenius hV)
      (carrierData R (CodeFamily.Carrier.unitC F) hV hp passU).letter.bim _
  rw [mat_comp_unitColumns, BalObj.mat_eq_bflat]
  erw [FlatFrobeniusData.bflat_frobeniusAlgebra_unit]
  dsimp only [openedFrobeniusAlgebra, FlatFrobeniusData.frobeniusAlgebra, letterObj, balTree,
    MonoidalCategoryStruct.tensorUnit, BalObj.bQ, BimTree.Q]
  simp only [conjTranspose_one]
  erw [Matrix.one_mul, Matrix.mul_one]
  refine congrArg (unitColumns (cornerRefFrobenius hV) (carrierData R P hV hp pass).letter.bim) ?_
  exact unit_vec_eq R V u

end Resolution

end SymPlGH.Evaluation.Odd.Fine
