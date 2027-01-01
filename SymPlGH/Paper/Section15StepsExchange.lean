module

public import SymPlGH.Paper.Section13NumberedWires
public import SymPlGH.Paper.Section13AdjoiningNumbering
public import SymPlGH.Evaluation.Frames.RegularPair
public import SymPlGH.Evaluation.Odd.Structure.OuterCodeFamilyDef
public import SymPlGH.Core.FrobeniusRegularMatrixAlgebra
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Core.ProjectedCablePassageProduct
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.HermitianProjectionCoordinates
public import SymPlGH.Core.Physical.PhysicalRegularMatrixModel
public import SymPlGH.Core.Physical.PhysicalRegularUnitTrace

/-!
# Lemma 15.13: two label wires that pass by the exchange

The label wires `L` and `R` of the coarse classes of rows and of columns are the two codes of the
code family `F = outerCodeFamily V_L V_R` (`false` = rows, `true` = columns), with the
self-passages `V_L`, `V_R` and the exchange between them. With `d_L = n_L + 2` and
`d_R = n_R + 2` labels, the algebras of numberings `N_L`, `N_R` are the ranges of the regular
projections `O_L`, `O_R` on the list wires `H_L = Fin d_L → C_L`, `H_R = Fin d_R → C_R`, with the
regular products `m_L`, `m_R`. Their tensor product

  `N = N_L ⊗ N_R`, `(η ⊗ η') (ζ ⊗ ζ') = η ζ ⊗ η' ζ'`, `1_N = 1 ⊗ 1`,

is the range of `O = O_L ⊗ O_R` on `H_L × H_R`, with the product `m` (`numProd2`) and the unit
`u` (`numUnit2`). For a wire `Y` that both label wires pass (a carrier of the family, which
carries the Yang–Baxter relation of the two passages with the exchange), the passage of `N` is

  `P_{NY} = (P_{N_L Y} ⊗ 1) (1 ⊗ P_{N_R Y}) : N_L ⊗ N_R ⊗ Y → Y ⊗ N_L ⊗ N_R`

(`numPass2`, the successive passage, the right factor first). On `N ⊗ Y` the algebra acts from the
left by its product and from the right through the inverse of `P_{NY}`.

`two_label_wires_exchange`: **Lemma 15.13**: `P_{NY}` is unitary (between the ranges of `O ⊗ 1` and
`1 ⊗ O`), carries `1_N` across and is natural for the product of `N`; the passage of the list wires
commutes with `O` (Lemma 13.18(a)); a map of wires that commutes with the passages of both label
wires commutes, tensored with `1_N`, with both actions of `N` (Lemma 13.18(d)); for each of the two
label wires, with `γ_i` followed by the inclusion `η ↦ η ⊗ 1` or `η' ↦ 1 ⊗ η'`, the images at two
numbers are orthogonal, they add up to `1_N`, and the passage carries them as in Lemma 13.18(b);
the maps `β_i` form a unitary from `N ⊗ L` (or `N ⊗ R`) onto the sum of copies of `N` commuting
with the left action, with `β_{ij} (1 ⊗ P_{LL}) = β_{ji}` (Lemma 13.18(c)); the two actions
commute; `N` is a direct sum of full matrix algebras; and `‖1_N‖² = dim N`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

/-! ### Two passages through one wire, in blocks -/

section Blocks

variable {U V Y : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype Y]
  [DecidableEq Y]

theorem adj_mul_apply_block (c : Matrix (Y × U) (U × Y) ℂ) (a b : U) (y z : Y) :
    (cᴴ * c) (a, y) (b, z) = (∑ k, (passageBlock c k a)ᴴ * passageBlock c k b) y z := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    passageBlock]
  rw [Finset.sum_comm]

theorem mul_adj_apply_block (c : Matrix (Y × U) (U × Y) ℂ) (k l : U) (y z : Y) :
    (c * cᴴ) (y, k) (z, l) = (∑ a, passageBlock c k a * (passageBlock c l a)ᴴ) y z := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    passageBlock]

/-- `cᴴ c = O ⊗ 1` in blocks. -/
theorem adj_mul_eq_iff_block (c : Matrix (Y × U) (U × Y) ℂ) (O : Matrix U U ℂ) :
    cᴴ * c = O ⊗ₖ (1 : Matrix Y Y ℂ) ↔
      ∀ a b, ∑ k, (passageBlock c k a)ᴴ * passageBlock c k b = O a b • (1 : Matrix Y Y ℂ) := by
  constructor
  · intro h a b
    ext y z
    rw [← adj_mul_apply_block, h]
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply]
  · intro h
    ext ⟨a, y⟩ ⟨b, z⟩
    rw [adj_mul_apply_block, h]
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply]

/-- `c cᴴ = 1 ⊗ O` in blocks. -/
theorem mul_adj_eq_iff_block (c : Matrix (Y × U) (U × Y) ℂ) (O : Matrix U U ℂ) :
    c * cᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ O ↔
      ∀ k l, ∑ a, passageBlock c k a * (passageBlock c l a)ᴴ = O k l • (1 : Matrix Y Y ℂ) := by
  constructor
  · intro h k l
    ext y z
    rw [← mul_adj_apply_block, h]
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, mul_comm]
  · intro h
    ext ⟨y, k⟩ ⟨z, l⟩
    rw [mul_adj_apply_block, h]
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, mul_comm]

/-- The successive passage of two passages with the unitarity of numberings is unitary between the
ranges of `(O_L ⊗ O_R) ⊗ 1` and `1 ⊗ (O_L ⊗ O_R)`. -/
theorem successive_adj_mul (cL : Matrix (Y × U) (U × Y) ℂ) (cR : Matrix (Y × V) (V × Y) ℂ)
    (OL : Matrix U U ℂ) (OR : Matrix V V ℂ) (hL : cLᴴ * cL = OL ⊗ₖ (1 : Matrix Y Y ℂ))
    (hR : cRᴴ * cR = OR ⊗ₖ (1 : Matrix Y Y ℂ)) :
    (successiveCablePassage cL cR)ᴴ * successiveCablePassage cL cR =
      (OL ⊗ₖ OR) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [adj_mul_eq_iff_block] at hL hR ⊢
  rintro ⟨a, a'⟩ ⟨b, b'⟩
  simp only [passageBlock_successiveCablePassage, Matrix.conjTranspose_mul, Fintype.sum_prod_type]
  calc ∑ k, ∑ k', (passageBlock cR k' a')ᴴ * (passageBlock cL k a)ᴴ *
        (passageBlock cL k b * passageBlock cR k' b')
      = ∑ k', (passageBlock cR k' a')ᴴ *
          (∑ k, (passageBlock cL k a)ᴴ * passageBlock cL k b) * passageBlock cR k' b' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mul_assoc]
    _ = (OL ⊗ₖ OR) (a, a') (b, b') • (1 : Matrix Y Y ℂ) := by
        rw [hL a b]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Finset.smul_sum, hR a' b',
          smul_smul, Matrix.kroneckerMap_apply]

theorem successive_mul_adj (cL : Matrix (Y × U) (U × Y) ℂ) (cR : Matrix (Y × V) (V × Y) ℂ)
    (OL : Matrix U U ℂ) (OR : Matrix V V ℂ) (hL : cL * cLᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ OL)
    (hR : cR * cRᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ OR) :
    successiveCablePassage cL cR * (successiveCablePassage cL cR)ᴴ =
      (1 : Matrix Y Y ℂ) ⊗ₖ (OL ⊗ₖ OR) := by
  rw [mul_adj_eq_iff_block] at hL hR ⊢
  rintro ⟨k, k'⟩ ⟨l, l'⟩
  simp only [passageBlock_successiveCablePassage, Matrix.conjTranspose_mul, Fintype.sum_prod_type]
  calc ∑ a, ∑ a', passageBlock cL k a * passageBlock cR k' a' *
        ((passageBlock cR l' a')ᴴ * (passageBlock cL l a)ᴴ)
      = ∑ a, passageBlock cL k a *
          (∑ a', passageBlock cR k' a' * (passageBlock cR l' a')ᴴ) * (passageBlock cL l a)ᴴ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        simp only [Matrix.mul_assoc]
    _ = (OL ⊗ₖ OR) (k, k') (l, l') • (1 : Matrix Y Y ℂ) := by
        simp only [hR k' l', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Finset.smul_sum,
          hL k l, smul_smul, Matrix.kroneckerMap_apply, mul_comm]

/-- A vector carried across by each of two passages is carried across, tensored, by the successive
passage. -/
theorem successive_unitNatural (cL : Matrix (Y × U) (U × Y) ℂ) (cR : Matrix (Y × V) (V × Y) ℂ)
    (uL : Matrix U Unit ℂ) (uR : Matrix V Unit ℂ)
    (hL : MatrixPassNatural unitCarrierPassage cL uL) (hR : MatrixPassNatural unitCarrierPassage cR uR) :
    MatrixPassNatural unitCarrierPassage (successiveCablePassage cL cR)
      (Matrix.of fun (p : U × V) (_ : Unit) => uL p.1 () * uR p.2 ()) := by
  rw [matrixPassNatural_iff_block] at hL hR ⊢
  rintro ⟨v, v'⟩ ⟨⟩
  have eL := hL v ()
  have eR := hR v' ()
  simp only [Fintype.univ_punit, Finset.sum_singleton] at eL eR ⊢
  have split : ∑ w : U × V, (Matrix.of fun (p : U × V) (_ : Unit) => uL p.1 () * uR p.2 ()) w () •
      passageBlock (successiveCablePassage cL cR) (v, v') w =
      (∑ a : U, uL a () • passageBlock cL v a) * (∑ b : V, uR b () • passageBlock cR v' b) := by
    rw [← scalar_block_product]
    rfl
  rw [split, eL, eR]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.of_apply]
  congr 1
  · ring
  · ext i j
    simp [passageBlock, unitCarrierPassage, Matrix.mul_apply, Matrix.one_apply]

/-- **The product of two algebras that pass a wire with commuting blocks is passed.** If the blocks
of `c_L` and of `c_R` commute, and each is natural for its product, the successive passage is
natural for the product `(η ⊗ η') (ζ ⊗ ζ') = η ζ ⊗ η' ζ'`. -/
theorem successive_mulNatural (cL : Matrix (Y × U) (U × Y) ℂ) (cR : Matrix (Y × V) (V × Y) ℂ)
    (mL : Matrix U (U × U) ℂ) (mR : Matrix V (V × V) ℂ)
    (hL : MatrixPassNatural (successiveCablePassage cL cL) cL mL)
    (hR : MatrixPassNatural (successiveCablePassage cR cR) cR mR)
    (comm : ∀ a b c d, passageBlock cL a b * passageBlock cR c d = passageBlock cR c d * passageBlock cL a b) :
    MatrixPassNatural (successiveCablePassage (successiveCablePassage cL cR) (successiveCablePassage cL cR))
      (successiveCablePassage cL cR)
      (Matrix.of fun (k : U × V) (p : (U × V) × (U × V)) => mL k.1 (p.1.1, p.2.1) * mR k.2 (p.1.2, p.2.2)) := by
  rw [matrixPassNatural_iff_block] at hL hR ⊢
  rintro ⟨v, v'⟩ ⟨⟨c, c'⟩, ⟨d, d'⟩⟩
  have eL := hL v (c, d)
  have eR := hR v' (c', d')
  simp only [Fintype.sum_prod_type] at eL eR
  have split : ∑ w : U × V, (Matrix.of fun (k : U × V) (p : (U × V) × (U × V)) =>
        mL k.1 (p.1.1, p.2.1) * mR k.2 (p.1.2, p.2.2)) w ((c, c'), (d, d')) •
      passageBlock (successiveCablePassage cL cR) (v, v') w =
      (∑ a : U, mL a (c, d) • passageBlock cL v a) * (∑ b : V, mR b (c', d') • passageBlock cR v' b) := by
    rw [← scalar_block_product]
    rfl
  rw [split, eL, eR]
  simp only [Fintype.sum_prod_type, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.of_apply, passageBlock_successiveCablePassage]
  simp only [Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [mul_comm (mR _ _) (mL _ _)]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (passageBlock cR a' c'), ← comm b d a' c', Matrix.mul_assoc]

/-- The product of two algebras side by side, `(η ⊗ η') (ζ ⊗ ζ') = η ζ ⊗ η' ζ'`, as a matrix. -/
def tensorProd (mL : Matrix U (U × U) ℂ) (mR : Matrix V (V × V) ℂ) : Matrix (U × V) ((U × V) × (U × V)) ℂ :=
  Matrix.of fun k p => mL k.1 (p.1.1, p.2.1) * mR k.2 (p.1.2, p.2.2)

/-- The unit `1 ⊗ 1` of two algebras side by side. -/
def tensorUnit (uL : Matrix U Unit ℂ) (uR : Matrix V Unit ℂ) : Matrix (U × V) Unit ℂ :=
  Matrix.of fun p _ => uL p.1 () * uR p.2 ()

/-- The reordering `(U × V) × (U × V) ≃ (U × U) × (V × V)` of the factors. -/
def middleSwap : (U × V) × (U × V) ≃ (U × U) × (V × V) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem tensorProd_eq (mL : Matrix U (U × U) ℂ) (mR : Matrix V (V × V) ℂ) :
    tensorProd mL mR = (mL ⊗ₖ mR).submatrix id middleSwap := by
  ext k p
  rfl

/-- The reordering `(U × V) × ((U × V) × (U × V)) ≃ (U × (U × U)) × (V × (V × V))`. -/
def tripleSwap : (U × V) × ((U × V) × (U × V)) ≃ (U × (U × U)) × (V × (V × V)) where
  toFun p := ((p.1.1, (p.2.1.1, p.2.2.1)), (p.1.2, (p.2.1.2, p.2.2.2)))
  invFun p := ((p.1.1, p.2.1), ((p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem insertLeftUnit_tensor (uL : Matrix U Unit ℂ) (uR : Matrix V Unit ℂ) :
    insertLeftUnit (tensorUnit uL uR) =
      (insertLeftUnit uL ⊗ₖ insertLeftUnit uR).submatrix middleSwap id := by
  ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ ⟨i, i'⟩
  simp only [insertLeftUnit, tensorUnit, middleSwap, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Equiv.coe_fn_mk, id, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem insertRightUnit_tensor (uL : Matrix U Unit ℂ) (uR : Matrix V Unit ℂ) :
    insertRightUnit (tensorUnit uL uR) =
      (insertRightUnit uL ⊗ₖ insertRightUnit uR).submatrix middleSwap id := by
  ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ ⟨i, i'⟩
  simp only [insertRightUnit, tensorUnit, middleSwap, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Equiv.coe_fn_mk, id, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem multiplyFirstPair_tensor (mL : Matrix U (U × U) ℂ) (mR : Matrix V (V × V) ℂ) :
    multiplyFirstPair (tensorProd mL mR) =
      (multiplyFirstPair mL ⊗ₖ multiplyFirstPair mR).submatrix middleSwap tripleSwap := by
  ext ⟨⟨t, t'⟩, ⟨c, c'⟩⟩ ⟨⟨a, a'⟩, ⟨⟨b, b'⟩, ⟨d, d'⟩⟩⟩
  simp only [multiplyFirstPair, tensorProd, middleSwap, tripleSwap, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Equiv.coe_fn_mk, id, Matrix.one_apply, Prod.mk.injEq,
    Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp_all <;> ring

theorem one_kronecker_tensor (mL : Matrix U (U × U) ℂ) (mR : Matrix V (V × V) ℂ) :
    (1 : Matrix (U × V) (U × V) ℂ) ⊗ₖ tensorProd mL mR =
      (((1 : Matrix U U ℂ) ⊗ₖ mL) ⊗ₖ ((1 : Matrix V V ℂ) ⊗ₖ mR)).submatrix middleSwap tripleSwap := by
  ext ⟨⟨t, t'⟩, ⟨c, c'⟩⟩ ⟨⟨a, a'⟩, ⟨⟨b, b'⟩, ⟨d, d'⟩⟩⟩
  simp only [tensorProd, middleSwap, tripleSwap, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Equiv.coe_fn_mk, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all <;> ring

/-- **Two special dagger Frobenius algebras side by side form one.** -/
theorem tensor_specialDaggerFrobenius {mL : Matrix U (U × U) ℂ} {mR : Matrix V (V × V) ℂ}
    {uL : Matrix U Unit ℂ} {uR : Matrix V Unit ℂ} {OL : Matrix U U ℂ} {OR : Matrix V V ℂ}
    (hL : SpecialDaggerFrobeniusMatrix mL uL OL) (hR : SpecialDaggerFrobeniusMatrix mR uR OR) :
    SpecialDaggerFrobeniusMatrix (tensorProd mL mR) (tensorUnit uL uR) (OL ⊗ₖ OR) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [tensorProd_eq, insertLeftUnit_tensor, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      hL.leftUnit, hR.leftUnit]
    rfl
  · rw [tensorProd_eq, insertRightUnit_tensor, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      hL.rightUnit, hR.rightUnit]
    rfl
  · rw [multiplyFirstPair_tensor, one_kronecker_tensor, tensorProd_eq, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hL.assoc,
      hR.assoc]
  · rw [tensorProd_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hL.special, hR.special]
    rfl
  · rw [multiplyFirstPair_tensor, one_kronecker_tensor, tensorProd_eq, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    congr 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hL.frobenius, hR.frobenius]

/-- Commuting blocks of two passages give commuting blocks of their restrictions by projections. -/
theorem projected_blocks_commute (OL : Matrix U U ℂ) (OR : Matrix V V ℂ) (cL : Matrix (Y × U) (U × Y) ℂ)
    (cR : Matrix (Y × V) (V × Y) ℂ)
    (comm : ∀ a b c d, passageBlock cL a b * passageBlock cR c d = passageBlock cR c d * passageBlock cL a b)
    (a b : U) (c d : V) :
    passageBlock (projectedMatrixPassage OL cL) a b * passageBlock (projectedMatrixPassage OR cR) c d =
      passageBlock (projectedMatrixPassage OR cR) c d * passageBlock (projectedMatrixPassage OL cL) a b := by
  rw [passageBlock_projectedMatrixPassage, passageBlock_projectedMatrixPassage]
  refine Commute.eq ?_
  refine Commute.sum_left _ _ _ fun s _ => Commute.smul_left ?_ _
  refine Commute.sum_right _ _ _ fun t _ => Commute.smul_right ?_ _
  exact comm s b t d

/-- Commuting blocks of two passages give commuting blocks of their ordered cables. -/
theorem cable_blocks_commute {A B : Type} [Fintype A] [Fintype B] (pL : Matrix (Y × A) (A × Y) ℂ)
    (pR : Matrix (Y × B) (B × Y) ℂ)
    (comm : ∀ a b c d, passageBlock pL a b * passageBlock pR c d = passageBlock pR c d * passageBlock pL a b)
    (wL wR : ℕ) (a b : Fin wL → A) (c d : Fin wR → B) :
    passageBlock (orderedCablePassage pL wL) a b * passageBlock (orderedCablePassage pR wR) c d =
      passageBlock (orderedCablePassage pR wR) c d * passageBlock (orderedCablePassage pL wL) a b := by
  have eL : passageBlock (orderedCablePassage pL wL) a b =
      (List.ofFn fun i : Fin wL => passageBlock pL (a i) (b i)).prod := rfl
  have eR : passageBlock (orderedCablePassage pR wR) c d =
      (List.ofFn fun i : Fin wR => passageBlock pR (c i) (d i)).prod := rfl
  rw [eL, eR]
  refine Commute.eq ?_
  refine Commute.list_prod_left _ _ fun x hx => ?_
  refine Commute.list_prod_right _ _ fun z hz => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
  exact comm _ _ _ _

/-- The Yang–Baxter relation with the exchange between two passages says that their blocks
commute. -/
theorem blocks_commute_of_halfBraid_literal {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {R : Matrix (Y × A) (A × Y) ℂ} {S : Matrix (Y × B) (B × Y) ℂ}
    (braid : ProbeHalfBraid (coordinateCodeExchange (D := A) (X := B)) R S) (a c : A) (b d : B) :
    passageBlock R a c * passageBlock S b d = passageBlock S b d * passageBlock R a c := by
  have h := braid c a d b
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, id, Fintype.sum_prod_type, Prod.mk.injEq, ite_smul, one_smul, zero_smul] at h
  simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using h

omit [Fintype Y] [DecidableEq Y] in
theorem sum_kronecker' {ι A B C D : Type} [Fintype ι] (M : ι → Matrix A B ℂ) (N : Matrix C D ℂ) :
    (∑ i, M i) ⊗ₖ N = ∑ i, M i ⊗ₖ N := by
  ext a b
  simp [Matrix.sum_apply, Finset.sum_mul]

omit [Fintype Y] [DecidableEq Y] in
theorem sum4_swap_pairs {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → C → B → D → ℂ) :
    ∑ a, ∑ c, ∑ b, ∑ d, f a c b d = ∑ c, ∑ d, ∑ a, ∑ b, f a c b d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc ∑ a, ∑ b, ∑ d, f a c b d = ∑ a, ∑ d, ∑ b, f a c b d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [Fintype Y] [DecidableEq Y] in
theorem sum4_inner_first {G : Type} [Fintype G] (f : G → G → G → G → ℂ) :
    ∑ x, ∑ b, ∑ s, ∑ j, f x b s j = ∑ b, ∑ s, ∑ j, ∑ x, f x b s j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

omit [Fintype Y] [DecidableEq Y] in
theorem sum4_inner_last {G : Type} [Fintype G] (g : G → G → G → G → ℂ) :
    ∑ t, ∑ s, ∑ j, ∑ b, g t s j b = ∑ b, ∑ s, ∑ j, ∑ t, g t s j b := by
  have e1 : ∑ t, ∑ s, ∑ j, ∑ b, g t s j b = ∑ s, ∑ j, ∑ b, ∑ t, g t s j b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  rw [e1]
  have e2 : ∑ s, ∑ j, ∑ b, ∑ t, g t s j b = ∑ s, ∑ b, ∑ j, ∑ t, g t s j b :=
    Finset.sum_congr rfl fun s _ => Finset.sum_comm
  rw [e2, Finset.sum_comm]

/-- The right action through an inverse passage commutes with the left multiplications of an
associative product. -/
theorem rightActM_leftMul_commute {G : Type} [Fintype G] [DecidableEq G] (m : Matrix G (G × G) ℂ)
    (assoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
    (c' : Matrix (G × Y) (Y × G) ℂ) (w w' : G → ℂ) :
    rightActM m c' w' * (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)) * rightActM m c' w' := by
  ext ⟨k, y⟩ ⟨k', y'⟩
  simp only [Matrix.mul_apply, rightActM, leftMulM, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  have lhs : ∀ x b s j, m k (x, s) * (c' (s, y) (y', j) * w' j) * (m x (b, k') * w b) =
      (m k (x, s) * m x (b, k')) * (w b * c' (s, y) (y', j) * w' j) := fun _ _ _ _ => by ring
  have rhs : ∀ t b s j, m k (b, t) * w b * (m t (k', s) * (c' (s, y) (y', j) * w' j)) =
      (m k (b, t) * m t (k', s)) * (w b * c' (s, y) (y', j) * w' j) := fun _ _ _ _ => by ring
  simp only [lhs, rhs]
  rw [sum4_inner_first]
  conv_rhs => rw [sum4_inner_last]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun s' _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, assoc k b k' s']

/-- A map carried by the first passage, beside a vector carried by the second, is carried by the
successive passage. -/
theorem successive_natural_left {Z : Type} [Fintype Z] [DecidableEq Z] (src : Matrix (Y × Z) (Z × Y) ℂ)
    (cL : Matrix (Y × U) (U × Y) ℂ) (cR : Matrix (Y × V) (V × Y) ℂ) (M : Matrix U Z ℂ) (uR : Matrix V Unit ℂ)
    (hL : MatrixPassNatural src cL M) (hR : MatrixPassNatural unitCarrierPassage cR uR) :
    MatrixPassNatural src (successiveCablePassage cL cR) (Matrix.of fun (p : U × V) (x : Z) => M p.1 x * uR p.2 ()) := by
  rw [matrixPassNatural_iff_block] at hL hR ⊢
  rintro ⟨v, v'⟩ x
  have eL := hL v x
  have eR := hR v' ()
  simp only [Fintype.univ_punit, Finset.sum_singleton] at eR
  have split : ∑ w : U × V, (Matrix.of fun (p : U × V) (x : Z) => M p.1 x * uR p.2 ()) w x •
      passageBlock (successiveCablePassage cL cR) (v, v') w =
      (∑ a : U, M a x • passageBlock cL v a) * (∑ b : V, uR b () • passageBlock cR v' b) := by
    rw [← scalar_block_product]
    rfl
  rw [split, eL, eR]
  have one : passageBlock (unitCarrierPassage (H := Y)) () () = 1 := by
    ext i j
    simp [passageBlock, unitCarrierPassage, Matrix.one_apply]
  simp only [one, Matrix.mul_smul, Matrix.mul_one, Matrix.of_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- A vector carried by the first passage, beside a map carried by the second, is carried by the
successive passage. -/
theorem successive_natural_right {Z : Type} [Fintype Z] [DecidableEq Z] (src : Matrix (Y × Z) (Z × Y) ℂ)
    (cL : Matrix (Y × U) (U × Y) ℂ) (cR : Matrix (Y × V) (V × Y) ℂ) (uL : Matrix U Unit ℂ) (M : Matrix V Z ℂ)
    (hL : MatrixPassNatural unitCarrierPassage cL uL) (hR : MatrixPassNatural src cR M) :
    MatrixPassNatural src (successiveCablePassage cL cR) (Matrix.of fun (p : U × V) (x : Z) => uL p.1 () * M p.2 x) := by
  rw [matrixPassNatural_iff_block] at hL hR ⊢
  rintro ⟨v, v'⟩ x
  have eL := hL v ()
  have eR := hR v' x
  simp only [Fintype.univ_punit, Finset.sum_singleton] at eL
  have split : ∑ w : U × V, (Matrix.of fun (p : U × V) (x : Z) => uL p.1 () * M p.2 x) w x •
      passageBlock (successiveCablePassage cL cR) (v, v') w =
      (∑ a : U, uL a () • passageBlock cL v a) * (∑ b : V, M b x • passageBlock cR v' b) := by
    rw [← scalar_block_product]
    rfl
  rw [split, eL, eR]
  have one : passageBlock (unitCarrierPassage (H := Y)) () () = 1 := by
    ext i j
    simp [passageBlock, unitCarrierPassage, Matrix.one_apply]
  simp only [one, Matrix.smul_mul, Matrix.one_mul, Matrix.of_apply, Finset.smul_sum, smul_smul]

omit [Fintype Y] [DecidableEq Y] in
/-- The product of an associative algebra is natural for its left multiplications. -/
theorem mul_leftMul {G : Type} [Fintype G] [DecidableEq G] (m : Matrix G (G × G) ℂ)
    (assoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c)) (w : G → ℂ) :
    m * (leftMulM m w ⊗ₖ (1 : Matrix G G ℂ)) = leftMulM m w * m := by
  ext k ⟨a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, leftMulM,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := assoc k t a b
  calc ∑ c, m k (c, b) * (m c (t, a) * w t) = (∑ c, m k (c, b) * m c (t, a)) * w t := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ c, m k (t, c) * m c (a, b)) * w t := by rw [h]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype Y] [DecidableEq Y] in
/-- A product with a fixed right factor commutes with the left multiplications of an associative
product. -/
theorem rightFactor_leftMul_commute {G X : Type} [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (m : Matrix G (G × G) ℂ)
    (assoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
    (Z : Matrix G X ℂ) (w : G → ℂ) :
    m * ((1 : Matrix G G ℂ) ⊗ₖ Z) * (leftMulM m w ⊗ₖ (1 : Matrix X X ℂ)) =
      leftMulM m w * (m * ((1 : Matrix G G ℂ) ⊗ₖ Z)) := by
  have swap : ((1 : Matrix G G ℂ) ⊗ₖ Z) * (leftMulM m w ⊗ₖ (1 : Matrix X X ℂ)) =
      (leftMulM m w ⊗ₖ (1 : Matrix G G ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ Z) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, swap, ← Matrix.mul_assoc, mul_leftMul m assoc, Matrix.mul_assoc]

end Blocks

/-! ### The two label wires -/

section TwoWires

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (sL sR : σ) (nL nR : ℕ)

/-- The unit of the algebra of numberings of the code `s`, as a column. -/
abbrev regUnitCol (s : σ) (n : ℕ) : Matrix (Fin (n + 2) → F.X s) Unit ℂ :=
  physicalRegularProductUnit (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
    (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)

/-- The passage of the algebra of numberings of the code `s` through a carrier (Lemma 13.18(a)). -/
abbrev numPass1 {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (s : σ) (n : ℕ) :
    Matrix (Y × (Fin (n + 2) → F.X s)) ((Fin (n + 2) → F.X s) × Y) ℂ :=
  projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2))

/-- The projection `O = O_L ⊗ O_R` onto `N = N_L ⊗ N_R`. -/
abbrev numProj2 : Matrix ((Fin (nL + 2) → F.X sL) × (Fin (nR + 2) → F.X sR))
    ((Fin (nL + 2) → F.X sL) × (Fin (nR + 2) → F.X sR)) ℂ :=
  F.regularProjection sL nL ⊗ₖ F.regularProjection sR nR

/-- The product of `N`: `(η ⊗ η') (ζ ⊗ ζ') = η ζ ⊗ η' ζ'`. -/
abbrev numProd2 := tensorProd (F.regularMul sL nL) (F.regularMul sR nR)

/-- The unit `1_N = 1 ⊗ 1`. -/
abbrev numUnit2 := tensorUnit (regUnitCol F sL nL) (regUnitCol F sR nR)

/-- **The passage of `N` through a wire**: `P_{NY} = (P_{N_L Y} ⊗ 1) (1 ⊗ P_{N_R Y})`. -/
abbrev numPass2 {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :=
  successiveCablePassage (numPass1 F P sL nL) (numPass1 F P sR nR)

/-- The left action of `w ∈ N` on `N ⊗ Y`. -/
abbrev leftAct2 (Y : Type) [Fintype Y] [DecidableEq Y]
    (w : (Fin (nL + 2) → F.X sL) × (Fin (nR + 2) → F.X sR) → ℂ) :=
  leftMulM (numProd2 F sL sR nL nR) w ⊗ₖ (1 : Matrix Y Y ℂ)

/-- The right action of `w ∈ N` on `N ⊗ Y`, through the inverse of `P_{NY}`. -/
abbrev rightAct2 {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
    (w : (Fin (nL + 2) → F.X sL) × (Fin (nR + 2) → F.X sR) → ℂ) :=
  rightActM (numProd2 F sL sR nL nR) (numPass2 F sL sR nL nR P)ᴴ w

variable {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "G" => (Fin (nL + 2) → F.X sL) × (Fin (nR + 2) → F.X sR)

/-- The blocks of the passages of the two algebras of numberings through a wire commute when the
two label wires pass each other by the exchange. -/
theorem numPass_blocks_commute (P : F.Carrier Y)
    (exch : F.cross sL sR = coordinateCodeExchange (D := F.X sL) (X := F.X sR))
    (a b : Fin (nL + 2) → F.X sL) (c d : Fin (nR + 2) → F.X sR) :
    passageBlock (numPass1 F P sL nL) a b * passageBlock (numPass1 F P sR nR) c d =
      passageBlock (numPass1 F P sR nR) c d * passageBlock (numPass1 F P sL nL) a b := by
  have code : ∀ a c b d, passageBlock (P.pass sL) a c * passageBlock (P.pass sR) b d =
      passageBlock (P.pass sR) b d * passageBlock (P.pass sL) a c := by
    have braid := P.braid sL sR
    rw [exch] at braid
    exact blocks_commute_of_halfBraid_literal braid
  exact projected_blocks_commute _ _ _ _ (cable_blocks_commute _ _ code _ _) a b c d

/-- The product of `N` is associative, in entries. -/
theorem numProd2_assoc (i a b c : (Fin (nL + 2) → F.X sL) × (Fin (nR + 2) → F.X sR)) :
    ∑ t, numProd2 F sL sR nL nR i (t, c) * numProd2 F sL sR nL nR t (a, b) =
      ∑ t, numProd2 F sL sR nL nR i (a, t) * numProd2 F sL sR nL nR t (b, c) := by
  have hL := NumberedWires.regularMul_assoc F sL nL i.1 a.1 b.1 c.1
  have hR := NumberedWires.regularMul_assoc F sR nR i.2 a.2 b.2 c.2
  simp only [numProd2, tensorProd, Matrix.of_apply, Fintype.sum_prod_type]
  have e : ∀ (f : (Fin (nL + 2) → F.X sL) → ℂ) (g : (Fin (nR + 2) → F.X sR) → ℂ) (f' : _ → ℂ) (g' : _ → ℂ),
      ∑ x, ∑ y, f x * g y * (f' x * g' y) = (∑ x, f x * f' x) * ∑ y, g y * g' y := by
    intro f g f' g'
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e, e, hL, hR]

/-- `P_{NY}` is the passage of the two list wires, one after the other, restricted by `O`. -/
theorem numPass2_eq (P : F.Carrier Y) :
    numPass2 F sL sR nL nR P = projectedMatrixPassage (numProj2 F sL sR nL nR)
      (successiveCablePassage (orderedCablePassage (P.pass sL) (nL + 2))
        (orderedCablePassage (P.pass sR) (nR + 2))) :=
  successiveCablePassage_projectedMatrixPassage _ _ _ _

/-- **Lemma 15.13, the passage** (Lemma 13.18(a) for `N`): the passage of the two list wires commutes
with `O`; `P_{NY}` is unitary from the range of `O ⊗ 1` onto the range of `1 ⊗ O`; it carries `1_N`
across; and it is natural for the product of `N` when the two label wires pass each other by the
exchange. -/
theorem numPass2_laws (P : F.Carrier Y)
    (exch : F.cross sL sR = coordinateCodeExchange (D := F.X sL) (X := F.X sR)) :
    MatrixPassNatural
        (successiveCablePassage (orderedCablePassage (P.pass sL) (nL + 2))
          (orderedCablePassage (P.pass sR) (nR + 2)))
        (successiveCablePassage (orderedCablePassage (P.pass sL) (nL + 2))
          (orderedCablePassage (P.pass sR) (nR + 2)))
        (numProj2 F sL sR nL nR) ∧
      (numPass2 F sL sR nL nR P)ᴴ * numPass2 F sL sR nL nR P = numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix Y Y ℂ) ∧
      numPass2 F sL sR nL nR P * (numPass2 F sL sR nL nR P)ᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ numProj2 F sL sR nL nR ∧
      MatrixPassNatural unitCarrierPassage (numPass2 F sL sR nL nR P) (numUnit2 F sL sR nL nR) ∧
      MatrixPassNatural (successiveCablePassage (numPass2 F sL sR nL nR P) (numPass2 F sL sR nL nR P))
        (numPass2 F sL sR nL nR P) (numProd2 F sL sR nL nR) := by
  obtain ⟨-, aL, bL, uL, mL⟩ := AdjoiningNumbering.numbering_passage F sL nL P
  obtain ⟨-, aR, bR, uR, mR⟩ := AdjoiningNumbering.numbering_passage F sR nR P
  exact ⟨F.cable_regular_pair P sL sR nL nR, successive_adj_mul _ _ _ _ aL aR,
    successive_mul_adj _ _ _ _ bL bR, successive_unitNatural _ _ _ _ uL uR,
    successive_mulNatural _ _ _ _ mL mR (numPass_blocks_commute F sL sR nL nR P exch)⟩

/-- **Lemma 15.13, maps of wires** (Lemma 13.18(d) for `N`): a map `f : Y → Y'` that commutes with
the passages of both label wires commutes, tensored with `1_N`, with the left and the right action of
every element of `N`. -/
theorem numPass2_carrierMap {Y' : Type} [Fintype Y'] [DecidableEq Y'] (P : F.Carrier Y)
    (Q : F.Carrier Y') (f : Matrix Y' Y ℂ)
    (naturalL : Q.pass sL * ((1 : Matrix (F.X sL) (F.X sL) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (F.X sL) (F.X sL) ℂ)) * P.pass sL)
    (naturalR : Q.pass sR * ((1 : Matrix (F.X sR) (F.X sR) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (F.X sR) (F.X sR) ℂ)) * P.pass sR)
    (w : (Fin (nL + 2) → F.X sL) × (Fin (nR + 2) → F.X sR) → ℂ) :
    ((1 : Matrix G G ℂ) ⊗ₖ f) * leftAct2 F sL sR nL nR Y w = leftAct2 F sL sR nL nR Y' w * ((1 : Matrix G G ℂ) ⊗ₖ f) ∧
      ((1 : Matrix G G ℂ) ⊗ₖ f) * rightAct2 F sL sR nL nR P w =
        rightAct2 F sL sR nL nR Q w * ((1 : Matrix G G ℂ) ⊗ₖ f) := by
  refine ⟨AdjoiningNumbering.leftAction_carrierMap _ f w,
    AdjoiningNumbering.rightActM_carrierMap _ _ _ f ?_ w⟩
  rw [numPass2_eq, numPass2_eq]
  set O := numProj2 F sL sR nL nR
  set c := successiveCablePassage (orderedCablePassage (P.pass sL) (nL + 2))
    (orderedCablePassage (P.pass sR) (nR + 2))
  set c' := successiveCablePassage (orderedCablePassage (Q.pass sL) (nL + 2))
    (orderedCablePassage (Q.pass sR) (nR + 2))
  have cable : c' * ((1 : Matrix G G ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix G G ℂ)) * c :=
    successiveCablePassage_carrierNaturality _ _ _ _ f
      (orderedCablePassage_carrierNaturality (P.pass sL) (Q.pass sL) f naturalL (nL + 2))
      (orderedCablePassage_carrierNaturality (P.pass sR) (Q.pass sR) f naturalR (nR + 2))
  have uLP := orderedCablePassage_unitary (P.pass sL) (P.unitary sL).1 (P.unitary sL).2 (nL + 2)
  have uRP := orderedCablePassage_unitary (P.pass sR) (P.unitary sR).1 (P.unitary sR).2 (nR + 2)
  have uLQ := orderedCablePassage_unitary (Q.pass sL) (Q.unitary sL).1 (Q.unitary sL).2 (nL + 2)
  have uRQ := orderedCablePassage_unitary (Q.pass sR) (Q.unitary sR).1 (Q.unitary sR).2 (nR + 2)
  have uP := successiveCablePassage_unitary _ _ uLP.1 uLP.2 uRP.1 uRP.2
  have uQ := successiveCablePassage_unitary _ _ uLQ.1 uLQ.2 uRQ.1 uRQ.2
  have inv : c'ᴴ * (f ⊗ₖ (1 : Matrix G G ℂ)) = ((1 : Matrix G G ℂ) ⊗ₖ f) * cᴴ :=
    matrixCarrierNaturality_inverse c c' f cable uP.2 uQ.1
  have commO : ((1 : Matrix Y' Y' ℂ) ⊗ₖ O) * (f ⊗ₖ (1 : Matrix G G ℂ)) =
      (f ⊗ₖ (1 : Matrix G G ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ O) := by
    rw [← Matrix.mul_kronecker_mul (1 : Matrix Y' Y' ℂ) f O 1,
      ← Matrix.mul_kronecker_mul f (1 : Matrix Y Y ℂ) (1 : Matrix G G ℂ) O]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have adjO₀ : Oᴴ = O := by
    simp only [O, numProj2, Matrix.conjTranspose_kronecker, F.regularProjection_adjoint]
  have adjO : ((1 : Matrix Y Y ℂ) ⊗ₖ O)ᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ O := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, adjO₀]
  have adjO' : ((1 : Matrix Y' Y' ℂ) ⊗ₖ O)ᴴ = (1 : Matrix Y' Y' ℂ) ⊗ₖ O := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, adjO₀]
  unfold projectedMatrixPassage
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, adjO, adjO', ← Matrix.mul_assoc, ← inv,
    Matrix.mul_assoc, Matrix.mul_assoc, commO]

/-- **Lemma 15.13, the actions commute**: on `N ⊗ Y` the left and the right action of `N` commute. -/
theorem numActions2_commute (P : F.Carrier Y)
    (w w' : (Fin (nL + 2) → F.X sL) × (Fin (nR + 2) → F.X sR) → ℂ) :
    rightAct2 F sL sR nL nR P w' * leftAct2 F sL sR nL nR Y w =
      leftAct2 F sL sR nL nR Y w * rightAct2 F sL sR nL nR P w' :=
  rightActM_leftMul_commute _ (numProd2_assoc F sL sR nL nR) _ w w'

/-! #### One label wire: units and slot images -/

theorem regUnit_sdf (s : σ) (n : ℕ) :
    SpecialDaggerFrobeniusMatrix (F.regularMul s n) (regUnitCol F s n) (F.regularProjection s n) :=
  physicalRegularProduct_specialDaggerFrobenius (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (F.selfPorts_flip s)

/-- `η 1 = O η`, in entries. -/
theorem regUnit_right_apply (s : σ) (n : ℕ) (t a : Fin (n + 2) → F.X s) :
    ∑ b, F.regularMul s n t (a, b) * regUnitCol F s n b () = F.regularProjection s n t a := by
  have h := congrFun (congrFun (regUnit_sdf F s n).rightUnit t) a
  simpa [Matrix.mul_apply, insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply] using h

/-- `1 η = O η`, in entries. -/
theorem regUnit_left_apply (s : σ) (n : ℕ) (t a : Fin (n + 2) → F.X s) :
    ∑ b, F.regularMul s n t (b, a) * regUnitCol F s n b () = F.regularProjection s n t a := by
  have h := congrFun (congrFun (regUnit_sdf F s n).leftUnit t) a
  simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single a (fun c _ hc => by rw [if_neg hc, mul_zero, mul_zero]) (by simp)]
  simp only [if_true, mul_one]

/-- `1 · 1 = 1`, in entries. -/
theorem regUnit_mul_unit (s : σ) (n : ℕ) (t : Fin (n + 2) → F.X s) :
    ∑ a, ∑ b, F.regularMul s n t (a, b) * regUnitCol F s n a () * regUnitCol F s n b () =
      regUnitCol F s n t () := by
  have sup : F.regularProjection s n * regUnitCol F s n = regUnitCol F s n :=
    physicalRegularProductUnit_supported (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
      (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
  have h := congrFun (congrFun sup t) ()
  rw [Matrix.mul_apply] at h
  rw [← h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← regUnit_left_apply F s n t b, Finset.sum_mul]

/-- `O γ_i = γ_i`. -/
theorem regularProjection_slotMat' (s : σ) (n : ℕ) (i : Fin (n + 2)) :
    F.regularProjection s n * NumberedWires.slotMat F s n i = NumberedWires.slotMat F s n i := by
  ext a x
  have h := congrFun (congrFun (physicalRegularSlotPoint_supported (n := n) (F.selfPorts s)
    (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
    (F.selfPorts_natural s) (oneWireBasisPoint (fun _ => x)) i) a) ()
  simpa only [NumberedWires.slotMat, Matrix.mul_apply, Matrix.of_apply, CodeFamily.slotImage,
    CodeFamily.regularProjection] using h

/-- Lemma 13.18(b), last clause, for one label wire: `P_{NY} (γ_i ⊗ 1) = (1 ⊗ γ_i) P_{LY}`. -/
theorem numPass1_slotMat (s : σ) (n : ℕ) (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y)
    (i : Fin (n + 2)) : MatrixPassNatural (P.pass s) (numPass1 F P s n) (NumberedWires.slotMat F s n i) := by
  have hne : Nonempty (F.X s) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p⟩ := hne
  have h : orderedCablePassage (P.pass s) (n + 2) * (NumberedWires.slotMat F s n i ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ NumberedWires.slotMat F s n i) * P.pass s :=
    CodeFamily.opening_slotPassage F s n full p P i
  unfold MatrixPassNatural numPass1 projectedMatrixPassage
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    regularProjection_slotMat']

/-! #### The left label wire, with the inclusion `η ↦ η ⊗ 1` -/

/-- `γ_i` followed by `η ↦ η ⊗ 1`: the label of the left wire numbered `i`, in `N`. -/
abbrev slotIncL (i : Fin (nL + 2)) : Matrix G (F.X sL) ℂ :=
  Matrix.of fun p x => NumberedWires.slotMat F sL nL i p.1 x * regUnitCol F sR nR p.2 ()

/-- `β_i (η ⊗ v) = η (γ_i(v) ⊗ 1)` for the left wire. -/
abbrev betaL (i : Fin (nL + 2)) : Matrix G (G × F.X sL) ℂ :=
  numProd2 F sL sR nL nR * ((1 : Matrix G G ℂ) ⊗ₖ slotIncL F sL sR nL nR i)

/-- `β_{ij} (η ⊗ v ⊗ v') = η (γ_i(v) ⊗ 1) (γ_j(v') ⊗ 1)` for the left wire. -/
abbrev betaL₂ (i j : Fin (nL + 2)) : Matrix G (G × (F.X sL × F.X sL)) ℂ :=
  numProd2 F sL sR nL nR * ((1 : Matrix G G ℂ) ⊗ₖ
    (numProd2 F sL sR nL nR * (slotIncL F sL sR nL nR i ⊗ₖ slotIncL F sL sR nL nR j)))

/-- A product with a right factor `Z ⊗ 1` is the product on the left factor beside `O_R`. -/
theorem betaFactor_left {X : Type} [Fintype X] (Z : Matrix (Fin (nL + 2) → F.X sL) X ℂ) (k : G) (a : G) (x : X) :
    (numProd2 F sL sR nL nR * ((1 : Matrix G G ℂ) ⊗ₖ
        (Matrix.of fun (p : G) (x : X) => Z p.1 x * regUnitCol F sR nR p.2 ()))) k (a, x) =
      (F.regularMul sL nL * ((1 : Matrix (Fin (nL + 2) → F.X sL) (Fin (nL + 2) → F.X sL) ℂ) ⊗ₖ Z)) k.1 (a.1, x) *
        F.regularProjection sR nR k.2 a.2 := by
  have expand : ∀ (t b : Fin (nL + 2) → F.X sL) (y : X),
      (F.regularMul sL nL * ((1 : Matrix (Fin (nL + 2) → F.X sL) (Fin (nL + 2) → F.X sL) ℂ) ⊗ₖ Z)) t (b, y) =
        ∑ c, F.regularMul sL nL t (b, c) * Z c y := by
    intro t b y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    · intro q _ hq
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hq]
    · simp
  rw [expand, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_true, one_mul, Matrix.of_apply, tensorProd,
      Fintype.sum_prod_type]
    rw [← regUnit_right_apply F sR nR k.2 a.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  · intro q _ hq
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hq]
  · simp

theorem betaL_apply (i : Fin (nL + 2)) (k a : G) (x : F.X sL) :
    betaL F sL sR nL nR i k (a, x) =
      NumberedWires.numberedBeta F sL nL i k.1 (a.1, x) * F.regularProjection sR nR k.2 a.2 :=
  betaFactor_left F sL sR nL nR _ k a x

/-- The product of two elements `Z ⊗ 1`, `Z' ⊗ 1` of `N` is `Z Z' ⊗ 1`. -/
theorem tensorProd_left_columns {X X' : Type} [Fintype X] [Fintype X']
    (Z : Matrix (Fin (nL + 2) → F.X sL) X ℂ) (Z' : Matrix (Fin (nL + 2) → F.X sL) X' ℂ) :
    numProd2 F sL sR nL nR * ((Matrix.of fun (p : G) (x : X) => Z p.1 x * regUnitCol F sR nR p.2 ()) ⊗ₖ
        (Matrix.of fun (p : G) (x : X') => Z' p.1 x * regUnitCol F sR nR p.2 ())) =
      Matrix.of fun (p : G) (x : X × X') => (F.regularMul sL nL * (Z ⊗ₖ Z')) p.1 x * regUnitCol F sR nR p.2 () := by
  ext t ⟨x, x'⟩
  simp only [Matrix.of_apply]
  rw [← regUnit_mul_unit F sR nR t.2]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply, tensorProd,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum4_swap_pairs]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem betaL₂_apply (i j : Fin (nL + 2)) (k a : G) (z : F.X sL × F.X sL) :
    betaL₂ F sL sR nL nR i j k (a, z) =
      NumberedWires.numberedBeta₂ F sL nL i j k.1 (a.1, z) * F.regularProjection sR nR k.2 a.2 := by
  unfold betaL₂
  rw [tensorProd_left_columns]
  exact betaFactor_left F sL sR nL nR _ k a z

/-- The reordering `N ⊗ X ≃ (N_L ⊗ X) ⊗ N_R`. -/
def betaEquiv (X : Type) : G × X ≃ ((Fin (nL + 2) → F.X sL) × X) × (Fin (nR + 2) → F.X sR) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem betaL_eq (i : Fin (nL + 2)) :
    betaL F sL sR nL nR i =
      (NumberedWires.numberedBeta F sL nL i ⊗ₖ F.regularProjection sR nR).submatrix
        (Equiv.refl G).symm (betaEquiv F sL sR nL nR (F.X sL)) := by
  ext k ⟨a, x⟩
  rw [betaL_apply]
  rfl

theorem betaL₂_eq (i j : Fin (nL + 2)) :
    betaL₂ F sL sR nL nR i j =
      (NumberedWires.numberedBeta₂ F sL nL i j ⊗ₖ F.regularProjection sR nR).submatrix
        (Equiv.refl G).symm (betaEquiv F sL sR nL nR (F.X sL × F.X sL)) := by
  ext k ⟨a, z⟩
  rw [betaL₂_apply]
  rfl

/-- **Lemma 13.18(b), (c) for the left label wire in `N`** (with `γ_i` followed by `η ↦ η ⊗ 1`):
the images of one label at two numbers are orthogonal, the images at all numbers add up to `1_N`,
and the passage carries them; the maps `β_i` form a unitary from `N ⊗ L` onto the sum of copies of
`N` that commutes with the left action; and passing two label wires through each other exchanges
their numbers. -/
theorem leftWire_numbering (full : Fintype.card (F.X sL) = nL + 2) (P : F.Carrier Y) :
    (∀ (x : F.X sL) (i j : Fin (nL + 2)),
      numProd2 F sL sR nL nR * (slotIncL F sL sR nL nR i ⊗ₖ slotIncL F sL sR nL nR j) *
          (Matrix.of fun (z : F.X sL × F.X sL) (_ : Unit) => if z = (x, x) then (1 : ℂ) else 0) =
        if i = j then (slotIncL F sL sR nL nR i * Matrix.of fun (y : F.X sL) (_ : Unit) => if y = x then (1 : ℂ) else 0)
        else 0) ∧
    (∀ (x : F.X sL) (p : G), ∑ i, slotIncL F sL sR nL nR i p x = numUnit2 F sL sR nL nR p ()) ∧
    (∀ i, MatrixPassNatural (P.pass sL) (numPass2 F sL sR nL nR P) (slotIncL F sL sR nL nR i)) ∧
    (∀ i j, betaL F sL sR nL nR i * (betaL F sL sR nL nR j)ᴴ =
      if i = j then numProj2 F sL sR nL nR else 0) ∧
    ∑ i, (betaL F sL sR nL nR i)ᴴ * betaL F sL sR nL nR i = numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix (F.X sL) (F.X sL) ℂ) ∧
    (∀ i (w : G → ℂ), betaL F sL sR nL nR i * (leftMulM (numProd2 F sL sR nL nR) w ⊗ₖ (1 : Matrix (F.X sL) (F.X sL) ℂ)) =
      leftMulM (numProd2 F sL sR nL nR) w * betaL F sL sR nL nR i) ∧
    (∀ i j, betaL₂ F sL sR nL nR i j * ((1 : Matrix G G ℂ) ⊗ₖ F.cross sL sL) = betaL₂ F sL sR nL nR j i) := by
  have OR_idem := F.regularProjection_idem sR nR
  have OR_adj := F.regularProjection_adjoint sR nR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i j
    rw [tensorProd_left_columns]
    ext t ⟨⟩
    have h := NumberedWires.slotImage_point_product F sL nL full x i j t.1
    have e : (F.regularMul sL nL * (NumberedWires.slotMat F sL nL i ⊗ₖ NumberedWires.slotMat F sL nL j)) t.1 (x, x) =
        ∑ a, ∑ b, F.regularMul sL nL t.1 (a, b) * F.slotImage sL nL i x a () * F.slotImage sL nL j x b () := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, NumberedWires.slotMat, Matrix.of_apply, mul_assoc]
    have lhs : ((Matrix.of fun (p : G) (z : F.X sL × F.X sL) =>
          (F.regularMul sL nL * (NumberedWires.slotMat F sL nL i ⊗ₖ NumberedWires.slotMat F sL nL j)) p.1 z *
            regUnitCol F sR nR p.2 ()) *
          Matrix.of fun (z : F.X sL × F.X sL) (_ : Unit) => if z = (x, x) then (1 : ℂ) else 0) t () =
        (F.regularMul sL nL * (NumberedWires.slotMat F sL nL i ⊗ₖ NumberedWires.slotMat F sL nL j)) t.1 (x, x) *
          regUnitCol F sR nR t.2 () := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (x, x) (fun z _ hz => by simp [hz]) (by simp)]
      simp
    rw [lhs, e, h]
    split_ifs with hij
    · rw [Matrix.mul_apply, Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
      simp [NumberedWires.slotMat]
    · simp

  · intro x p
    have h := congrFun (congrFun (F.sum_slotImage_point sL nL full x) p.1) ()
    simp only [Matrix.sum_apply] at h
    simp only [slotIncL, Matrix.of_apply, numUnit2, tensorUnit, NumberedWires.slotMat, ← Finset.sum_mul, h]
  · intro i
    obtain ⟨-, -, -, uR, -⟩ := AdjoiningNumbering.numbering_passage F sR nR P
    exact successive_natural_left _ _ _ _ _ (numPass1_slotMat F sL nL full P i) uR
  · intro i j
    rw [betaL_eq, betaL_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      NumberedWires.numberedBeta_mul_adjoint F sL nL full i j, OR_adj, OR_idem]
    split_ifs <;> ext <;> simp [Matrix.kroneckerMap_apply]
  · simp only [betaL_eq, Matrix.conjTranspose_submatrix]
    simp only [Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      OR_adj, OR_idem]
    have hs : ∀ (A : Fin (nL + 2) → Matrix (((Fin (nL + 2) → F.X sL) × F.X sL) × (Fin (nR + 2) → F.X sR))
        (((Fin (nL + 2) → F.X sL) × F.X sL) × (Fin (nR + 2) → F.X sR)) ℂ),
        ∑ i, (A i).submatrix (betaEquiv F sL sR nL nR (F.X sL)) (betaEquiv F sL sR nL nR (F.X sL)) =
          (∑ i, A i).submatrix (betaEquiv F sL sR nL nR (F.X sL)) (betaEquiv F sL sR nL nR (F.X sL)) := by
      intro A
      ext u v
      simp [Matrix.sum_apply]
    rw [hs, ← sum_kronecker', NumberedWires.sum_numberedBeta_adjoint_mul F sL nL full]
    ext ⟨⟨a, a'⟩, x⟩ ⟨⟨b, b'⟩, y⟩
    simp [Matrix.kroneckerMap_apply, betaEquiv, Matrix.one_apply]
  · intro i w
    exact rightFactor_leftMul_commute _ (numProd2_assoc F sL sR nL nR) _ w
  · intro i j
    have reidx : (1 : Matrix G G ℂ) ⊗ₖ F.cross sL sL =
        (((1 : Matrix (Fin (nL + 2) → F.X sL) (Fin (nL + 2) → F.X sL) ℂ) ⊗ₖ F.cross sL sL) ⊗ₖ
          (1 : Matrix (Fin (nR + 2) → F.X sR) (Fin (nR + 2) → F.X sR) ℂ)).submatrix
          (betaEquiv F sL sR nL nR (F.X sL × F.X sL)) (betaEquiv F sL sR nL nR (F.X sL × F.X sL)) := by
      ext ⟨⟨a, a'⟩, z⟩ ⟨⟨b, b'⟩, z'⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, betaEquiv, Equiv.coe_fn_mk,
        Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [betaL₂_eq, betaL₂_eq, reidx, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      NumberedWires.numberedBeta₂_exchange F sL nL full i j]

/-! #### The right label wire, with the inclusion `η' ↦ 1 ⊗ η'` -/

/-- `γ_j` followed by `η' ↦ 1 ⊗ η'`: the label of the right wire numbered `j`, in `N`. -/
abbrev slotIncR (j : Fin (nR + 2)) : Matrix G (F.X sR) ℂ :=
  Matrix.of fun p x => regUnitCol F sL nL p.1 () * NumberedWires.slotMat F sR nR j p.2 x

/-- `β_j (η ⊗ v) = η (1 ⊗ γ_j(v))` for the right wire. -/
abbrev betaR (j : Fin (nR + 2)) : Matrix G (G × F.X sR) ℂ :=
  numProd2 F sL sR nL nR * ((1 : Matrix G G ℂ) ⊗ₖ slotIncR F sL sR nL nR j)

/-- `β_{ij} (η ⊗ v ⊗ v') = η (1 ⊗ γ_i(v)) (1 ⊗ γ_j(v'))` for the right wire. -/
abbrev betaR₂ (i j : Fin (nR + 2)) : Matrix G (G × (F.X sR × F.X sR)) ℂ :=
  numProd2 F sL sR nL nR * ((1 : Matrix G G ℂ) ⊗ₖ
    (numProd2 F sL sR nL nR * (slotIncR F sL sR nL nR i ⊗ₖ slotIncR F sL sR nL nR j)))

/-- A product with a right factor `1 ⊗ Z` is the product on the right factor beside `O_L`. -/
theorem betaFactor_right {X : Type} [Fintype X] (Z : Matrix (Fin (nR + 2) → F.X sR) X ℂ) (k : G) (a : G) (x : X) :
    (numProd2 F sL sR nL nR * ((1 : Matrix G G ℂ) ⊗ₖ
        (Matrix.of fun (p : G) (x : X) => regUnitCol F sL nL p.1 () * Z p.2 x))) k (a, x) =
      F.regularProjection sL nL k.1 a.1 *
        (F.regularMul sR nR * ((1 : Matrix (Fin (nR + 2) → F.X sR) (Fin (nR + 2) → F.X sR) ℂ) ⊗ₖ Z)) k.2 (a.2, x) := by
  have expand : ∀ (t b : Fin (nR + 2) → F.X sR) (y : X),
      (F.regularMul sR nR * ((1 : Matrix (Fin (nR + 2) → F.X sR) (Fin (nR + 2) → F.X sR) ℂ) ⊗ₖ Z)) t (b, y) =
        ∑ c, F.regularMul sR nR t (b, c) * Z c y := by
    intro t b y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    · intro q _ hq
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hq]
    · simp
  rw [expand, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_true, one_mul, Matrix.of_apply, tensorProd,
      Fintype.sum_prod_type]
    rw [← regUnit_right_apply F sL nL k.1 a.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  · intro q _ hq
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hq]
  · simp

theorem betaR_apply (j : Fin (nR + 2)) (k a : G) (x : F.X sR) :
    betaR F sL sR nL nR j k (a, x) =
      F.regularProjection sL nL k.1 a.1 * NumberedWires.numberedBeta F sR nR j k.2 (a.2, x) :=
  betaFactor_right F sL sR nL nR _ k a x

/-- The product of two elements `1 ⊗ Z`, `1 ⊗ Z'` of `N` is `1 ⊗ Z Z'`. -/
theorem tensorProd_right_columns {X X' : Type} [Fintype X] [Fintype X']
    (Z : Matrix (Fin (nR + 2) → F.X sR) X ℂ) (Z' : Matrix (Fin (nR + 2) → F.X sR) X' ℂ) :
    numProd2 F sL sR nL nR * ((Matrix.of fun (p : G) (x : X) => regUnitCol F sL nL p.1 () * Z p.2 x) ⊗ₖ
        (Matrix.of fun (p : G) (x : X') => regUnitCol F sL nL p.1 () * Z' p.2 x)) =
      Matrix.of fun (p : G) (x : X × X') => regUnitCol F sL nL p.1 () * (F.regularMul sR nR * (Z ⊗ₖ Z')) p.2 x := by
  ext t ⟨x, x'⟩
  simp only [Matrix.of_apply]
  rw [← regUnit_mul_unit F sL nL t.1]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply, tensorProd,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum4_swap_pairs]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem betaR₂_apply (i j : Fin (nR + 2)) (k a : G) (z : F.X sR × F.X sR) :
    betaR₂ F sL sR nL nR i j k (a, z) =
      F.regularProjection sL nL k.1 a.1 * NumberedWires.numberedBeta₂ F sR nR i j k.2 (a.2, z) := by
  unfold betaR₂
  rw [tensorProd_right_columns]
  exact betaFactor_right F sL sR nL nR _ k a z

/-- The reordering `N ⊗ X ≃ N_L ⊗ (N_R ⊗ X)`. -/
def betaEquivR (X : Type) : G × X ≃ (Fin (nL + 2) → F.X sL) × ((Fin (nR + 2) → F.X sR) × X) where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun p := ((p.1, p.2.1), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem betaR_eq (j : Fin (nR + 2)) :
    betaR F sL sR nL nR j =
      (F.regularProjection sL nL ⊗ₖ NumberedWires.numberedBeta F sR nR j).submatrix
        (Equiv.refl G).symm (betaEquivR F sL sR nL nR (F.X sR)) := by
  ext k ⟨a, x⟩
  rw [betaR_apply]
  rfl

theorem betaR₂_eq (i j : Fin (nR + 2)) :
    betaR₂ F sL sR nL nR i j =
      (F.regularProjection sL nL ⊗ₖ NumberedWires.numberedBeta₂ F sR nR i j).submatrix
        (Equiv.refl G).symm (betaEquivR F sL sR nL nR (F.X sR × F.X sR)) := by
  ext k ⟨a, z⟩
  rw [betaR₂_apply]
  rfl

/-- **Lemma 13.18(b), (c) for the right label wire in `N`** (with `γ_j` followed by
`η' ↦ 1 ⊗ η'`). -/
theorem rightWire_numbering (full : Fintype.card (F.X sR) = nR + 2) (P : F.Carrier Y) :
    (∀ (x : F.X sR) (i j : Fin (nR + 2)),
      numProd2 F sL sR nL nR * (slotIncR F sL sR nL nR i ⊗ₖ slotIncR F sL sR nL nR j) *
          (Matrix.of fun (z : F.X sR × F.X sR) (_ : Unit) => if z = (x, x) then (1 : ℂ) else 0) =
        if i = j then (slotIncR F sL sR nL nR i * Matrix.of fun (y : F.X sR) (_ : Unit) => if y = x then (1 : ℂ) else 0)
        else 0) ∧
    (∀ (x : F.X sR) (p : G), ∑ i, slotIncR F sL sR nL nR i p x = numUnit2 F sL sR nL nR p ()) ∧
    (∀ i, MatrixPassNatural (P.pass sR) (numPass2 F sL sR nL nR P) (slotIncR F sL sR nL nR i)) ∧
    (∀ i j, betaR F sL sR nL nR i * (betaR F sL sR nL nR j)ᴴ =
      if i = j then numProj2 F sL sR nL nR else 0) ∧
    ∑ i, (betaR F sL sR nL nR i)ᴴ * betaR F sL sR nL nR i = numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix (F.X sR) (F.X sR) ℂ) ∧
    (∀ i (w : G → ℂ), betaR F sL sR nL nR i * (leftMulM (numProd2 F sL sR nL nR) w ⊗ₖ (1 : Matrix (F.X sR) (F.X sR) ℂ)) =
      leftMulM (numProd2 F sL sR nL nR) w * betaR F sL sR nL nR i) ∧
    (∀ i j, betaR₂ F sL sR nL nR i j * ((1 : Matrix G G ℂ) ⊗ₖ F.cross sR sR) = betaR₂ F sL sR nL nR j i) := by
  have OL_idem := F.regularProjection_idem sL nL
  have OL_adj := F.regularProjection_adjoint sL nL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i j
    rw [tensorProd_right_columns]
    ext t ⟨⟩
    have h := NumberedWires.slotImage_point_product F sR nR full x i j t.2
    have e : (F.regularMul sR nR * (NumberedWires.slotMat F sR nR i ⊗ₖ NumberedWires.slotMat F sR nR j)) t.2 (x, x) =
        ∑ a, ∑ b, F.regularMul sR nR t.2 (a, b) * F.slotImage sR nR i x a () * F.slotImage sR nR j x b () := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, NumberedWires.slotMat, Matrix.of_apply, mul_assoc]
    have lhs : ((Matrix.of fun (p : G) (z : F.X sR × F.X sR) => regUnitCol F sL nL p.1 () *
          (F.regularMul sR nR * (NumberedWires.slotMat F sR nR i ⊗ₖ NumberedWires.slotMat F sR nR j)) p.2 z) *
          Matrix.of fun (z : F.X sR × F.X sR) (_ : Unit) => if z = (x, x) then (1 : ℂ) else 0) t () =
        regUnitCol F sL nL t.1 () *
          (F.regularMul sR nR * (NumberedWires.slotMat F sR nR i ⊗ₖ NumberedWires.slotMat F sR nR j)) t.2 (x, x) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (x, x) (fun z _ hz => by simp [hz]) (by simp)]
      simp
    rw [lhs, e, h]
    split_ifs with hij
    · rw [Matrix.mul_apply, Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
      simp [NumberedWires.slotMat]
    · simp
  · intro x p
    have h := congrFun (congrFun (F.sum_slotImage_point sR nR full x) p.2) ()
    simp only [Matrix.sum_apply] at h
    simp only [slotIncR, Matrix.of_apply, numUnit2, tensorUnit, NumberedWires.slotMat, ← Finset.mul_sum, h]
  · intro i
    obtain ⟨-, -, -, uL, -⟩ := AdjoiningNumbering.numbering_passage F sL nL P
    exact successive_natural_right _ _ _ _ _ uL (numPass1_slotMat F sR nR full P i)
  · intro i j
    rw [betaR_eq, betaR_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      NumberedWires.numberedBeta_mul_adjoint F sR nR full i j, OL_adj, OL_idem]
    split_ifs <;> ext <;> simp [Matrix.kroneckerMap_apply]
  · simp only [betaR_eq, Matrix.conjTranspose_submatrix]
    simp only [Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      OL_adj, OL_idem]
    have hs : ∀ (A : Fin (nR + 2) → Matrix ((Fin (nL + 2) → F.X sL) × ((Fin (nR + 2) → F.X sR) × F.X sR))
        ((Fin (nL + 2) → F.X sL) × ((Fin (nR + 2) → F.X sR) × F.X sR)) ℂ),
        ∑ i, (A i).submatrix (betaEquivR F sL sR nL nR (F.X sR)) (betaEquivR F sL sR nL nR (F.X sR)) =
          (∑ i, A i).submatrix (betaEquivR F sL sR nL nR (F.X sR)) (betaEquivR F sL sR nL nR (F.X sR)) := by
      intro A
      ext u v
      simp [Matrix.sum_apply]
    have ks : ∀ (M : Fin (nR + 2) → Matrix ((Fin (nR + 2) → F.X sR) × F.X sR) ((Fin (nR + 2) → F.X sR) × F.X sR) ℂ),
        ∑ i, F.regularProjection sL nL ⊗ₖ M i = F.regularProjection sL nL ⊗ₖ ∑ i, M i := by
      intro M
      ext u v
      simp [Matrix.sum_apply, Finset.mul_sum]
    rw [hs, ks, NumberedWires.sum_numberedBeta_adjoint_mul F sR nR full]
    ext ⟨⟨a, a'⟩, x⟩ ⟨⟨b, b'⟩, y⟩
    simp [Matrix.kroneckerMap_apply, betaEquivR, Matrix.one_apply]
  · intro i w
    exact rightFactor_leftMul_commute _ (numProd2_assoc F sL sR nL nR) _ w
  · intro i j
    have reidx : (1 : Matrix G G ℂ) ⊗ₖ F.cross sR sR =
        ((1 : Matrix (Fin (nL + 2) → F.X sL) (Fin (nL + 2) → F.X sL) ℂ) ⊗ₖ
          ((1 : Matrix (Fin (nR + 2) → F.X sR) (Fin (nR + 2) → F.X sR) ℂ) ⊗ₖ F.cross sR sR)).submatrix
          (betaEquivR F sL sR nL nR (F.X sR × F.X sR)) (betaEquivR F sL sR nL nR (F.X sR × F.X sR)) := by
      ext ⟨⟨a, a'⟩, z⟩ ⟨⟨b, b'⟩, z'⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, betaEquivR, Equiv.coe_fn_mk,
        Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [betaR₂_eq, betaR₂_eq, reidx, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      NumberedWires.numberedBeta₂_exchange F sR nR full i j]

/-! #### `N` is a direct sum of full matrix algebras; the norm of its unit -/

theorem numProd2_output : numProj2 F sL sR nL nR * numProd2 F sL sR nL nR = numProd2 F sL sR nL nR := by
  have hL : F.regularProjection sL nL * F.regularMul sL nL = F.regularMul sL nL :=
    physicalRegularProduct_outputSupport (F.selfPorts sL) (F.selfPorts_square sL) (F.selfPorts_braid sL)
      (F.selfPorts_adjoint sL) (F.selfPorts_fix sL) (F.selfPorts_natural sL)
  have hR : F.regularProjection sR nR * F.regularMul sR nR = F.regularMul sR nR :=
    physicalRegularProduct_outputSupport (F.selfPorts sR) (F.selfPorts_square sR) (F.selfPorts_braid sR)
      (F.selfPorts_adjoint sR) (F.selfPorts_fix sR) (F.selfPorts_natural sR)
  rw [numProd2, tensorProd_eq, ← Matrix.submatrix_id_id (numProj2 F sL sR nL nR),
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, ← Matrix.mul_kronecker_mul, hL, hR]

theorem numProd2_leftInput :
    numProd2 F sL sR nL nR * (numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix G G ℂ)) = numProd2 F sL sR nL nR := by
  have hL : F.regularMul sL nL * (F.regularProjection sL nL ⊗ₖ (1 : Matrix (Fin (nL + 2) → F.X sL) (Fin (nL + 2) → F.X sL) ℂ)) = F.regularMul sL nL :=
    physicalRegularProduct_leftInputSupport (F.selfPorts sL) (F.selfPorts_square sL) (F.selfPorts_braid sL)
      (F.selfPorts_adjoint sL) (F.selfPorts_fix sL) (F.selfPorts_natural sL)
  have hR : F.regularMul sR nR * (F.regularProjection sR nR ⊗ₖ (1 : Matrix (Fin (nR + 2) → F.X sR) (Fin (nR + 2) → F.X sR) ℂ)) = F.regularMul sR nR :=
    physicalRegularProduct_leftInputSupport (F.selfPorts sR) (F.selfPorts_square sR) (F.selfPorts_braid sR)
      (F.selfPorts_adjoint sR) (F.selfPorts_fix sR) (F.selfPorts_natural sR)
  have reidx : numProj2 F sL sR nL nR ⊗ₖ (1 : Matrix G G ℂ) =
      ((F.regularProjection sL nL ⊗ₖ (1 : Matrix (Fin (nL + 2) → F.X sL) (Fin (nL + 2) → F.X sL) ℂ)) ⊗ₖ
        (F.regularProjection sR nR ⊗ₖ (1 : Matrix (Fin (nR + 2) → F.X sR) (Fin (nR + 2) → F.X sR) ℂ))).submatrix
        middleSwap middleSwap := by
    ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ ⟨⟨c, c'⟩, ⟨d, d'⟩⟩
    simp only [numProj2, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, middleSwap, Equiv.coe_fn_mk,
      Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all <;> ring
  rw [numProd2, tensorProd_eq, reidx, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hL, hR]

theorem numProd2_rightInput :
    numProd2 F sL sR nL nR * ((1 : Matrix G G ℂ) ⊗ₖ numProj2 F sL sR nL nR) = numProd2 F sL sR nL nR := by
  have hL : F.regularMul sL nL * ((1 : Matrix (Fin (nL + 2) → F.X sL) (Fin (nL + 2) → F.X sL) ℂ) ⊗ₖ F.regularProjection sL nL) = F.regularMul sL nL :=
    physicalRegularProduct_rightInputSupport (F.selfPorts sL) (F.selfPorts_square sL) (F.selfPorts_braid sL)
      (F.selfPorts_adjoint sL) (F.selfPorts_fix sL) (F.selfPorts_natural sL)
  have hR : F.regularMul sR nR * ((1 : Matrix (Fin (nR + 2) → F.X sR) (Fin (nR + 2) → F.X sR) ℂ) ⊗ₖ F.regularProjection sR nR) = F.regularMul sR nR :=
    physicalRegularProduct_rightInputSupport (F.selfPorts sR) (F.selfPorts_square sR) (F.selfPorts_braid sR)
      (F.selfPorts_adjoint sR) (F.selfPorts_fix sR) (F.selfPorts_natural sR)
  have reidx : (1 : Matrix G G ℂ) ⊗ₖ numProj2 F sL sR nL nR =
      (((1 : Matrix (Fin (nL + 2) → F.X sL) (Fin (nL + 2) → F.X sL) ℂ) ⊗ₖ F.regularProjection sL nL) ⊗ₖ
        ((1 : Matrix (Fin (nR + 2) → F.X sR) (Fin (nR + 2) → F.X sR) ℂ) ⊗ₖ F.regularProjection sR nR)).submatrix
        middleSwap middleSwap := by
    ext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ ⟨⟨c, c'⟩, ⟨d, d'⟩⟩
    simp only [numProj2, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, middleSwap, Equiv.coe_fn_mk,
      Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all <;> ring
  rw [numProd2, tensorProd_eq, reidx, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hL, hR]

theorem numProd2_sdf :
    SpecialDaggerFrobeniusMatrix (numProd2 F sL sR nL nR) (numUnit2 F sL sR nL nR) (numProj2 F sL sR nL nR) :=
  tensor_specialDaggerFrobenius (regUnit_sdf F sL nL) (regUnit_sdf F sR nR)

theorem numProj2_idem : numProj2 F sL sR nL nR * numProj2 F sL sR nL nR = numProj2 F sL sR nL nR := by
  rw [numProj2, ← Matrix.mul_kronecker_mul, F.regularProjection_idem, F.regularProjection_idem]

theorem numProj2_adjoint : (numProj2 F sL sR nL nR)ᴴ = numProj2 F sL sR nL nR := by
  rw [numProj2, Matrix.conjTranspose_kronecker, F.regularProjection_adjoint, F.regularProjection_adjoint]

/-- **`N` is a direct sum of full matrix algebras**: in orthonormal coordinates `E` of its range,
the algebra of the maps of `N` that commute with the right multiplications (the left
multiplications) splits as a product of full matrix algebras, and evaluation at the unit is a linear
equivalence of that algebra with `N`, which carries the product of maps to the product of `N`. -/
theorem numAlgebra_split :
    ∃ (l : ℕ) (E : Matrix G (Fin l) ℂ) (iso : Eᴴ * E = 1) (range : E * Eᴴ = numProj2 F sL sR nL nR),
      (∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧ Nonempty
        (frobeniusRegularMatrixAlgebra (numProd2 F sL sR nL nR) E (numProj2 F sL sR nL nR) iso range
            (numProd2_output F sL sR nL nR) (numProd2_leftInput F sL sR nL nR) ≃ₐ[ℂ]
          ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) ℂ)) ∧
      Nonempty (frobeniusRegularMatrixAlgebra (numProd2 F sL sR nL nR) E (numProj2 F sL sR nL nR) iso range
          (numProd2_output F sL sR nL nR) (numProd2_leftInput F sL sR nL nR) ≃ₗ[ℂ]
        frobeniusSupportedPoints (numProj2 F sL sR nL nR)) := by
  obtain ⟨l, E, iso, range⟩ := hermitianProjection_coordinates (numProj2 F sL sR nL nR)
    (numProj2_idem F sL sR nL nR) (numProj2_adjoint F sL sR nL nR)
  exact ⟨l, E, iso, range,
    frobeniusRegularMatrixAlgebra_split E _ iso range _ _ (numProd2_sdf F sL sR nL nR),
    ⟨frobeniusRegularPointEquiv _ E iso range _ _ (numProd2_rightInput F sL sR nL nR) (numProd2_sdf F sL sR nL nR)⟩⟩

/-- The trace of an idempotent matrix is its rank. -/
theorem trace_eq_rank_of_idem' {n : Type} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (h : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  have he : IsIdempotentElem P.mulVecLin := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  have h2 := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h2
  rw [h2, ← Matrix.finrank_range_mulVecLin, Matrix.toLin'_apply']

/-- **`‖1_N‖² = dim N`**: the squared norm of the unit of `N` is the rank of `O`. -/
theorem numUnit2_normSq :
    ((numUnit2 F sL sR nL nR)ᴴ * numUnit2 F sL sR nL nR) () () = ((numProj2 F sL sR nL nR).rank : ℂ) := by
  have hL := physicalRegularProductUnit_normSq_eq_trace (n := nL) (F.selfPorts sL) (F.selfPorts_square sL)
    (F.selfPorts_braid sL) (F.selfPorts_adjoint sL) (F.selfPorts_fix sL) (F.selfPorts_natural sL) (F.selfPorts_flip sL)
  have hR := physicalRegularProductUnit_normSq_eq_trace (n := nR) (F.selfPorts sR) (F.selfPorts_square sR)
    (F.selfPorts_braid sR) (F.selfPorts_adjoint sR) (F.selfPorts_fix sR) (F.selfPorts_natural sR) (F.selfPorts_flip sR)
  rw [← trace_eq_rank_of_idem' (numProj2_idem F sL sR nL nR), numProj2, Matrix.trace_kronecker]
  change _ = Matrix.trace (F.regularProjection sL nL) * Matrix.trace (F.regularProjection sR nR)
  unfold CodeFamily.regularProjection
  rw [← hL, ← hR]
  have e : numUnit2 F sL sR nL nR =
      (regUnitCol F sL nL ⊗ₖ regUnitCol F sR nR).submatrix id (fun _ : Unit => ((), ())) := by
    ext p u
    rfl
  rw [e, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rfl

end TwoWires

/-! ### Lemma 15.13 -/

section Lemma

variable {CL CR : Type} [Fintype CL] [DecidableEq CL] [Fintype CR] [DecidableEq CR]
  (VL : Matrix (CL × CL) (CL × CL) ℂ) (VR : Matrix (CR × CR) (CR × CR) ℂ)
  (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR) (nL nR : ℕ)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : (outerCodeFamily VL VR hL hR).Carrier Y)

/-- **Lemma 15.13 (two label wires that pass by the exchange).** For the label wires `L` (rows,
`false`) and `R` (columns, `true`) of the coarse classes, with their self-passages `V_L`, `V_R` and
the exchange between them, `d_L = n_L + 2` and `d_R = n_R + 2` labels, `N = N_L ⊗ N_R` and a wire
`Y` that both pass (a carrier of the family):
* `P_{NY}` is unitary between the ranges of `O ⊗ 1` and `1 ⊗ O`, carries `1_N` across and is natural
  for the product of `N`, and the passage of the list wires commutes with `O` (Lemma 13.18(a));
* a map of wires that commutes with the passages of both label wires commutes, tensored with `1_N`,
  with both actions (Lemma 13.18(d));
* Lemma 13.18(b), (c) hold for each of the two label wires, with `γ_i` followed by `η ↦ η ⊗ 1` or
  `η' ↦ 1 ⊗ η'`;
* the two actions `l` and `r` of `N` on `N ⊗ Y` commute;
* `N` is a direct sum of full matrix algebras;
* `‖1_N‖² = dim N`. -/
theorem two_label_wires_exchange (fullL : Fintype.card ((outerCodeFamily VL VR hL hR).X false) = nL + 2)
    (full_r : Fintype.card ((outerCodeFamily VL VR hL hR).X true) = nR + 2) :
    type_of% (numPass2_laws (outerCodeFamily VL VR hL hR) false true nL nR P rfl) ∧
    (∀ {Y' : Type} [Fintype Y'] [DecidableEq Y'] (Q : (outerCodeFamily VL VR hL hR).Carrier Y')
      (f : Matrix Y' Y ℂ),
      Q.pass false * ((1 : Matrix ((outerCodeFamily VL VR hL hR).X false) ((outerCodeFamily VL VR hL hR).X false) ℂ) ⊗ₖ f) =
        (f ⊗ₖ (1 : Matrix ((outerCodeFamily VL VR hL hR).X false) ((outerCodeFamily VL VR hL hR).X false) ℂ)) *
          P.pass false →
      Q.pass true * ((1 : Matrix ((outerCodeFamily VL VR hL hR).X true) ((outerCodeFamily VL VR hL hR).X true) ℂ) ⊗ₖ f) =
        (f ⊗ₖ (1 : Matrix ((outerCodeFamily VL VR hL hR).X true) ((outerCodeFamily VL VR hL hR).X true) ℂ)) *
          P.pass true →
      ∀ w : (Fin (nL + 2) → CL) × (Fin (nR + 2) → CR) → ℂ,
        ((1 : Matrix _ _ ℂ) ⊗ₖ f) * leftAct2 (outerCodeFamily VL VR hL hR) false true nL nR Y w =
            leftAct2 (outerCodeFamily VL VR hL hR) false true nL nR Y' w * ((1 : Matrix _ _ ℂ) ⊗ₖ f) ∧
          ((1 : Matrix _ _ ℂ) ⊗ₖ f) * rightAct2 (outerCodeFamily VL VR hL hR) false true nL nR P w =
            rightAct2 (outerCodeFamily VL VR hL hR) false true nL nR Q w * ((1 : Matrix _ _ ℂ) ⊗ₖ f)) ∧
    type_of% (leftWire_numbering (outerCodeFamily VL VR hL hR) false true nL nR fullL P) ∧
    type_of% (rightWire_numbering (outerCodeFamily VL VR hL hR) false true nL nR full_r P) ∧
    (∀ w w' : (Fin (nL + 2) → CL) × (Fin (nR + 2) → CR) → ℂ,
      rightAct2 (outerCodeFamily VL VR hL hR) false true nL nR P w' *
          leftAct2 (outerCodeFamily VL VR hL hR) false true nL nR Y w =
        leftAct2 (outerCodeFamily VL VR hL hR) false true nL nR Y w *
          rightAct2 (outerCodeFamily VL VR hL hR) false true nL nR P w') ∧
    type_of% (numAlgebra_split (outerCodeFamily VL VR hL hR) false true nL nR) ∧
    type_of% (numUnit2_normSq (outerCodeFamily VL VR hL hR) false true nL nR) :=
  ⟨numPass2_laws _ false true nL nR P rfl,
    fun Q f nl nr w => numPass2_carrierMap _ false true nL nR P Q f nl nr w,
    leftWire_numbering _ false true nL nR fullL P, rightWire_numbering _ false true nL nR full_r P,
    fun w w' => numActions2_commute _ false true nL nR P w w',
    numAlgebra_split _ false true nL nR, numUnit2_normSq _ false true nL nR⟩

end Lemma

end SymPlGH.Paper.Section15Steps
