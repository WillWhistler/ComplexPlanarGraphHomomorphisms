module

public import SymPlGH.Evaluation.Odd.Structure.WholeLiftBlocks
public import SymPlGH.Evaluation.Odd.Structure.CentreRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block cuts of a vacuum from its block units (Lemma 15.17)

Lemma 15.17 (the block units of the vacuum: central idempotents of squared norm `d_B`;
the code of the centre has the orthonormal points `p_i / d_B^(1/2)`).

For a vacuum on the range of a projection (`RangeCentre`) in a monoidal linear dagger category:

* `stateLMul m x`, `stateRMul m x`: the left and the right multiplication by a state `x` of the host; the left one
  is natural for the product on the left (`stateLMul_mul_left`), the right one on the right (`stateRMul_mul_right`),
  both by associativity; a composite of left multiplications is the left multiplication by the product of the
  states (`stateLMul_comp`); the unit followed by a left multiplication is the state (`unit_stateLMul`);
* `RangeCentre.BlockUnits B ι z`: states `p_i` of the host supported on the projection, each an idempotent for the
  product, central, with self-adjoint left multiplication natural for the self-passage, of norm `d_B z` against the
  unit, and with `Z Q_i = d_B⁻¹ p_i^* p_i` for the centre projection `Z`. The laws are stated index by index, so two
  indices may carry the same block (the block units read at two slots of the code of the centre);
* `BlockUnits.Q i := stateLMul m p_i`: the block cuts, with the laws of the block cuts of a vacuum (`Q_idem`,
  `Q_adj`, `Q_supp`, `Q_mul_left`, `Q_mul_right`, `Q_self_left`, `Q_self_right`, `Q_centre`, `Q_norm`) and
  `η Q_i = p_i` (`unit_Q`); for `z = 𝟙` they are `RangeCentre.BlockCuts` (`BlockUnits.toBlockCuts`);
* `BlockUnits.ofOrthogonal`: an orthogonal family of central idempotents of the product with the centre projection
  `Σ_i d_B⁻¹ p_i^* p_i` (the orthonormal points of the code of the centre) gives block units; its cuts are pairwise
  orthogonal (`Q_orth`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### Multiplication by a state of the host -/

section StateMul

variable {H : C} (mul : H ⊗ H ⟶ H)

/-- **The left multiplication by a state of the host** of a product: `a ↦ m(x ⊗ a)`. -/
def stateLMul (x : 𝟙_ C ⟶ H) : H ⟶ H :=
  (λ_ H).inv ≫ (x ▷ H) ≫ mul

/-- **The right multiplication by a state of the host** of a product: `a ↦ m(a ⊗ x)`. -/
def stateRMul (x : 𝟙_ C ⟶ H) : H ⟶ H :=
  (ρ_ H).inv ≫ (H ◁ x) ≫ mul

variable {mul}

/-- **The left multiplication by a state is natural for the product on the left** (associativity):
`m(m(x ⊗ a) ⊗ b) = m(x ⊗ m(a ⊗ b))`. -/
theorem stateLMul_mul_left (assoc : (mul ▷ H) ≫ mul = (α_ H H H).hom ≫ (H ◁ mul) ≫ mul) (x : 𝟙_ C ⟶ H) :
    (stateLMul mul x ▷ H) ≫ mul = mul ≫ stateLMul mul x := by
  unfold stateLMul
  simp only [comp_whiskerRight, Category.assoc]
  rw [assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc, leftUnitor_inv_whiskerRight,
    Category.assoc, Iso.inv_hom_id_assoc, ← leftUnitor_inv_naturality_assoc]

/-- **The right multiplication by a state is natural for the product on the right** (associativity):
`m(a ⊗ m(b ⊗ x)) = m(m(a ⊗ b) ⊗ x)`. -/
theorem stateRMul_mul_right (assoc : (mul ▷ H) ≫ mul = (α_ H H H).hom ≫ (H ◁ mul) ≫ mul) (x : 𝟙_ C ⟶ H) :
    (H ◁ stateRMul mul x) ≫ mul = mul ≫ stateRMul mul x := by
  have assoc' : (H ◁ mul) ≫ mul = (α_ H H H).inv ≫ (mul ▷ H) ≫ mul := by
    rw [assoc, Iso.inv_hom_id_assoc]
  unfold stateRMul
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [assoc', associator_inv_naturality_right_assoc, whisker_exchange_assoc, whiskerLeft_rightUnitor_inv,
    Category.assoc, Iso.hom_inv_id_assoc, ← rightUnitor_inv_naturality_assoc]

/-- **A composite of left multiplications is the left multiplication by the product of the states.** -/
theorem stateLMul_comp (assoc : (mul ▷ H) ≫ mul = (α_ H H H).hom ≫ (H ◁ mul) ≫ mul) (x y : 𝟙_ C ⟶ H) :
    stateLMul mul y ≫ stateLMul mul x = stateLMul mul (y ≫ stateLMul mul x) := by
  conv_rhs => rw [stateLMul, comp_whiskerRight, Category.assoc, stateLMul_mul_left assoc x]
  simp only [stateLMul, Category.assoc]

/-- Left multiplication by the zero state is zero. -/
theorem stateLMul_zero : stateLMul mul (0 : 𝟙_ C ⟶ H) = 0 := by
  rw [stateLMul, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

/-- Left multiplication by states is additive. -/
theorem stateLMul_add (x y : 𝟙_ C ⟶ H) : stateLMul mul (x + y) = stateLMul mul x + stateLMul mul y := by
  rw [stateLMul, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  rfl

/-- Left multiplication by states is additive over finite sums. -/
theorem stateLMul_sum {ι : Type} (s : Finset ι) (x : ι → (𝟙_ C ⟶ H)) :
    stateLMul mul (∑ i ∈ s, x i) = ∑ i ∈ s, stateLMul mul (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, stateLMul_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, stateLMul_add, ih]

/-- Left multiplication by states is homogeneous. -/
theorem stateLMul_smul (c : ℂ) (x : 𝟙_ C ⟶ H) : stateLMul mul (c • x) = c • stateLMul mul x := by
  rw [stateLMul, stateLMul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- **The unit followed by a left multiplication is the state** cut by the right unit law:
`η ≫ (a ↦ m(x ⊗ a)) = x ≫ ρ⁻¹ (1 ⊗ η) m`. -/
theorem unit_stateLMul (unit : 𝟙_ C ⟶ H) (x : 𝟙_ C ⟶ H) :
    unit ≫ stateLMul mul x = x ≫ (ρ_ H).inv ≫ (H ◁ unit) ≫ mul := by
  unfold stateLMul
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc]

end StateMul

/-! ### Block units and block cuts of a vacuum -/

namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} (B : RangeCentre D H)

/-- **The block units of a vacuum supported on a central projection `z` of the unit** (Lemma 15.17): states
of the host on the range of the projection, each an idempotent for the product, central (its left and right
multiplications agree), with self-adjoint left multiplication natural for the self-passage on both legs, of norm
`d_B z` against the unit, and cutting the centre projection to `Z Q_i = d_B⁻¹ p_i^* p_i`. -/
structure BlockUnits (ι : Type) (z : 𝟙_ C ⟶ 𝟙_ C) where
  p : ι → (𝟙_ C ⟶ H)
  supp : ∀ i, p i ≫ B.e = p i
  idem : ∀ i, p i ≫ stateLMul B.mul (p i) = p i
  central : ∀ i, stateLMul B.mul (p i) = stateRMul B.mul (p i)
  adj : ∀ i, D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i)
  self_left : ∀ i, (stateLMul B.mul (p i) ▷ H) ≫ B.self = B.self ≫ (H ◁ stateLMul B.mul (p i))
  self_right : ∀ i, (H ◁ stateLMul B.mul (p i)) ≫ B.self = B.self ≫ (stateLMul B.mul (p i) ▷ H)
  norm : ∀ i, p i ≫ D.adjoint B.unit = (B.dB : ℂ) • z
  centre : ∀ i, sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul (p i) =
    ((B.dB : ℂ))⁻¹ • (D.adjoint (p i) ≫ p i)

namespace BlockUnits

variable {B} {ι : Type} {z : 𝟙_ C ⟶ 𝟙_ C} (P : B.BlockUnits ι z)

/-- **The block cut** `Q_i`: the left multiplication by the block unit `p_i` (Lemma 15.17). -/
def Q (i : ι) : H ⟶ H := stateLMul B.mul (P.p i)

/-- The block cut at `i` is left multiplication by its block unit. -/
theorem Q_eq (i : ι) : P.Q i = stateLMul B.mul (P.p i) := rfl

/-- The block cut at `i` fixes its block unit. -/
theorem p_Q (i : ι) : P.p i ≫ P.Q i = P.p i := P.idem i

/-- The block cuts are idempotent. -/
theorem Q_idem (i : ι) : P.Q i ≫ P.Q i = P.Q i := by
  rw [Q_eq, stateLMul_comp B.mul_assoc, P.idem i]

/-- The block cuts are self-adjoint. -/
theorem Q_adj (i : ι) : D.adjoint (P.Q i) = P.Q i := P.adj i

/-- The block cuts are supported on the vacuum. -/
theorem Q_supp (i : ι) : P.Q i ≫ B.e = P.Q i := by
  rw [Q_eq, stateLMul, Category.assoc, Category.assoc, B.mul_proj]

/-- The block cut on the left factor commutes with the multiplication. -/
theorem Q_mul_left (i : ι) : (P.Q i ▷ H) ≫ B.mul = B.mul ≫ P.Q i :=
  stateLMul_mul_left B.mul_assoc (P.p i)

/-- The block cut on the right factor commutes with the multiplication. -/
theorem Q_mul_right (i : ι) : (H ◁ P.Q i) ≫ B.mul = B.mul ≫ P.Q i := by
  rw [Q_eq, P.central i]
  exact stateRMul_mul_right B.mul_assoc (P.p i)

/-- The self-crossing moves a block cut from the left factor to the right. -/
theorem Q_self_left (i : ι) : (P.Q i ▷ H) ≫ B.self = B.self ≫ (H ◁ P.Q i) := P.self_left i

/-- The self-crossing moves a block cut from the right factor to the left. -/
theorem Q_self_right (i : ι) : (H ◁ P.Q i) ≫ B.self = B.self ≫ (P.Q i ▷ H) := P.self_right i

/-- **The unit cut by a block is the block unit**: `η Q_i = p_i`. -/
theorem unit_Q (i : ι) : B.unit ≫ P.Q i = P.p i := by
  rw [Q_eq, unit_stateLMul, B.mul_unit, P.supp]

/-- The cut reads the adjoint block unit: `Q_i p_i^* = p_i^*`. -/
theorem Q_adjoint_p (i : ι) : P.Q i ≫ D.adjoint (P.p i) = D.adjoint (P.p i) := by
  have h := congrArg D.adjoint (P.p_Q i)
  rwa [D.adjoint_comp, P.Q_adj] at h

/-- **The centre projection cut by a block** (Lemma 15.17: `Q_i Z Q_i = E_i`, `E_i = z_i z_i^*/b`). -/
theorem Q_centre (i : ι) :
    P.Q i ≫ sepMorW D B.mul B.unit B.self ≫ P.Q i =
      ((B.dB : ℂ))⁻¹ • (D.adjoint (B.unit ≫ P.Q i) ≫ B.unit ≫ P.Q i) := by
  have hc : sepMorW D B.mul B.unit B.self ≫ P.Q i = ((B.dB : ℂ))⁻¹ • (D.adjoint (P.p i) ≫ P.p i) := P.centre i
  rw [P.unit_Q, hc, Linear.comp_smul, ← Category.assoc, P.Q_adjoint_p i]

/-- **The norm of a block cut against the unit** (Lemma 15.17): `η Q_i η^* = d_B z`. -/
theorem Q_norm (i : ι) : B.unit ≫ P.Q i ≫ D.adjoint B.unit = (B.dB : ℂ) • z := by
  rw [← Category.assoc, P.unit_Q, P.norm]

end BlockUnits

/-! ### Orthogonal block units -/

section Orthogonal

variable {B} {ι : Type} [Fintype ι] [DecidableEq ι] {z : 𝟙_ C ⟶ 𝟙_ C} (p : ι → (𝟙_ C ⟶ H))

/-- The cuts of an orthogonal family read the adjoint units: `Q_i p_j^* = δ_ij p_i^*`. -/
theorem stateLMul_adjoint_of_orth (hprod : ∀ i j, p j ≫ stateLMul B.mul (p i) = if i = j then p i else 0)
    (hadj : ∀ i, D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i)) (i j : ι) :
    stateLMul B.mul (p i) ≫ D.adjoint (p j) = if i = j then D.adjoint (p i) else 0 := by
  have h := congrArg D.adjoint (hprod i j)
  rw [D.adjoint_comp, hadj] at h
  rw [h]
  split_ifs
  · rfl
  · exact map_zero _

/-- **Block units from an orthogonal family** (Lemma 15.17): orthogonal idempotents for the product (`p_j · p_i =
δ_ij p_i`), central, with self-adjoint left multiplications natural for the self-passage, of norm `d_B z`, and with
the centre projection `Σ_i d_B⁻¹ p_i^* p_i` on the orthonormal points `p_i / d_B^(1/2)` of the code of the centre. -/
def BlockUnits.ofOrthogonal (hsupp : ∀ i, p i ≫ B.e = p i)
    (hprod : ∀ i j, p j ≫ stateLMul B.mul (p i) = if i = j then p i else 0)
    (hcentral : ∀ i, stateLMul B.mul (p i) = stateRMul B.mul (p i))
    (hadj : ∀ i, D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i))
    (hsl : ∀ i, (stateLMul B.mul (p i) ▷ H) ≫ B.self = B.self ≫ (H ◁ stateLMul B.mul (p i)))
    (hsr : ∀ i, (H ◁ stateLMul B.mul (p i)) ≫ B.self = B.self ≫ (stateLMul B.mul (p i) ▷ H))
    (hnorm : ∀ i, p i ≫ D.adjoint B.unit = (B.dB : ℂ) • z)
    (hZ : sepMorW D B.mul B.unit B.self = ∑ i, ((B.dB : ℂ))⁻¹ • (D.adjoint (p i) ≫ p i)) :
    B.BlockUnits ι z where
  p := p
  supp := hsupp
  idem i := by rw [hprod i i, ite_eq_left rfl]
  central := hcentral
  adj := hadj
  self_left := hsl
  self_right := hsr
  norm := hnorm
  centre i := by
    rw [hZ, Preadditive.sum_comp, Finset.sum_eq_single i]
    · rw [Linear.smul_comp, Category.assoc, hprod i i, ite_eq_left rfl]
    · intro j _ hj
      rw [Linear.smul_comp, Category.assoc, hprod i j, ite_eq_right (Ne.symm hj), Limits.comp_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h

end Orthogonal

end RangeCentre

end SymPlGH.Evaluation.Odd.Structure
