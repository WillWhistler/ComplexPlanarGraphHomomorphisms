module

public import SymPlGH.Paper.Section14StepsChannelBridgeVector

/-!
# Carrying a base vector past a wire: the map `π` on all matrices (Section 14.6, "Two families of maps")

Let a string `𝕏` be passed by the colour of a side with the blocks `L_{zx}` (orthogonal projections with sum `I` in
every row and column). On all matrices of the colour wire,
`π(ξ ⊗ e_x e_{x'}^*) = ∑_{z,z'} e_z e_{z'}^* ⊗ L_{x'z'} L_{xz} ξ` (`pastMap`): the string carried past the two legs of
a matrix by the inverse of the passage of the colour, first past the row leg, then past the column leg. With the
coefficients `π_Z(z, z') = ∑_{x,x'} Z(x, x') L_{x'z'} L_{xz}` (`pastC`):

* (14.cprod) `π_{ZZ'}(z, z') = ∑_{z''} π_{Z'}(z'', z') π_Z(z, z'')` and `π_{δ_x}(z, z') = [z = z'] L_{xz}`
  (`pastC_mul`, `pastC_delta`);
* `π` is a unitary from `𝕏 ⊗ Mat` to `Mat ⊗ 𝕏` (`pastMap_unitary`);
* for `Z 𝟙 = λ 𝟙`, `∑_{z'} π_Z(z, z') = λ` (`pastC_ones`): `π(ξ ⊗ Z)` applied to `𝟙` in its matrix factor is
  `λ 𝟙 ⊗ ξ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsTransport

open Matrix SymPlGH.Paper.StepsChannelBridge
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]
  {L : ι → ι → Matrix X X ℂ}

/-- **The coefficients of the transport**: `π_Z(z, z') = ∑_{x,x'} Z(x, x') L_{x'z'} L_{xz}`. -/
def pastC (L : ι → ι → Matrix X X ℂ) (Z : Matrix ι ι ℂ) (z z' : ι) : Matrix X X ℂ :=
  ∑ x, ∑ x', Z x x' • (L x' z' * L x z)

/-- **The transport on all matrices**, from `𝕏 ⊗ Mat` to `Mat ⊗ 𝕏`, at `(((z, z'), μ), (ν, (x, x')))`. -/
def pastMap (L : ι → ι → Matrix X X ℂ) : Matrix ((ι × ι) × X) (X × (ι × ι)) ℂ :=
  Matrix.of fun p q => (L q.2.2 p.1.2 * L q.2.1 p.1.1) p.2 q.1

theorem col_mul (hL : PassageBlocks L) (x x' z : ι) : L x z * L x' z = if x = x' then L x z else 0 := by
  split_ifs with h
  · rw [h, hL.idem]
  · exact hL.mul_col z h

theorem row_mul (hL : PassageBlocks L) (x z z' : ι) : L x z * L x z' = if z = z' then L x z else 0 := by
  split_ifs with h
  · rw [h, hL.idem]
  · exact hL.mul_row x h

/-- `∑_{z} L_{xz} L_{x'z} = [x = x']`. -/
theorem sum_col_mul (hL : PassageBlocks L) (x x' : ι) : ∑ z, L x z * L x' z = if x = x' then 1 else 0 := by
  simp only [col_mul hL]
  split_ifs with h
  · exact hL.row x
  · simp

/-- **(14.cprod), products**: `π_{ZZ'}(z, z') = ∑_{z''} π_{Z'}(z'', z') π_Z(z, z'')`. -/
theorem pastC_mul (hL : PassageBlocks L) (Z Z' : Matrix ι ι ℂ) (z z' : ι) :
    pastC L (Z * Z') z z' = ∑ w, pastC L Z' w z' * pastC L Z z w := by
  have key : ∀ a b x x', ∑ w, (Z' a b * Z x x') • (L b z' * L a w * (L x' w * L x z)) =
      if a = x' then (Z' a b * Z x x') • (L b z' * L x z) else 0 := by
    intro a b x x'
    have e : ∀ w, L b z' * L a w * (L x' w * L x z) = L b z' * (L a w * L x' w) * L x z :=
      fun _ => by simp only [Matrix.mul_assoc]
    simp only [e, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_col_mul hL]
    split_ifs <;> simp
  have hw : ∀ w, pastC L Z' w z' * pastC L Z z w =
      ∑ a, ∑ b, ∑ x, ∑ x', (Z' a b * Z x x') • (L b z' * L a w * (L x' w * L x z)) := by
    intro w
    unfold pastC
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [smul_mul_smul_comm]
  have rhs : ∑ w, pastC L Z' w z' * pastC L Z z w =
      ∑ a, ∑ b, ∑ x, ∑ x', ∑ w, (Z' a b * Z x x') • (L b z' * L a w * (L x' w * L x z)) := by
    simp only [hw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [rhs]
  simp only [key]
  -- ∑ a ∑ b ∑ x ∑ x', [a = x'] … = ∑ x ∑ x' ∑ b (Z x x' Z' x' b) • (L b z' L x z)
  have collapse : ∀ b x, ∑ a, ∑ x', (if a = x' then (Z' a b * Z x x') • (L b z' * L x z) else 0) =
      ∑ x', (Z x x' * Z' x' b) • (L b z' * L x z) := by
    intro b x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, mul_comm]
  symm
  calc ∑ a, ∑ b, ∑ x, ∑ x', (if a = x' then (Z' a b * Z x x') • (L b z' * L x z) else 0)
      = ∑ b, ∑ x, ∑ a, ∑ x', (if a = x' then (Z' a b * Z x x') • (L b z' * L x z) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_comm
    _ = ∑ b, ∑ x, ∑ x', (Z x x' * Z' x' b) • (L b z' * L x z) := by
        simp only [collapse]
    _ = ∑ x, ∑ b, (Z * Z') x b • (L b z' * L x z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_apply, Finset.sum_smul]
    _ = pastC L (Z * Z') z z' := rfl

/-- **(14.cprod), diagonals**: `π_{δ_x}(z, z') = [z = z'] L_{xz}`. -/
theorem pastC_delta (hL : PassageBlocks L) (x z z' : ι) :
    pastC L (Matrix.single x x 1) z z' = if z = z' then L x z else 0 := by
  simp only [pastC, Matrix.single_apply]
  rw [Finset.sum_eq_single x (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]) (by simp),
    Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [and_self, if_true, one_smul]
  rw [row_mul hL]
  by_cases h : z = z'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

/-- **The sum over a row**: for `Z 𝟙 = λ 𝟙`, `∑_{z'} π_Z(z, z') = λ`. -/
theorem pastC_ones (hL : PassageBlocks L) {Z : Matrix ι ι ℂ} {c : ℂ} (hZ : Z *ᵥ (fun _ => (1 : ℂ)) = c • fun _ => 1)
    (z : ι) : ∑ z', pastC L Z z z' = c • (1 : Matrix X X ℂ) := by
  simp only [pastC, Finset.sum_comm (γ := ι) (f := fun z' x => ∑ x', Z x x' • (L x' z' * L x z))]
  have e : ∀ x, ∑ z', ∑ x', Z x x' • (L x' z' * L x z) = c • L x z := fun x => by
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, ← Finset.sum_mul, hL.row, Matrix.one_mul]
    rw [← Finset.sum_smul]
    have := congrFun hZ x
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
  simp only [e, ← Finset.smul_sum, hL.col]

/-- The inner products of the images: `∑_{z,z'} (L_{x'z'} L_{xz})^* L_{y'z'} L_{yz} = [x = y][x' = y']`. -/
theorem sum_inner (hL : PassageBlocks L) (x x' y y' : ι) :
    ∑ z, ∑ z', (L x' z' * L x z)ᴴ * (L y' z' * L y z) = if x = y ∧ x' = y' then 1 else 0 := by
  have e : ∀ z z', (L x' z' * L x z)ᴴ * (L y' z' * L y z) = L x z * (L x' z' * L y' z') * L y z := fun z z' => by
    rw [conjTranspose_mul, hL.herm, hL.herm]; simp only [Matrix.mul_assoc]
  simp only [e, ← Finset.sum_mul, ← Finset.mul_sum, sum_col_mul hL]
  by_cases h' : x' = y'
  · simp only [if_pos h', Matrix.mul_one, sum_col_mul hL]
    by_cases h : x = y <;> simp [h, h']
  · simp [h']

/-- **The transport is a unitary** from `𝕏 ⊗ Mat` onto `Mat ⊗ 𝕏`. -/
theorem pastMap_unitary (hL : PassageBlocks L) : (pastMap L)ᴴ * pastMap L = 1 ∧ pastMap L * (pastMap L)ᴴ = 1 := by
  have h1 : (pastMap L)ᴴ * pastMap L = 1 := by
    ext ⟨ν, x, x'⟩ ⟨ν', y, y'⟩
    have key2 : ((pastMap L)ᴴ * pastMap L) (ν, (x, x')) (ν', (y, y')) =
        (∑ z, ∑ z', (L x' z' * L x z)ᴴ * (L y' z' * L y z)) ν ν' := by
      simp only [pastMap, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
        Matrix.sum_apply]
    rw [key2, sum_inner hL]
    by_cases h : x = y <;> by_cases h' : x' = y' <;> by_cases h'' : ν = ν' <;> simp [h, h', h'', Matrix.one_apply]
  exact ⟨h1, (mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp h1⟩


end SymPlGH.Paper.StepsTransport
