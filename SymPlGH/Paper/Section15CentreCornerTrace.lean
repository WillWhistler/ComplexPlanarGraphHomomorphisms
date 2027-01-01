module

public import SymPlGH.Paper.Section15CentreWireFinal
public import SymPlGH.Paper.Section15CentreCorner
public import SymPlGH.Core.OpenedBaseColumn

@[expose] public section

attribute [local simp] Function.swap

/-!
# The image of the fine corner under the trace (Lemma 15.17(b), step 15.p.4)

At the stage `n` of the tower of a reference `(X₀, m₀, η₀)` in the standard form, let `Π₀ = |X₀|⁻¹ η₀ η₀ᴴ` and
`Λ(T) = T ⊗ 1 ⊗ ⋯ ⊗ 1` the lift of an operator of the base reference.

* `CentreTowerData.leftAction_chain`: the left multiplication by the image `K a` of a column of the base is `Λ(L a)`;
* `CentreTowerData.openedMul_closed`: an extension keeps the columns fixed by `Q ⊗ 1` closed under the product when
  the base keeps those fixed by `Q` and the passage commutes with `Q`; so the columns fixed by `Λ(Π₀)` (the columns
  with the unit at the base) are closed under the product at every stage (`fixed_mul`);
* `CentreTowerData.equal_fixed`: the equality elements are fixed by `Λ(Π₀)`;
* `CentreTowerData.trace_chain_stage`: **under the trace, the image of a base column is independent of the
  equality elements**: `tr((L(K a) ⊗ 1) y) = (tr L(K a) / |X_n|) tr y` for `y` in the algebra of the `L(e_ab) ⊗ 1`;
* `FineCut.chainCorner_trace`: the trace law of `FineCut.centreCornerRelations` at the centre wire of a component.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Closed

variable {X N : Type} [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N]

theorem kronQ_mul_apply {J : Type} (Q : Matrix X X ℂ) (B : Matrix (X × N) J ℂ) (x : X) (a : N) (j : J) :
    ((Q ⊗ₖ (1 : Matrix N N ℂ)) * B) (x, a) j = ∑ x', Q x x' * B (x', a) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Fintype.sum_eq_single a fun a' ha' => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ha']]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem mul_kronQ2_apply {I : Type} (A : Matrix I ((X × N) × (X × N)) ℂ) (Q : Matrix X X ℂ) (i : I) (x₁ : X)
    (a₁ : N) (x₂ : X) (a₂ : N) :
    (A * ((Q ⊗ₖ (1 : Matrix N N ℂ)) ⊗ₖ (Q ⊗ₖ (1 : Matrix N N ℂ)))) i ((x₁, a₁), (x₂, a₂)) =
      ∑ x₁', ∑ x₂', A i ((x₁', a₁), (x₂', a₂)) * (Q x₁' x₁ * Q x₂' x₂) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun x₁' _ => ?_
  rw [Fintype.sum_eq_single a₁ fun b hb => by simp [hb]]
  refine Finset.sum_congr rfl fun x₂' _ => ?_
  rw [Fintype.sum_eq_single a₂ fun b hb => by simp [hb]]
  simp

theorem sum4_dcab {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_cyc3 (fun a b c => f a b c d)

variable {m : Matrix X (X × X) ℂ} {ρ : Matrix (N × X) (X × N) ℂ} {mN : Matrix N (N × N) ℂ} {Q : Matrix X X ℂ}

/-- **An extension keeps the columns fixed by `Q ⊗ 1` closed under the product** when the base keeps the columns
fixed by `Q` closed and the passage commutes with `Q`. -/
theorem openedMul_closed (hQ : Q * m * (Q ⊗ₖ Q) = m * (Q ⊗ₖ Q))
    (hρ : (Q ⊗ₖ (1 : Matrix N N ℂ)) * ρᴴ = ρᴴ * ((1 : Matrix N N ℂ) ⊗ₖ Q)) :
    (Q ⊗ₖ (1 : Matrix N N ℂ)) * openedMul m ρᴴ mN * ((Q ⊗ₖ (1 : Matrix N N ℂ)) ⊗ₖ (Q ⊗ₖ (1 : Matrix N N ℂ))) =
      openedMul m ρᴴ mN * ((Q ⊗ₖ (1 : Matrix N N ℂ)) ⊗ₖ (Q ⊗ₖ (1 : Matrix N N ℂ))) := by
  have hρa : ∀ (s : X) (y' a₁ : N) (x₂ : X),
      ∑ x₂', ρᴴ (s, y') (a₁, x₂') * Q x₂' x₂ = ∑ s₀, Q s s₀ * ρᴴ (s₀, y') (a₁, x₂) := by
    intro s y' a₁ x₂
    have h := congrFun (congrFun hρ (s, y')) (a₁, x₂)
    rw [kronQ_mul_apply, mul_one_kron_apply] at h
    exact h.symm
  have hQa : ∀ (x x₁ s₀ : X), ∑ t, Q x t * (∑ x₁', ∑ s, m t (x₁', s) * (Q x₁' x₁ * Q s s₀)) =
      ∑ x₁', ∑ s, m x (x₁', s) * (Q x₁' x₁ * Q s s₀) := by
    intro x x₁ s₀
    have h := congrFun (congrFun hQ x) (x₁, s₀)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at h
    rw [← h]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [sum_cyc3]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have R : ∀ (x x₁ : X) (a a₁ a₂ : N) (x₂ : X),
      ∑ x₁', ∑ x₂', (∑ s, ∑ y', m x (x₁', s) * ρᴴ (s, y') (a₁, x₂') * mN a (y', a₂)) * (Q x₁' x₁ * Q x₂' x₂) =
        ∑ s₀, ∑ y', (∑ x₁', ∑ s, m x (x₁', s) * (Q x₁' x₁ * Q s s₀)) * (ρᴴ (s₀, y') (a₁, x₂) * mN a (y', a₂)) := by
    intro x x₁ a a₁ a₂ x₂
    calc _ = ∑ x₁', ∑ s, ∑ y', m x (x₁', s) * Q x₁' x₁ * mN a (y', a₂) *
          ∑ x₂', ρᴴ (s, y') (a₁, x₂') * Q x₂' x₂ := by
          refine Finset.sum_congr rfl fun x₁' _ => ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x₁', ∑ s, ∑ y', ∑ s₀, m x (x₁', s) * (Q x₁' x₁ * Q s s₀) * (ρᴴ (s₀, y') (a₁, x₂) * mN a (y', a₂)) := by
          simp only [hρa, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [sum4_dcab]
          simp only [Finset.sum_mul]
  ext ⟨x, a⟩ ⟨⟨x₁, a₁⟩, ⟨x₂, a₂⟩⟩
  rw [Matrix.mul_assoc, kronQ_mul_apply, mul_kronQ2_apply]
  simp only [mul_kronQ2_apply, openedMul, Matrix.of_apply]
  simp only [R]
  calc ∑ x', Q x x' * ∑ s₀, ∑ y', (∑ x₁', ∑ s, m x' (x₁', s) * (Q x₁' x₁ * Q s s₀)) *
        (ρᴴ (s₀, y') (a₁, x₂) * mN a (y', a₂))
      = ∑ s₀, ∑ y', (∑ x', Q x x' * ∑ x₁', ∑ s, m x' (x₁', s) * (Q x₁' x₁ * Q s s₀)) *
          (ρᴴ (s₀, y') (a₁, x₂) * mN a (y', a₂)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [sum_cyc3]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [hQa]

end Closed

theorem unitCarrierPassage_mul_adj {N : Type} [Fintype N] [DecidableEq N] :
    (unitCarrierPassage : Matrix (N × Unit) (Unit × N) ℂ) * (unitCarrierPassage : Matrix (N × Unit) (Unit × N) ℂ)ᴴ =
      1 := by
  ext ⟨a, u⟩ ⟨b, v⟩
  cases u; cases v
  simp [unitCarrierPassage, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  split_ifs <;> simp

namespace CentreTowerData

variable (D : CentreTowerData)

/-- The projection onto the unit of the base reference, `|X₀|⁻¹ η₀ η₀ᴴ`. -/
def baseProj : Matrix D.X₀ D.X₀ ℂ := ((Fintype.card D.X₀ : ℂ))⁻¹ • (D.η₀ * D.η₀ᴴ)

/-- **The lift of an operator of the base reference to the stage `n`**, `T ⊗ 1 ⊗ ⋯ ⊗ 1`. -/
def liftOp (T : Matrix D.X₀ D.X₀ ℂ) : (n : ℕ) → Matrix (D.stage n).X (D.stage n).X ℂ
  | 0 => T
  | n + 1 => (liftOp T n ⊗ₖ (1 : Matrix D.N D.N ℂ) : Matrix ((D.stage n).X × D.N) ((D.stage n).X × D.N) ℂ)

theorem liftOp_succ (T : Matrix D.X₀ D.X₀ ℂ) (n : ℕ) :
    D.liftOp T (n + 1) = (D.liftOp T n ⊗ₖ (1 : Matrix D.N D.N ℂ) :
      Matrix ((D.stage n).X × D.N) ((D.stage n).X × D.N) ℂ) := rfl

/-- **The left multiplication by the image of a base column is the lift of its left multiplication.** -/
theorem leftAction_chain : ∀ (n : ℕ) (a : Matrix D.X₀ Unit ℂ),
    frobeniusLeftAction (D.stage n).m ((D.stage n).chain.K * a) = D.liftOp (frobeniusLeftAction D.m₀ a) n
  | 0, a => by
    show frobeniusLeftAction D.m₀ ((1 : Matrix D.X₀ D.X₀ ℂ) * a) = frobeniusLeftAction D.m₀ a
    rw [Matrix.one_mul]
  | n + 1, a => by
    show frobeniusLeftAction (D.stage n).E.extMul ((D.stage n).E.extK * (D.stage n).chain.K * a) =
      D.liftOp (frobeniusLeftAction D.m₀ a) n ⊗ₖ (1 : Matrix D.N D.N ℂ)
    rw [Matrix.mul_assoc, PassedAlgebra.ext_leftAction_extK, leftAction_chain n a]

/-- **The adjoint of a lift keeps the unit when the adjoint of the operator keeps the base unit.** -/
theorem liftOp_adj_unit (T : Matrix D.X₀ D.X₀ ℂ) (s : ℂ) (h : Tᴴ * D.η₀ = s • D.η₀) :
    ∀ n : ℕ, (D.liftOp T n)ᴴ * (D.stage n).η = s • (D.stage n).η
  | 0 => h
  | n + 1 => by
    show (D.liftOp T n ⊗ₖ (1 : Matrix D.N D.N ℂ))ᴴ * columnTensor (D.stage n).η D.E₀.ηN =
      s • columnTensor (D.stage n).η D.E₀.ηN
    rw [conjTranspose_kronecker, conjTranspose_one, kronecker_mul_columnTensor, liftOp_adj_unit T s h n,
      Matrix.one_mul, columnTensor_smul_left]

theorem liftOp_mul (T U : Matrix D.X₀ D.X₀ ℂ) :
    ∀ n : ℕ, D.liftOp T n * D.liftOp U n = D.liftOp (T * U) n
  | 0 => rfl
  | n + 1 => by
    show (D.liftOp T n ⊗ₖ (1 : Matrix D.N D.N ℂ)) * (D.liftOp U n ⊗ₖ (1 : Matrix D.N D.N ℂ)) =
      D.liftOp (T * U) n ⊗ₖ (1 : Matrix D.N D.N ℂ)
    rw [← Matrix.mul_kronecker_mul, liftOp_mul T U n, Matrix.one_mul]

theorem unitNorm_mat : D.η₀ᴴ * D.η₀ = (Fintype.card D.X₀ : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  ext u v
  cases u; cases v
  rw [unitNormSq_of_std D.laws₀ D.std₀]
  simp

theorem baseProj_unit : D.baseProj * D.η₀ = D.η₀ := by
  by_cases h : (Fintype.card D.X₀ : ℂ) = 0
  · have : IsEmpty D.X₀ := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h)
    ext x
    exact isEmptyElim x
  · rw [baseProj, Matrix.smul_mul, Matrix.mul_assoc, unitNorm_mat, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ h, one_smul]

theorem baseProj_herm : D.baseProjᴴ = D.baseProj := by
  rw [baseProj, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀, Complex.star_def,
    Complex.conj_natCast]

/-- The unit of a stage is fixed by the lifted base projection. -/
theorem liftOp_baseProj_unit : ∀ n : ℕ, D.liftOp D.baseProj n * (D.stage n).η = (D.stage n).η
  | 0 => D.baseProj_unit
  | n + 1 => by
    show (D.liftOp D.baseProj n ⊗ₖ (1 : Matrix D.N D.N ℂ)) * columnTensor (D.stage n).η D.E₀.ηN =
      columnTensor (D.stage n).η D.E₀.ηN
    rw [kronecker_mul_columnTensor, liftOp_baseProj_unit n, Matrix.one_mul]

theorem m₀_unit_unit : D.m₀ * (D.η₀ ⊗ₖ D.η₀) = D.η₀ * (Matrix.of fun _ _ => (1 : ℂ) : Matrix Unit (Unit × Unit) ℂ) := by
  ext x ⟨u, v⟩
  cases u; cases v
  have hu := unit_left_apply D.laws₀
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply, mul_one,
    Fintype.univ_punit, Finset.sum_singleton]
  calc ∑ a, ∑ b, D.m₀ x (a, b) * (D.η₀ a () * D.η₀ b ()) = ∑ b, (∑ a, D.m₀ x (a, b) * D.η₀ a ()) * D.η₀ b () := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = D.η₀ x () := by simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The base product keeps the columns fixed by the base projection closed. -/
theorem baseProj_closed : D.baseProj * D.m₀ * (D.baseProj ⊗ₖ D.baseProj) = D.m₀ * (D.baseProj ⊗ₖ D.baseProj) := by
  have hk : D.baseProj ⊗ₖ D.baseProj = (D.η₀ ⊗ₖ D.η₀) *
      ((((Fintype.card D.X₀ : ℂ))⁻¹ • D.η₀ᴴ) ⊗ₖ (((Fintype.card D.X₀ : ℂ))⁻¹ • D.η₀ᴴ)) := by
    rw [← Matrix.mul_kronecker_mul]
    simp only [baseProj, Matrix.mul_smul]
  rw [hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc D.baseProj, m₀_unit_unit, ← Matrix.mul_assoc,
    baseProj_unit]

/-- The passage of the passed algebra through the base reference commutes with the base projection. -/
theorem ρ_baseProj : MatrixPassNatural D.E₀.ρ D.E₀.ρ D.baseProj := by
  have hu := D.E₀.refUnit
  unfold MatrixPassNatural at hu ⊢
  have hu' : ((1 : Matrix D.N D.N ℂ) ⊗ₖ D.η₀ᴴ) * D.E₀.ρ =
      (unitCarrierPassage : Matrix (D.N × Unit) (Unit × D.N) ℂ) * (D.η₀ᴴ ⊗ₖ (1 : Matrix D.N D.N ℂ)) := by
    have h := congrArg Matrix.conjTranspose hu
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one]
      at h
    calc ((1 : Matrix D.N D.N ℂ) ⊗ₖ D.η₀ᴴ) * D.E₀.ρ
        = (unitCarrierPassage : Matrix (D.N × Unit) (Unit × D.N) ℂ) *
            (unitCarrierPassage : Matrix (D.N × Unit) (Unit × D.N) ℂ)ᴴ *
            (((1 : Matrix D.N D.N ℂ) ⊗ₖ D.η₀ᴴ) * D.E₀.ρ) := by rw [unitCarrierPassage_mul_adj, Matrix.one_mul]
      _ = (unitCarrierPassage : Matrix (D.N × Unit) (Unit × D.N) ℂ) * ((D.η₀ᴴ ⊗ₖ (1 : Matrix D.N D.N ℂ)) *
            D.E₀.ρᴴ) * D.E₀.ρ := by rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, D.E₀.ρu, Matrix.mul_one]
  have hP : D.baseProj ⊗ₖ (1 : Matrix D.N D.N ℂ) = ((Fintype.card D.X₀ : ℂ))⁻¹ •
      ((D.η₀ ⊗ₖ (1 : Matrix D.N D.N ℂ)) * (D.η₀ᴴ ⊗ₖ (1 : Matrix D.N D.N ℂ))) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, baseProj, Matrix.smul_kronecker]
  have hP' : (1 : Matrix D.N D.N ℂ) ⊗ₖ D.baseProj = ((Fintype.card D.X₀ : ℂ))⁻¹ •
      (((1 : Matrix D.N D.N ℂ) ⊗ₖ D.η₀) * ((1 : Matrix D.N D.N ℂ) ⊗ₖ D.η₀ᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, baseProj, Matrix.kronecker_smul]
  rw [hP, hP', Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hu, Matrix.mul_assoc, Matrix.mul_assoc, hu']

/-- **The passage through a stage commutes with the lifted base projection.** -/
theorem ρ_liftOp : ∀ n : ℕ, MatrixPassNatural (D.stage n).ρ (D.stage n).ρ (D.liftOp D.baseProj n)
  | 0 => D.ρ_baseProj
  | n + 1 => (ρ_liftOp n).kronecker (MatrixPassNatural.one D.self.cN)

theorem ρ_liftOp_adj (n : ℕ) : (D.liftOp D.baseProj n ⊗ₖ (1 : Matrix D.N D.N ℂ)) * (D.stage n).ρᴴ =
    (D.stage n).ρᴴ * ((1 : Matrix D.N D.N ℂ) ⊗ₖ D.liftOp D.baseProj n) := by
  have h := D.ρ_liftOp n
  unfold MatrixPassNatural at h
  calc (D.liftOp D.baseProj n ⊗ₖ (1 : Matrix D.N D.N ℂ)) * (D.stage n).ρᴴ
      = (D.stage n).ρᴴ * ((D.stage n).ρ * (D.liftOp D.baseProj n ⊗ₖ (1 : Matrix D.N D.N ℂ))) * (D.stage n).ρᴴ := by
        rw [← Matrix.mul_assoc, (D.stage n).ρu, Matrix.one_mul]
    _ = _ := by rw [h, Matrix.mul_assoc, Matrix.mul_assoc, (D.stage n).ρu', Matrix.mul_one]

/-- **Each stage keeps the columns fixed by the lifted base projection closed under the product.** -/
theorem liftOp_closed : ∀ n : ℕ, D.liftOp D.baseProj n * (D.stage n).m *
    (D.liftOp D.baseProj n ⊗ₖ D.liftOp D.baseProj n) = (D.stage n).m * (D.liftOp D.baseProj n ⊗ₖ D.liftOp D.baseProj n)
  | 0 => D.baseProj_closed
  | n + 1 => openedMul_closed (liftOp_closed n) (D.ρ_liftOp_adj n)

/-- **The columns fixed by the lifted base projection are closed under the product.** -/
theorem fixed_mul (n : ℕ) {v w : Matrix (D.stage n).X Unit ℂ} (hv : D.liftOp D.baseProj n * v = v)
    (hw : D.liftOp D.baseProj n * w = w) :
    D.liftOp D.baseProj n * (frobeniusLeftAction (D.stage n).m v * w) = frobeniusLeftAction (D.stage n).m v * w := by
  rw [leftAction_mul_columnTensor, ← hv, ← hw, ← kronecker_mul_columnTensor, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    liftOp_closed, Matrix.mul_assoc]

/-- The lifted projection passes the column map of an extension. -/
theorem liftOp_extK (n : ℕ) : (D.liftOp D.baseProj n ⊗ₖ (1 : Matrix D.N D.N ℂ)) * (D.stage n).E.extK =
    (D.stage n).E.extK * D.liftOp D.baseProj n := by
  ext ⟨x, a⟩ y
  rw [kronQ_mul_apply, Matrix.mul_apply]
  simp only [extK_apply]
  simp [mul_comm]

theorem fixed_extCol (n : ℕ) {v : Matrix (D.stage n).X Unit ℂ} (hv : D.liftOp D.baseProj n * v = v) :
    D.liftOp D.baseProj (n + 1) * D.extCol n v = D.extCol n v := by
  show (D.liftOp D.baseProj n ⊗ₖ (1 : Matrix D.N D.N ℂ)) * ((D.stage n).E.extK * v) = (D.stage n).E.extK * v
  rw [← Matrix.mul_assoc, liftOp_extK, Matrix.mul_assoc, hv]

theorem fixed_newWire (n : ℕ) :
    ((D.liftOp D.baseProj n ⊗ₖ (1 : Matrix D.N D.N ℂ)) ⊗ₖ (1 : Matrix D.N D.N ℂ)) * (D.stage n).newWire =
      (D.stage n).newWire := by
  ext ⟨⟨x, a⟩, b⟩ u
  rw [kronQ_mul_apply, Fintype.sum_prod_type]
  have hη := congrFun (congrFun (D.liftOp_baseProj_unit n) x) u
  rw [Matrix.mul_apply] at hη
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, CentreStage.newWire, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← hη, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The wire columns are fixed by the lifted base projection.** -/
theorem fixed_wire : ∀ (n : ℕ) (i : Fin n), D.liftOp D.baseProj (n + 1) * D.wireCol n i = D.wireCol n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      have h := D.fixed_newWire n
      rw [← CentreStage.succ_wire_last] at h
      exact h
    | cast i =>
      have h1 : D.wireCol (n + 1) i.castSucc =
          ((D.stage n).E.extK ⊗ₖ (1 : Matrix D.N D.N ℂ)) * (D.stage n).wire i := (D.stage n).succ_wire_castSucc i
      have ih := fixed_wire n i
      have key : ((D.liftOp D.baseProj n ⊗ₖ (1 : Matrix D.N D.N ℂ)) ⊗ₖ (1 : Matrix D.N D.N ℂ)) *
          ((D.stage n).E.extK ⊗ₖ (1 : Matrix D.N D.N ℂ)) =
          ((D.stage n).E.extK ⊗ₖ (1 : Matrix D.N D.N ℂ)) * (D.liftOp D.baseProj n ⊗ₖ (1 : Matrix D.N D.N ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, liftOp_extK, Matrix.mul_kronecker_mul]
      rw [h1]
      erw [← Matrix.mul_assoc, key, Matrix.mul_assoc, ih]

/-- **The equality elements are fixed by the lifted base projection.** -/
theorem fixed_equal : ∀ (n : ℕ) (i j : Fin n),
    D.liftOp D.baseProj n * (D.stage n).equal i j = (D.stage n).equal i j
  | 0, i, _ => i.elim0
  | n + 1, i, j => by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        have h := D.liftOp_baseProj_unit (n + 1)
        rw [show (D.stage (n + 1)).η = (D.stage (n + 1)).equal (Fin.last n) (Fin.last n) from
          ((D.stage n).succ_equal_last_last).symm] at h
        exact h
      | cast j =>
        rw [show (D.stage (n + 1)).equal (Fin.last n) j.castSucc = D.wireCol n j from
          (D.stage n).succ_equal_last_castSucc j]
        exact D.fixed_wire n j
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [show (D.stage (n + 1)).equal i.castSucc (Fin.last n) = D.wireCol n i from
          (D.stage n).succ_equal_castSucc_last i]
        exact D.fixed_wire n i
      | cast j =>
        rw [show (D.stage (n + 1)).equal i.castSucc j.castSucc = D.extCol n ((D.stage n).equal i j) from
          (D.stage n).succ_equal_castSucc_castSucc i j]
        exact D.fixed_extCol n (fixed_equal n i j)

theorem chain_unit : ∀ (n : ℕ) (a : Matrix D.X₀ Unit ℂ),
    ((D.stage n).ηᴴ * ((D.stage n).chain.K * a)) () () = (Fintype.card D.N : ℂ) ^ n * ((D.η₀ᴴ * a) () ())
  | 0, a => by
    show (D.η₀ᴴ * ((1 : Matrix D.X₀ D.X₀ ℂ) * a)) () () = _
    rw [Matrix.one_mul, pow_zero, one_mul]
  | n + 1, a => by
    show (((D.stage n).E.extUnit)ᴴ * ((D.stage n).E.extK * (D.stage n).chain.K * a)) () () = _
    rw [← PassedAlgebra.extK_unit, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((D.stage n).E.extK)ᴴ, PassedAlgebra.extK_iso, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_apply, chain_unit n a, smul_eq_mul, pow_succ]
    ring

theorem card_stage : ∀ n : ℕ, (Fintype.card (D.stage n).X : ℂ) =
    (Fintype.card D.X₀ : ℂ) * (Fintype.card D.N : ℂ) ^ n
  | 0 => by rw [pow_zero, mul_one]; rfl
  | n + 1 => by
    show (Fintype.card ((D.stage n).X × D.N) : ℂ) = _
    rw [Fintype.card_prod, Nat.cast_mul, card_stage n, pow_succ]
    ring

theorem col_mul_unit {Y : Type} [Fintype Y] (w : Matrix Y Unit ℂ) (M : Matrix Unit Unit ℂ) :
    w * M = M () () • w := by
  ext y u
  cases u
  simp [Matrix.mul_apply, mul_comm]

/-- **The pairing with the unit of a lifted base column against a column with the unit at the base.** -/
theorem chain_fixed_pairing (n : ℕ) (a : Matrix D.X₀ Unit ℂ) (v : Matrix (D.stage n).X Unit ℂ)
    (hv : D.liftOp D.baseProj n * v = v) :
    (Fintype.card D.X₀ : ℂ) * (((D.stage n).ηᴴ * (frobeniusLeftAction (D.stage n).m ((D.stage n).chain.K * a) * v))
      () ()) = (Fintype.card D.X₀ : ℂ) * ((Fintype.card D.X₀ : ℂ))⁻¹ * ((D.η₀ᴴ * a) () ()) *
        (((D.stage n).ηᴴ * v) () ()) := by
  set T := frobeniusLeftAction D.m₀ a * D.baseProj with hT
  set s : ℂ := ((Fintype.card D.X₀ : ℂ))⁻¹ * ((D.η₀ᴴ * ((frobeniusLeftAction D.m₀ a)ᴴ * D.η₀)) () ()) with hs
  have hTs : Tᴴ * D.η₀ = s • D.η₀ := by
    rw [hT, conjTranspose_mul, baseProj_herm, baseProj, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, col_mul_unit, smul_smul]
  have hstar : star s = ((Fintype.card D.X₀ : ℂ))⁻¹ * ((D.η₀ᴴ * a) () ()) := by
    rw [hs, star_mul', star_inv₀, Complex.star_def, Complex.conj_natCast]
    congr 1
    have h := congrFun (congrFun (show (D.η₀ᴴ * ((frobeniusLeftAction D.m₀ a)ᴴ * D.η₀))ᴴ =
      D.η₀ᴴ * a by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
          Matrix.mul_assoc, SymPlGH.Evaluation.Odd.Fine.leftAction_unit D.laws₀]) ()) ()
    rw [Matrix.conjTranspose_apply] at h
    exact h
  have hlift : (D.stage n).ηᴴ * (D.liftOp T n * v) = star s • ((D.stage n).ηᴴ * v) := by
    have h := D.liftOp_adj_unit T s hTs n
    calc (D.stage n).ηᴴ * (D.liftOp T n * v) = ((D.liftOp T n)ᴴ * (D.stage n).η)ᴴ * v := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [h, conjTranspose_smul, Matrix.smul_mul]
  rw [leftAction_chain]
  conv_lhs => rw [← hv]
  rw [← Matrix.mul_assoc (D.liftOp (frobeniusLeftAction D.m₀ a) n) (D.liftOp D.baseProj n) v, liftOp_mul, ← hT,
    hlift, Matrix.smul_apply, smul_eq_mul, hstar]
  ring

/-- **Under the trace, the image of a base column is independent of the equality elements**: for `y` in the algebra
generated by the `L(e_ab) ⊗ 1`, `tr((L(K a) ⊗ 1) y) = (tr L(K a) / |X_n|) tr y`. -/
theorem trace_chain_stage (n : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] (a : Matrix D.X₀ Unit ℂ)
    (y : Matrix ((D.stage n).X × Q) ((D.stage n).X × Q) ℂ)
    (hy : y ∈ Algebra.adjoin ℂ {x | ∃ i j : Fin n,
      x = frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) ⊗ₖ (1 : Matrix Q Q ℂ)}) :
    ((frobeniusLeftAction (D.stage n).m ((D.stage n).chain.K * a) ⊗ₖ (1 : Matrix Q Q ℂ)) * y).trace =
      ((frobeniusLeftAction (D.stage n).m ((D.stage n).chain.K * a)).trace /
        (Fintype.card (D.stage n).X : ℂ)) * y.trace := by
  let T : Subalgebra ℂ (Matrix ((D.stage n).X × Q) ((D.stage n).X × Q) ℂ) :=
    { carrier := {M | ∃ v : Matrix (D.stage n).X Unit ℂ, D.liftOp D.baseProj n * v = v ∧
        M = frobeniusLeftAction (D.stage n).m v ⊗ₖ (1 : Matrix Q Q ℂ)}
      mul_mem' := by
        rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨frobeniusLeftAction (D.stage n).m v * w, D.fixed_mul n hv hw, by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, leftAction_leftAction (D.stage n).laws]⟩
      one_mem' := ⟨(D.stage n).η, D.liftOp_baseProj_unit n, by
        rw [show frobeniusLeftAction (D.stage n).m (D.stage n).η = 1 from (D.stage n).laws.leftUnit,
          Matrix.one_kronecker_one]⟩
      add_mem' := by
        rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨v + w, by rw [Matrix.mul_add, hv, hw], by rw [leftAction_add_point, Matrix.add_kronecker]⟩
      zero_mem' := ⟨0, Matrix.mul_zero _, by
        rw [show frobeniusLeftAction (D.stage n).m 0 = 0 by ext p q; simp [leftAction_apply],
          Matrix.zero_kronecker]⟩
      algebraMap_mem' := fun r => ⟨r • (D.stage n).η, by rw [Matrix.mul_smul, D.liftOp_baseProj_unit n], by
        rw [Algebra.algebraMap_eq_smul_one, leftAction_smul_point,
          show frobeniusLeftAction (D.stage n).m (D.stage n).η = 1 from (D.stage n).laws.leftUnit,
          Matrix.smul_kronecker, Matrix.one_kronecker_one]⟩ }
  have hle : Algebra.adjoin ℂ {x | ∃ i j : Fin n,
      x = frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) ⊗ₖ (1 : Matrix Q Q ℂ)} ≤ T :=
    Algebra.adjoin_le fun _ ⟨i, j, h⟩ => ⟨(D.stage n).equal i j, D.fixed_equal n i j, h⟩
  obtain ⟨v, hv, rfl⟩ := hle hy
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_kronecker,
    ← leftAction_leftAction (D.stage n).laws, ← (D.stage n).std, ← (D.stage n).std, ← (D.stage n).std,
    chain_unit, card_stage]
  have key := D.chain_fixed_pairing n a v hv
  have hN : (Fintype.card D.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hc : (Fintype.card D.X₀ : ℂ) = 0
  · have he : IsEmpty (D.stage n).X := by
      have h0 : Fintype.card (D.stage n).X = 0 := by
        have := D.card_stage n
        rw [hc, zero_mul] at this
        exact_mod_cast this
      exact Fintype.card_eq_zero_iff.mp h0
    have hz : ((D.stage n).ηᴴ * (frobeniusLeftAction (D.stage n).m ((D.stage n).chain.K * a) * v)) () () = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_of_isEmpty _
    rw [hz, hc]
    simp
  · have key' : ((D.stage n).ηᴴ * (frobeniusLeftAction (D.stage n).m ((D.stage n).chain.K * a) * v)) () () =
        ((Fintype.card D.X₀ : ℂ))⁻¹ * ((D.η₀ᴴ * a) () ()) * (((D.stage n).ηᴴ * v) () ()) :=
      mul_left_cancel₀ hc (key.trans (by ring))
    rw [key']
    field_simp

end CentreTowerData

namespace FineCut

open SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The trace law of the corner at the centre wire of a component**: under the trace, the image of the corner of
the fine cut is independent of the equality elements. -/
theorem chainCorner_trace : ∀ y ∈ Algebra.adjoin ℂ {x | ∃ a b, x = towerEqual (FineCut.centreWire c) a b},
    ((chainCorner (FineCut.centreWire c) ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y
      (FineCut.centreWire c).host.Y ℂ)) * y).trace =
      ((chainCorner (FineCut.centreWire c)).trace / (Fintype.card (FineCut.centreWire c).centreRef.X : ℂ)) *
        y.trace :=
  fun y hy => (FineCut.centreWire c).towerData.trace_chain_stage (FineCut.centreWire c).z
    (FineCut.centreWire c).host.Y (c.V * c.Vᴴ * c.R.unitCol) y hy

end FineCut



end SymPlGH.Paper.Section15
