module

public import SymPlGH.Evaluation.Odd.Structure.OpenedAlgebra
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Core.SupportedFrobeniusProduct
public import SymPlGH.Core.FrobeniusRegularLeftAction
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks

/-!
# The cup of a commutative algebra with a symmetric self-passage

Let `(N, m, η)` be a special dagger Frobenius algebra of matrices with a passage `σ` of `N` through
itself that is its own inverse, is natural for the coproduct and the unit, and for which the product
is commutative in the sense of the passage, `m σ = m`. On the extension `N ⋈ N` of `N` by itself
through `σ` (the opened product `(m ⊗ m)(1 ⊗ σ ⊗ 1)`), the cup `K = mᴴ η`:

* `cup_passes`: is passed by `N` along both legs unchanged;
* `cup_leftAction`: **acts by left multiplication as `mᴴ m`**, so it is a self-adjoint idempotent element
  (`cup_leftAction_idem`, `cup_leftAction_adjoint`): left multiplication by the cup is the projection onto
  the image of the coproduct, `K (x ⊗ y) = Δ(x y)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The cup of an algebra, `mᴴ η`. -/
def algCup (m : Matrix N (N × N) ℂ) (η : Matrix N Unit ℂ) : Matrix (N × N) Unit ℂ := mᴴ * η

section Cup

variable {m : Matrix N (N × N) ℂ} {η : Matrix N Unit ℂ} {σ : Matrix (N × N) (N × N) ℂ}

/-- **The cup is passed along both legs**: a letter passing the coproduct and the unit passes the cup. -/
theorem cup_passes (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) :
    MatrixPassNatural unitCarrierPassage (successiveCablePassage σ σ) (algCup m η) :=
  natMul.mul natUnit

/-- The entries of the passage of the cup. -/
theorem cup_passes_apply (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) (y₀ u s y : N) :
    ∑ g₁, ∑ y₁, ∑ t, σ (y₀, u) (g₁, t) * σ (t, s) (y₁, y) * algCup m η (g₁, y₁) () =
      if y₀ = y then algCup m η (u, s) () else 0 := by
  have h := congrFun (congrFun (cup_passes natMul natUnit) (y₀, (u, s))) ((), y)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, successiveCablePassage, passageBlock, unitCarrierPassage, Matrix.submatrix_apply,
    Fintype.univ_punit, Finset.sum_singleton, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul] at h
  rw [← h]

/-- The passage of one leg of the cup, moved to the other leg. -/
theorem cup_leg_apply (hσ : σ * σ = 1) (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) (a b s' y : N) :
    ∑ y₁, σ (b, s') (y₁, y) * algCup m η (a, y₁) () = ∑ u, σ (a, b) (y, u) * algCup m η (u, s') () := by
  set F : N × N → ℂ := fun p => ∑ y₁, σ (p.2, s') (y₁, y) * algCup m η (p.1, y₁) () with hF
  set G : N × N → ℂ := fun p => if p.1 = y then algCup m η (p.2, s') () else 0 with hG
  have key : σ *ᵥ F = G := by
    funext p
    obtain ⟨y₀, u⟩ := p
    rw [hG]
    simp only
    rw [← cup_passes_apply natMul natUnit y₀ u s' y]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun _ _ => by ring
  have hFG : F = σ *ᵥ G := by rw [← key, Matrix.mulVec_mulVec, hσ, Matrix.one_mulVec]
  have h := congrFun hFG (a, b)
  rw [hF] at h
  simp only at h
  rw [h]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hG, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The passage of the first leg of the cup, moved to the second leg. -/
theorem cup_leg_apply' (hσ : σ * σ = 1) (hσh : σᴴ = σ)
    (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) (u t y₀ y₁ : N) :
    ∑ g₁, σ (u, t) (y₀, g₁) * algCup m η (g₁, y₁) () = ∑ s, algCup m η (u, s) () * σ (t, y₁) (s, y₀) := by
  have hc : ∀ a b c d : N, star (σ (a, b) (c, d)) = σ (c, d) (a, b) := fun a b c d => by
    have := congrFun (congrFun hσh (c, d)) (a, b)
    rw [Matrix.conjTranspose_apply] at this
    exact this
  -- the adjoint form of the passage of the cup
  have hP := cup_passes (m := m) (η := η) natMul natUnit
  have hu := (successiveCablePassage_unitary σ σ (by rw [hσh]; exact hσ) (by rw [hσh]; exact hσ)
    (by rw [hσh]; exact hσ) (by rw [hσh]; exact hσ)).1
  have hP' : algCup m η ⊗ₖ (1 : Matrix N N ℂ) = (successiveCablePassage σ σ)ᴴ *
      (((1 : Matrix N N ℂ) ⊗ₖ algCup m η) * (unitCarrierPassage : Matrix (N × Unit) (Unit × N) ℂ)) := by
    have h2 := congrArg (fun M => (successiveCablePassage σ σ)ᴴ * M) hP
    simp only [MatrixPassNatural] at h2
    rw [← h2, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  set H : N × N → ℂ := fun p => ∑ g₁, σ (u, p.1) (y₀, g₁) * algCup m η (g₁, p.2) () with hH
  set G' : N × N → ℂ := fun p => if p.2 = y₀ then algCup m η (u, p.1) () else 0 with hG'
  have key : σ *ᵥ H = G' := by
    funext p
    obtain ⟨s, y⟩ := p
    have h := congrFun (congrFun hP' ((u, s), y)) ((), y₀)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply, successiveCablePassage, passageBlock, unitCarrierPassage,
      Matrix.submatrix_apply, Fintype.univ_punit, Finset.sum_singleton, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, star_sum,
      star_mul', hc] at h
    rw [hG']
    simp only
    rw [h]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hH, Finset.mul_sum, Finset.sum_mul]
    rw [Fintype.sum_eq_single y₀ fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      if_neg hx]
    simp only [ite_true]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hHG : H = σ *ᵥ G' := by rw [← key, Matrix.mulVec_mulVec, hσ, Matrix.one_mulVec]
  have h := congrFun hHG (t, y₁)
  rw [hH] at h
  simp only at h
  rw [h]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hG', mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_cyc3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum_perm4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm

theorem star_ite_zero (p : Prop) [Decidable p] (a : ℂ) : star (if p then a else 0) = if p then star a else 0 := by
  split_ifs <;> simp

theorem sum_ite_outer {β : Type} [Fintype β] (u : N) (f : N → β → ℂ) :
    ∑ x, ∑ b, (if u = x then f x b else 0) = ∑ b, f u b := by
  rw [Fintype.sum_eq_single u fun x hx => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hx)]
  simp

theorem sum_ite_outer3 {β γ : Type} [Fintype β] [Fintype γ] (u : N) (f : N → β → γ → ℂ) :
    ∑ x, ∑ b, ∑ c, (if u = x then f x b c else 0) = ∑ b, ∑ c, f u b c := by
  rw [Fintype.sum_eq_single u fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    if_neg (Ne.symm hx)]
  simp

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)
include laws

theorem unit_left_apply (r x : N) : ∑ t, m r (t, x) * η t () = if r = x then 1 else 0 := by
  have h := congrFun (congrFun laws.leftUnit r) x
  simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, id] at h
  rw [← h]

theorem frobenius_apply (g y g₂ y₂ : N) :
    ∑ t, star (m t (g, y)) * m t (g₂, y₂) = ∑ b, m g (g₂, b) * star (m y₂ (b, y)) := by
  have h := congrFun (congrFun laws.frobenius (g, y)) (g₂, y₂)
  simp only [Matrix.mul_apply, multiplyFirstPair, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.prodAssoc_symm_apply,
    star_ite_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [h, sum_ite_outer3]
  simp

theorem frobenius_apply' (u y g y₂ : N) :
    ∑ r, star (m r (u, y)) * m r (g, y₂) = ∑ b, m y (b, y₂) * star (m g (u, b)) := by
  have h := congrFun (congrFun (congrArg Matrix.conjTranspose laws.frobenius) (u, y)) (g, y₂)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  simp only [Matrix.mul_apply, multiplyFirstPair, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.prodAssoc_symm_apply,
    star_ite_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, star_star] at h
  rw [h, sum_ite_outer]

omit laws in
theorem leftAction_apply {G : Type} [Fintype G] [DecidableEq G] (M : Matrix G (G × G) ℂ)
    (a : Matrix G Unit ℂ) (p q : G) : frobeniusLeftAction M a p q = ∑ k, M p (k, q) * a k () := by
  simp only [frobeniusLeftAction, Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The cup with the product on its second leg is the coproduct: `(1 ⊗ m)(K ⊗ 1) = mᴴ`. -/
theorem cup_mul_apply (u y y₂ : N) : ∑ y', algCup m η (u, y') () * m y (y', y₂) = star (m y₂ (u, y)) := by
  have e : ∀ y', algCup m η (u, y') () = ∑ t, star (m t (u, y')) * η t () := fun y' => by
    simp [algCup, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e2 : ∀ t, ∑ y', star (m t (u, y')) * η t () * m y (y', y₂) =
      η t () * ∑ r, star (m r (u, y)) * m r (t, y₂) := fun t => by
    rw [frobenius_apply' laws, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e2, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e3 : ∀ r, ∑ t, η t () * (star (m r (u, y)) * m r (t, y₂)) = star (m r (u, y)) *
      (if r = y₂ then 1 else 0) := fun r => by
    rw [← unit_left_apply laws r y₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The cup acts by left multiplication as `mᴴ m`** on the extension of the algebra by itself through a
symmetric self-passage for which the product is commutative. -/
theorem cup_leftAction (hσ : σ * σ = 1) (hσh : σᴴ = σ) (hcomm : m * σ = m)
    (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) :
    frobeniusLeftAction (openedMul m σᴴ m) (algCup m η) = mᴴ * m := by
  ext ⟨g, y⟩ ⟨g₂, y₂⟩
  rw [leftAction_apply, hσh]
  simp only [openedMul, Matrix.of_apply, Fintype.sum_prod_type]
  have hc : ∀ u, ∑ g₁, ∑ s, m g (g₁, s) * σ (g₁, s) (g₂, u) = m g (g₂, u) := fun u => by
    have := congrFun (congrFun hcomm g) (g₂, u)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type] at this
    exact this
  calc ∑ g₁, ∑ y₁, (∑ s, ∑ y', m g (g₁, s) * σ (s, y') (y₁, g₂) * m y (y', y₂)) * algCup m η (g₁, y₁) ()
      = ∑ g₁, ∑ s, ∑ y', m g (g₁, s) * m y (y', y₂) *
          ∑ y₁, σ (s, y') (y₁, g₂) * algCup m η (g₁, y₁) () := by
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ g₁, ∑ s, ∑ y', m g (g₁, s) * m y (y', y₂) *
          ∑ u, σ (g₁, s) (g₂, u) * algCup m η (u, y') () := by
        simp only [cup_leg_apply hσ natMul natUnit]
    _ = ∑ u, m g (g₂, u) * ∑ y', algCup m η (u, y') () * m y (y', y₂) := by
        simp only [← hc, Finset.sum_mul, Finset.mul_sum]
        have e1 : ∀ x x₁, ∑ x₂, ∑ i, m g (x, x₁) * m y (x₂, y₂) * (σ (x, x₁) (g₂, i) * algCup m η (i, x₂) ()) =
            ∑ i, ∑ x₂, m g (x, x₁) * σ (x, x₁) (g₂, i) * (algCup m η (i, x₂) () * m y (x₂, y₂)) :=
          fun x x₁ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        simp only [e1]
        have e2 : ∀ x, ∑ x₁, ∑ i, ∑ x₂, m g (x, x₁) * σ (x, x₁) (g₂, i) * (algCup m η (i, x₂) () * m y (x₂, y₂)) =
            ∑ i, ∑ x₁, ∑ x₂, m g (x, x₁) * σ (x, x₁) (g₂, i) * (algCup m η (i, x₂) () * m y (x₂, y₂)) :=
          fun x => Finset.sum_comm
        simp only [e2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        have e3 : ∀ x, ∑ x₁, ∑ x₂, m g (x, x₁) * σ (x, x₁) (g₂, u) * (algCup m η (u, x₂) () * m y (x₂, y₂)) =
            ∑ x₂, ∑ x₁, m g (x, x₁) * σ (x, x₁) (g₂, u) * (algCup m η (u, x₂) () * m y (x₂, y₂)) :=
          fun x => Finset.sum_comm
        simp only [e3]
        rw [Finset.sum_comm]
    _ = (mᴴ * m) (g, y) (g₂, y₂) := by
        simp only [cup_mul_apply laws]
        rw [Matrix.mul_apply, ← frobenius_apply laws]
        simp only [Matrix.conjTranspose_apply]

/-- **Left multiplication by the cup is a projection**: self-adjoint and idempotent. -/
theorem cup_leftAction_proj (hσ : σ * σ = 1) (hσh : σᴴ = σ) (hcomm : m * σ = m)
    (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) :
    (frobeniusLeftAction (openedMul m σᴴ m) (algCup m η))ᴴ =
        frobeniusLeftAction (openedMul m σᴴ m) (algCup m η) ∧
      frobeniusLeftAction (openedMul m σᴴ m) (algCup m η) *
          frobeniusLeftAction (openedMul m σᴴ m) (algCup m η) =
        frobeniusLeftAction (openedMul m σᴴ m) (algCup m η) := by
  rw [cup_leftAction laws hσ hσh hcomm natMul natUnit]
  refine ⟨by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc m, laws.special, Matrix.one_mul]

omit laws in
theorem rightAction_apply {G : Type} [Fintype G] [DecidableEq G] (M : Matrix G (G × G) ℂ)
    (a : Matrix G Unit ℂ) (p q : G) : frobeniusRightAction M a p q = ∑ k, M p (q, k) * a k () := by
  rw [frobeniusRightAction, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single q fun i hi => Finset.sum_eq_zero fun k _ => by
      simp [insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hi]]
  simp [insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **The cup acts by right multiplication as `mᴴ m`**, so it is central. -/
theorem cup_rightAction (hσ : σ * σ = 1) (hσh : σᴴ = σ) (hcomm : m * σ = m)
    (natMul : MatrixPassNatural σ (successiveCablePassage σ σ) mᴴ)
    (natUnit : MatrixPassNatural unitCarrierPassage σ η) :
    frobeniusRightAction (openedMul m σᴴ m) (algCup m η) = mᴴ * m := by
  ext ⟨g, y⟩ ⟨g₁, y₁⟩
  rw [rightAction_apply, hσh]
  simp only [openedMul, Matrix.of_apply, Fintype.sum_prod_type]
  have hc : ∀ s', ∑ y', ∑ y₂, m y (y', y₂) * σ (y', y₂) (s', y₁) = m y (s', y₁) := fun s' => by
    have := congrFun (congrFun hcomm y) (s', y₁)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type] at this
    exact this
  calc ∑ g₂, ∑ y₂, (∑ s, ∑ y', m g (g₁, s) * σ (s, y') (y₁, g₂) * m y (y', y₂)) * algCup m η (g₂, y₂) ()
      = ∑ s, ∑ y', ∑ y₂, m g (g₁, s) * m y (y', y₂) *
          ∑ g₂, σ (s, y') (y₁, g₂) * algCup m η (g₂, y₂) () := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [sum_perm4]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, ∑ y', ∑ y₂, m g (g₁, s) * m y (y', y₂) *
          ∑ s', algCup m η (s, s') () * σ (y', y₂) (s', y₁) := by
        simp only [cup_leg_apply' hσ hσh natMul natUnit]
    _ = ∑ s, m g (g₁, s) * ∑ s', algCup m η (s, s') () * m y (s', y₁) := by
        simp only [← hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [sum_cyc3]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          ring
    _ = (mᴴ * m) (g, y) (g₁, y₁) := by
        simp only [cup_mul_apply laws]
        rw [Matrix.mul_apply, ← frobenius_apply laws]
        simp only [Matrix.conjTranspose_apply]

end Cup

end SymPlGH.Paper.Section15
