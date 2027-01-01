module

public import SymPlGH.Paper.Section15StepsBundlesPairCross
public import SymPlGH.Paper.Section15StepsBundlesFreeLists
public import SymPlGH.Paper.Section15StepsBundlesFreeCross
public import SymPlGH.Paper.Section15StepsBundlesStringPass
public import SymPlGH.Paper.Section15StepsBundlesLongerListsAssembled
public import SymPlGH.Paper.Section15StepsBundlesTailRight
public import SymPlGH.Paper.Section15StepsBundlesLiftTauLaws

/-!
# Section 15.11, Lemma 15.57: the lift at the first numbers passes a string as the bundle does

Over the list algebra `𝒜 = 𝒪 ⊗ 𝒪'` with two numbers of each kind, the lift `X^♮₁` of an object at the first numbers is
`X̲ ⊗ 𝒪'` (Lemma 15.56). Read on the free modules `X^♮₁ ⊗_𝒜 (𝒜 ⊗ T) = X^♮₁ ⊗ T` and
`(𝒜 ⊗ T) ⊗_𝒜 X^♮₁ = T ⊗ X^♮₁` (`freeRA`, `freeLA`), its passage through a string `T` of legs, on the vectors
`(x ⊗ 𝟙) ⊗ t`, is the passage `R̲_{X,T}` of the bundle with the unit of `𝒪'` inserted:

  `freeLA^* R_{X^♮₁,T} freeRA ((x ⊗ 𝟙) ⊗ t) = (1 ⊗ (· ⊗ 𝟙)) R̲_{X,T} (x ⊗ t)`

(proof of Lemma 15.57). The passage over `𝒜` is the passage over `𝒪` beside the identity of `𝒪'`, the further list of
the string carried through the lift by `τ` (Lemma 15.56(c)); the further lists act on `X̲ ⊗ 𝒪'` by self-adjoint
projections, and on the products balanced in the further lists the comparison of the targets reads the unit of `𝒪'`.

* `furtherSlice`, `longPassOut_eq_slices`, `longPassOut_unit_of_balanced`: the comparison of the targets row by row of
  the further lists, and on balanced products;
* `longPassIn_pairOnesIns`: the comparison of the sources on `(x ⊗ 𝟙) ⊗ (𝟙 ⊗ t)`;
* `herm_of_orthogonal`, `sum_passLeftAct_mul_adj`: the points of `𝒪'` act by self-adjoint projections;
* `longOut_mul_unitIns`, `frameProd_tailVec`, `adjRight_tailVec_eq_slice`: the units and the further lists through `Γ`;
* `freeL_eq_freeLA`, `freeR_eq_freeRA`, `free_corner`: the passages read through the free modules at the units;
* `firstPass_ones_of_passage`: the statement for any passage over `𝒜` beside the identity of `𝒪'`;
* `bundleFirst_pass_ones`: the statement for the lift of a bundle at the first numbers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Slices

variable {U U' V R T Z : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype V]
  [DecidableEq V] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]

/-- **The rows of `Γ : U' → U ⊗ ℛ` at one further list `ρ`**: `Γ_ρ(u, u') = Γ((u, ρ), u')`. -/
def furtherSlice (Γ : Matrix (U × R) U' ℂ) (ρ : R) : Matrix U U' ℂ := Matrix.of fun u u' => Γ (u, ρ) u'

theorem longPassOut_eq_slices (Γ : Matrix (U × R) U' ℂ) (τ : Matrix (V × R) (R × V) ℂ)
    (m : Matrix R (R × R) ℂ) :
    longPassOut Γ τ m = (∑ ρ, furtherSlice Γ ρ ⊗ₖ passLeftAct m τ (Pi.single ρ 1)).submatrix
      (Equiv.prodAssoc U V R) id := by
  ext ⟨⟨u, v⟩, r⟩ ⟨u', ⟨v', r'⟩⟩
  simp only [longPassOut, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, furtherSlice, passLeftAct_single_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun b _ => by ring

theorem furtherSlice_mul_adj (Γ : Matrix (U × R) U' ℂ) (hΓ : Γ * Γᴴ = 1) (ρ : R) :
    furtherSlice Γ ρ * (furtherSlice Γ ρ)ᴴ = 1 := by
  ext u u₂
  have e := congrFun (congrFun hΓ (u, ρ)) (u₂, ρ)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true] at e
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, furtherSlice, Matrix.of_apply, Matrix.one_apply] using e

theorem sum_adj_mul_furtherSlice (Γ : Matrix (U × R) U' ℂ) (A : Matrix U T ℂ) :
    ∑ ρ, Aᴴ * furtherSlice Γ ρ = (Matrix.of fun (p : U × R) (x : T) => A p.1 x)ᴴ * Γ := by
  ext x u'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, furtherSlice, Matrix.of_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- `Γ^* (1 ⊗ e_ρ) Γ` is the Gram matrix of the rows of `Γ` at `ρ`. -/
theorem furtherSlice_gram (Γ : Matrix (U × R) U' ℂ) (ρ : R) :
    (furtherSlice Γ ρ)ᴴ * furtherSlice Γ ρ =
      Γᴴ * ((1 : Matrix U U ℂ) ⊗ₖ Matrix.diagonal (Pi.single ρ 1)) * Γ := by
  ext u₁ u₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, furtherSlice, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Pi.single_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem conj_kron_assoc_unit (u : Matrix U T ℂ) :
    ((u ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix R R ℂ))ᴴ =
      (uᴴ ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ)).submatrix (Equiv.prodAssoc T V R) (Equiv.prodAssoc U V R) := by
  ext ⟨⟨x, v⟩, r⟩ ⟨⟨w, v'⟩, r'⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.one_apply, Prod.mk.injEq, star_mul', apply_ite star, star_one, star_zero]
  rcases eq_or_ne v' v with h1 | h1 <;> rcases eq_or_ne r' r with h2 | h2
  · subst h1 h2; simp
  · simp [h2, h2.symm]
  · simp [h1, h1.symm]
  · simp [h1, h1.symm, h2.symm]

/-- **On the products balanced in the further lists, the target comparison reads the unit**: if
`(1 ⊗ l(e_ρ)) y = (Γ_ρ^* Γ_ρ ⊗ 1) y` for every further list `ρ`, then
`((u ⊗ 1) ⊗ 1)^* longPassOut Γ τ m y = (u' ⊗ 1)^* y`, where `Γ u' = u ⊗ 𝟙`. -/
theorem longPassOut_unit_of_balanced (Γ : Matrix (U × R) U' ℂ) (hΓ : Γ * Γᴴ = 1) (hΓ' : Γᴴ * Γ = 1)
    (τ : Matrix (V × R) (R × V) ℂ) (m : Matrix R (R × R) ℂ) (u : Matrix U T ℂ) (u' : Matrix U' T ℂ)
    (hu : Γ * u' = Matrix.of fun (p : U × R) (x : T) => u p.1 x) (y : Matrix (U' × (V × R)) Z ℂ)
    (hy : ∀ ρ, ((1 : Matrix U' U' ℂ) ⊗ₖ passLeftAct m τ (Pi.single ρ 1)) * y =
      (((furtherSlice Γ ρ)ᴴ * furtherSlice Γ ρ) ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ)) * y) :
    ((u ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (longPassOut Γ τ m * y) =
      ((u' ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ))ᴴ * y).submatrix (Equiv.prodAssoc T V R) id := by
  have hu' : u'ᴴ = ∑ ρ, uᴴ * furtherSlice Γ ρ := by
    rw [sum_adj_mul_furtherSlice, ← hu, conjTranspose_mul, Matrix.mul_assoc, hΓ', Matrix.mul_one]
  have hslice : ∀ ρ, (furtherSlice Γ ρ ⊗ₖ passLeftAct m τ (Pi.single ρ 1)) * y =
      (furtherSlice Γ ρ ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ)) * y := by
    intro ρ
    rw [show furtherSlice Γ ρ ⊗ₖ passLeftAct m τ (Pi.single ρ 1) =
        (furtherSlice Γ ρ ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ)) *
          ((1 : Matrix U' U' ℂ) ⊗ₖ passLeftAct m τ (Pi.single ρ 1)) by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], Matrix.mul_assoc, hy, ← Matrix.mul_assoc,
      ← mul_kronecker_mul, ← Matrix.mul_assoc, furtherSlice_mul_adj Γ hΓ, Matrix.one_mul, Matrix.mul_one]
  have hS : (∑ ρ, furtherSlice Γ ρ ⊗ₖ passLeftAct m τ (Pi.single ρ 1)) * y =
      ((∑ ρ, furtherSlice Γ ρ) ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ)) * y := by
    rw [Matrix.sum_mul, ← sum_kron_const, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => hslice ρ
  rw [longPassOut_eq_slices, ← Matrix.submatrix_id_id y, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.submatrix_id_id, hS, conj_kron_assoc_unit, Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_sum, ← hu', conjTranspose_kronecker, conjTranspose_one]

end Slices

section Ones

theorem sum5_firstPass {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ e, ∑ d, ∑ b, ∑ a, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e =
      ∑ p : A × B × C × D × E, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ e, ∑ d, ∑ b, ∑ a, f a b c d e =
      ∑ p : C × E × D × B × A, f p.2.2.2.2 p.2.2.2.1 p.1 p.2.2.1 p.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.2, p.2.2.2.1, p.2.1, p.1)
      invFun := fun p => (p.2.2.2.2, p.2.2.2.1, p.1, p.2.2.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

variable {F : CodeFamily Bool} {Pn : ℕ} (t : Fin Pn → Bool) {U U' V T K I : Type} [Fintype U] [DecidableEq U]
  [Fintype U'] [DecidableEq U'] [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T] [Fintype K]
  [DecidableEq K] [Fintype I] [DecidableEq I]

/-- **`A ⊗ 1` on `x ⊗ 𝟙`** is `A x ⊗ 𝟙`, for a map `A` between two wires. -/
theorem kron_one_mul_pairOnesIns (A : Matrix K I ℂ) :
    (A ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * pairOnesIns t I = pairOnesIns t K * A := by
  ext ⟨k, o⟩ i
  rw [mul_pairOnesIns_apply, pairOnesIns_mul_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The source comparison on `(x ⊗ 𝟙) ⊗ u'`**, for `Γ u' = u ⊗ 𝟙` and a passage `Φ` that carries the unit across: the
further list `𝟙` of the object passes `u` and is multiplied with that of the string, which is `𝟙`. -/
theorem longPassIn_pairOnesIns (Γ : Matrix (U × F.Tup t) U' ℂ) (Φ : Matrix (U × F.Tup t) (F.Tup t × U) ℂ)
    (m : Matrix (F.Tup t) (F.Tup t × F.Tup t) ℂ) (hm : ∀ z x : F.Tup t, ∑ y, m z (x, y) = if z = x then 1 else 0)
    (hΦ : UnitAcross Φ) (u : Matrix U T ℂ) (u' : Matrix U' T ℂ)
    (hu : Γ * u' = Matrix.of fun (p : U × F.Tup t) (x : T) => u p.1 x) :
    longPassIn (V := V) Γ Φ m * (pairOnesIns t V ⊗ₖ u') = pairOnesIns t (V × U) * ((1 : Matrix V V ℂ) ⊗ₖ u) := by
  ext ⟨⟨v, w⟩, r⟩ ⟨x, x₀⟩
  have hu1 : ∀ u₁ r₁, ∑ u'', Γ (u₁, r₁) u'' * u' u'' x₀ = u u₁ x₀ := fun u₁ r₁ => by
    have e := congrFun (congrFun hu (u₁, r₁)) x₀
    simpa only [Matrix.mul_apply, Matrix.of_apply] using e
  rw [pairOnesIns_mul_apply]
  have hΦ' : ∀ b u₁, ∑ r', Φ (w, b) (r', u₁) = if w = u₁ then 1 else 0 := fun b u₁ => hΦ w b u₁
  have lhs : (longPassIn (V := V) Γ Φ m * (pairOnesIns t V ⊗ₖ u') : Matrix ((V × U) × F.Tup t) (V × T) ℂ)
      ((v, w), r) (x, x₀) =
      (if v = x then 1 else 0) * ∑ r', ∑ u'', longPassFurther Γ Φ m (w, r) (r', u'') * u' u'' x₀ := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, longPassIn, Matrix.of_apply, Matrix.kroneckerMap_apply,
      pairOnesIns, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [lhs]
  have inner : ∑ r', ∑ u'', longPassFurther Γ Φ m (w, r) (r', u'') * u' u'' x₀ = u w x₀ := by
    simp only [longPassFurther, Matrix.of_apply]
    calc ∑ r', ∑ u'', (∑ u₁, ∑ r₁, ∑ b, Γ (u₁, r₁) u'' * Φ (w, b) (r', u₁) * m r (b, r₁)) * u' u'' x₀
        = ∑ u₁, ∑ b, (∑ r', Φ (w, b) (r', u₁)) * (∑ r₁, m r (b, r₁) * ∑ u'', Γ (u₁, r₁) u'' * u' u'' x₀) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [sum5_firstPass]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = u w x₀ := by
          simp only [hu1, hΦ', ← Finset.sum_mul, hm, ite_mul, one_mul, zero_mul]
          simp
  rw [inner]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]

end Ones

section Herm

variable {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

/-- **Orthogonal idempotents with `∑ A_ρ A_ρ^* = 1` are self-adjoint.** -/
theorem herm_of_orthogonal (A : R → Matrix W W ℂ) (hA : ∀ σ ρ, A σ * A ρ = if σ = ρ then A σ else 0)
    (hs : ∑ ρ, A ρ * (A ρ)ᴴ = 1) (σ : R) : (A σ)ᴴ = A σ := by
  have e : A σ = A σ * (A σ)ᴴ := by
    calc A σ = A σ * ∑ ρ, A ρ * (A ρ)ᴴ := by rw [hs, Matrix.mul_one]
      _ = A σ * (A σ)ᴴ := by
          simp only [Matrix.mul_sum, ← Matrix.mul_assoc, hA, ite_mul, Matrix.zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
  rw [e, conjTranspose_mul, conjTranspose_conjTranspose]

/-- **`∑ A_ρ A_ρ^* = 1` for the actions of the points through a unitary passage**, when the product of `ℛ` is that of
functions: `A_ρ = passLeftAct m τ (e_ρ)`. -/
theorem sum_passLeftAct_mul_adj (m : Matrix R (R × R) ℂ) (hm : ∀ z x y, m z (x, y) = if x = z ∧ y = z then 1 else 0)
    (τ : Matrix (W × R) (R × W) ℂ) (hτ : τ * τᴴ = 1) :
    ∑ ρ, passLeftAct m τ (Pi.single ρ 1) * (passLeftAct m τ (Pi.single ρ 1))ᴴ = 1 := by
  have hA : ∀ ρ (w : W) (r : R) (w' : W) (r' : R), passLeftAct m τ (Pi.single ρ 1) (w, r) (w', r') =
      if r' = r then τ (w, r) (ρ, w') else 0 := by
    intro ρ w r w' r'
    rw [passLeftAct_single_apply]
    simp only [hm, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext ⟨w, r⟩ ⟨w', r'⟩
  have e := congrFun (congrFun hτ (w, r)) (w', r')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hA,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hr : r = r'
  · subst hr
    simpa only [ite_true] using e
  · simp [hr, Ne.symm hr]

end Herm


section Further

variable (F : CodeFamily Bool) {N Pn : ℕ} (s : Fin N → Bool) (t : Fin Pn → Bool) {Y : Type} [Fintype Y]
  [DecidableEq Y]

/-- **`Γ` carries the unit of `𝒩'` beside `T` to the unit of `𝒩` beside `T`, beside the unit of `ℛ`**:
`Γ (𝟙 ⊗ y) = (𝟙 ⊗ y) ⊗ 𝟙`. -/
theorem longOut_mul_unitIns (Pc : F.Carrier Y) :
    longOut F s t Pc * unitIns (F := F) (CodeFamily.appendSort t s) Y =
      Matrix.of fun (p : (F.Tup s × Y) × F.Tup t) (y : Y) => unitIns (F := F) s Y p.1 y := by
  ext ⟨⟨z, y⟩, r⟩ y'
  have hU := framePassage_unitAcross F t Pc y r y'
  have e2 : ∀ (a : F.Tup t), F.framePassage Pc t (y, r) (a, y') = cableBlocks (fun i => Pc.pass (t i)) r a y y' :=
    fun _ => rfl
  simp only [e2] at hU
  rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin t s]
  simp only [longOut_apply, unitIns, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact hU

/-- **The product of two elements on the further numbers only** is the product of `ℛ`. -/
theorem frameProd_tailVec (x y : F.Tup t → ℂ) :
    F.frameProd (CodeFamily.appendSort t s) (tailVec F s t x) (tailVec F s t y) = tailVec F s t (F.frameProd t x y) := by
  funext w
  rw [← F.tupJoin_tupSplit t s w]
  generalize (F.tupSplit t s w).1 = z
  generalize (F.tupSplit t s w).2 = zt
  have hr : ∀ a, ∑ b, F.frameMul (CodeFamily.appendSort t s) (F.tupJoin t s z zt) (a, b) * tailVec F s t y b =
      rightMulM (F.frameMul (CodeFamily.appendSort t s)) (fun w => y (F.tupSplit t s w).2) (F.tupJoin t s z zt) a :=
    fun a => rfl
  calc F.frameProd (CodeFamily.appendSort t s) (tailVec F s t x) (tailVec F s t y) (F.tupJoin t s z zt)
      = ∑ a, rightMulM (F.frameMul (CodeFamily.appendSort t s)) (fun w => y (F.tupSplit t s w).2)
          (F.tupJoin t s z zt) a * tailVec F s t x a := by
        simp only [CodeFamily.frameProd, ← hr, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ xt, rightMulM (F.frameMul t) y zt xt * x xt := by
        rw [F.sum_tupJoin t s]
        simp only [F.rightMulM_tailVec, tailVec, F.tupSplit_tupJoin, ite_mul, one_mul, zero_mul]
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = tailVec F s t (F.frameProd t x y) (F.tupJoin t s z zt) := by
        simp only [tailVec, F.tupSplit_tupJoin, CodeFamily.frameProd, rightMulM, Matrix.of_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **An element of `ℛ` acts from the right by the projections of the rows of `Γ`**: when the right product of `ℛ`
by the point `e_ρ` is diagonal, `r(1 ⊗ e_ρ) = Γ_ρ^* Γ_ρ`. -/
theorem adjRight_tailVec_eq_slice (Pc : F.Carrier Y) (ρ : F.Tup t)
    (hd : listRight F t (Pi.single ρ 1) = Matrix.diagonal (Pi.single ρ 1)) :
    adjRight F (CodeFamily.appendSort t s) Pc (tailVec F s t (Pi.single ρ 1)) =
      (furtherSlice (longOut F s t Pc) ρ)ᴴ * furtherSlice (longOut F s t Pc) ρ := by
  have hu := longOut_unitary F s t Pc
  have h := longOut_adjRight_tail F s t Pc (Pi.single ρ 1)
  rw [furtherSlice_gram, ← hd, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hu.2, Matrix.one_mul]

end Further


section Core

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {Y : Type} [Fintype Y] [DecidableEq Y]
  {Lx : Type} [Fintype Lx] [DecidableEq Lx]

include hM in
/-- **Over `𝒪` the free module on the left is `freeL`.** -/
theorem freeL_eq_freeLA (Pc : F.Carrier Y) (l : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ) :
    freeL Pc l = freeLA bundleSort Y Pc l := by
  rw [freeLA_eq, Fintype.sum_prod_type, freeL]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g (fun b _ hb => by
    rw [coUnit_bundle hM, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hb)), zero_smul]) (by simp)]
  simp only [coUnit_bundle hM, ↓reduceIte, one_smul]
  rfl

include hM in
/-- **Over `𝒪` the free module on the right is `freeR`.** -/
theorem freeR_eq_freeRA (r : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ) :
    freeR Y r = freeRA bundleSort Y r := by
  rw [freeRA_eq, Fintype.sum_prod_type, freeR]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g (fun b _ hb => by
    rw [coUnit_bundle hM, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hb)), zero_smul]) (by simp)]
  simp only [coUnit_bundle hM, ↓reduceIte, one_smul]
  rfl

/-- **A passage read through the free modules is its corner at the units**, for a partial isometry from the product
over the list algebra with `𝒩 ⊗ T` onto the product of `𝒩 ⊗ T` with a left module. -/
theorem free_corner {N : ℕ} (sort : Fin N → Bool) (Pc : F.Carrier Y) {L : Type} [Fintype L] [DecidableEq L]
    {r l : (F.Tup sort → ℂ) → Matrix L L ℂ} (hr : IsRightActionOf sort r)
    (Rm : Matrix ((F.Tup sort × Y) × L) (L × (F.Tup sort × Y)) ℂ)
    (hs : Rmᴴ * Rm = balanceWith sort r (adjLeft (Y := Y) F sort))
    (ht : Rm * Rmᴴ = balanceWith sort (adjRight F sort Pc) l) :
    (freeLA sort Y Pc l)ᴴ * Rm * freeRA sort Y r =
      (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix L L ℂ))ᴴ * Rm * ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := F) sort Y) := by
  have hRR : Rm * (Rmᴴ * Rm) = Rm :=
    mul_gram_of_idem Rm (by rw [hs]; exact balanceWith_idem hr isLeftActionOf_adjLeft)
  have hBh : (balanceWith sort (adjRight F sort Pc) l)ᴴ = balanceWith sort (adjRight F sort Pc) l := by
    rw [← ht, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [freeLA_adj_mul_of_balance sort Y Pc hBh Rm (by rw [← ht, Matrix.mul_assoc, hRR]),
    mul_freeRA_of_balance sort Y _ (by rw [← hs, Matrix.mul_assoc, hRR])]

theorem one_kron_pairOnesIns_assoc {Z : Type} [Fintype Z] (Nm : Matrix (Y × Lx) Z ℂ) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ pairOnesIns (F := F) bundleSort Lx) * Nm).submatrix
        (Equiv.prodAssoc Y Lx (F.Tup bundleSort)) id = pairOnesIns (F := F) bundleSort (Y × Lx) * Nm := by
  ext ⟨⟨y, x⟩, o⟩ z
  rw [pairOnesIns_mul_apply]
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, pairOnesIns, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp

include hM in
/-- **Through the free modules, the passage of a lift over `𝒪 ⊗ 𝒪'` (sorts `(row, column, row, column)`) that is the
passage over `𝒪` beside the identity of `𝒪'` inserts the unit of `𝒪'`**: if `ℛ = 𝒪'` acts from the left on
`X̲ ⊗ 𝒪'` through a unitary passage `τ`, and the passage `R'` over `𝒪 ⊗ 𝒪'` reads `longPassOut Γ τ m R' =
(R ⊗ 1) longPassIn Γ Φ m`, then `freeLA^* R' freeRA (ι ⊗ 1) = (1 ⊗ ι) freeL^* R freeR`, `ι = (· ⊗ 𝟙)`. -/
theorem firstPass_ones_of_passage (Pc : F.Carrier Y)
    {r' l' : (F.Tup bundleSort4 → ℂ) → Matrix (Lx × F.Tup bundleSort) (Lx × F.Tup bundleSort) ℂ}
    (hr' : IsRightActionOf bundleSort4 r') (hl' : IsLeftActionOf bundleSort4 l')
    {r l : (F.Tup bundleSort → ℂ) → Matrix Lx Lx ℂ} (hr : IsRightActionOf bundleSort r)
    (τ : Matrix (Lx × F.Tup bundleSort) (F.Tup bundleSort × Lx) ℂ) (hτ : τ * τᴴ = 1)
    (hlt : ∀ ρ, l' (tailVec F bundleSort bundleSort (Pi.single ρ 1)) =
      passLeftAct (F.frameMul bundleSort) τ (Pi.single ρ 1))
    (R' : Matrix ((F.Tup bundleSort4 × Y) × (Lx × F.Tup bundleSort))
      ((Lx × F.Tup bundleSort) × (F.Tup bundleSort4 × Y)) ℂ)
    (hR's : R'ᴴ * R' = balanceWith bundleSort4 r' (adjLeft (Y := Y) F bundleSort4))
    (hR't : R' * R'ᴴ = balanceWith bundleSort4 (adjRight F bundleSort4 Pc) l')
    (R : Matrix ((F.Tup bundleSort × Y) × Lx) (Lx × (F.Tup bundleSort × Y)) ℂ)
    (hRs : Rᴴ * R = balanceWith bundleSort r (adjLeft (Y := Y) F bundleSort))
    (hRt : R * Rᴴ = balanceWith bundleSort (adjRight F bundleSort Pc) l)
    (hpass : longPassOut (longOut F bundleSort bundleSort Pc) τ (F.frameMul bundleSort) * R' =
      (R ⊗ₖ (1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ)) *
        longPassIn (V := Lx) (longOut F bundleSort bundleSort Pc) (longPhi F bundleSort bundleSort Pc)
          (F.frameMul bundleSort)) :
    (freeLA bundleSort4 Y Pc l')ᴴ * R' * freeRA bundleSort4 Y r' *
        (pairOnesIns (F := F) bundleSort Lx ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ pairOnesIns (F := F) bundleSort Lx) * ((freeL Pc l)ᴴ * R * freeR Y r) := by
  have hΓu := longOut_unitary F bundleSort bundleSort Pc
  have hO := longOut_mul_unitIns F bundleSort bundleSort (Y := Y) Pc
  -- the corners at the units
  have hL := free_corner bundleSort4 Pc hr' R' hR's hR't
  have hB : (freeL Pc l)ᴴ * R * freeR Y r = (unitIns (F := F) bundleSort Y ⊗ₖ (1 : Matrix Lx Lx ℂ))ᴴ * R *
      ((1 : Matrix Lx Lx ℂ) ⊗ₖ unitIns (F := F) bundleSort Y) := by
    rw [freeL_eq_freeLA hM, freeR_eq_freeRA hM]
    exact free_corner bundleSort Pc hr R hRs hRt
  have hLy : (freeLA bundleSort4 Y Pc l')ᴴ * R' * freeRA bundleSort4 Y r' *
        (pairOnesIns (F := F) bundleSort Lx ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (unitIns (F := F) bundleSort4 Y ⊗ₖ (1 : Matrix (Lx × F.Tup bundleSort) (Lx × F.Tup bundleSort) ℂ))ᴴ *
        (R' * (pairOnesIns (F := F) bundleSort Lx ⊗ₖ unitIns (F := F) bundleSort4 Y)) := by
    rw [hL, Matrix.mul_assoc _ ((1 : Matrix (Lx × F.Tup bundleSort) (Lx × F.Tup bundleSort) ℂ) ⊗ₖ _),
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  -- the further lists act by self-adjoint projections
  have hAA : ∀ σ ρ, passLeftAct (F.frameMul bundleSort) τ (Pi.single σ 1) *
      passLeftAct (F.frameMul bundleSort) τ (Pi.single ρ 1) =
      if σ = ρ then passLeftAct (F.frameMul bundleSort) τ (Pi.single σ 1) else 0 := by
    intro σ ρ
    rw [← hlt σ, ← hlt ρ, ← hl'.mul, frameProd_tailVec, bundleProd_single hM]
    by_cases h : σ = ρ
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [hl'.expand]
      simp [tailVec]
  have hAs := sum_passLeftAct_mul_adj (F.frameMul bundleSort) (frameMul_bundleSort hM) τ hτ
  have hAh : ∀ σ, (passLeftAct (F.frameMul bundleSort) τ (Pi.single σ 1))ᴴ =
      passLeftAct (F.frameMul bundleSort) τ (Pi.single σ 1) :=
    herm_of_orthogonal (fun ρ => passLeftAct (F.frameMul bundleSort) τ (Pi.single ρ 1)) hAA hAs
  -- the image of `R'` is balanced in the further lists
  have hRR : R' * (R'ᴴ * R') = R' :=
    mul_gram_of_idem R' (by rw [hR's]; exact balanceWith_idem hr' isLeftActionOf_adjLeft)
  have hBh : (balanceWith bundleSort4 (adjRight F bundleSort4 Pc) l')ᴴ =
      balanceWith bundleSort4 (adjRight F bundleSort4 Pc) l' := by
    rw [← hR't, conjTranspose_mul, conjTranspose_conjTranspose]
  have hby : balanceWith bundleSort4 (adjRight F bundleSort4 Pc) l' *
      (R' * (pairOnesIns (F := F) bundleSort Lx ⊗ₖ unitIns (F := F) bundleSort4 Y)) =
      R' * (pairOnesIns (F := F) bundleSort Lx ⊗ₖ unitIns (F := F) bundleSort4 Y) := by
    rw [← hR't, show R' * R'ᴴ * (R' * (pairOnesIns (F := F) bundleSort Lx ⊗ₖ unitIns (F := F) bundleSort4 Y)) =
      R' * (R'ᴴ * R') * (pairOnesIns (F := F) bundleSort Lx ⊗ₖ unitIns (F := F) bundleSort4 Y) by
        simp only [Matrix.mul_assoc], hRR]
  generalize hyv : R' * (pairOnesIns (F := F) bundleSort Lx ⊗ₖ unitIns (F := F) bundleSort4 Y) = yv at hby hLy
  have hy : ∀ ρ, ((1 : Matrix (F.Tup bundleSort4 × Y) (F.Tup bundleSort4 × Y) ℂ) ⊗ₖ
        passLeftAct (F.frameMul bundleSort) τ (Pi.single ρ 1)) * yv =
      (((furtherSlice (longOut F bundleSort bundleSort Pc) ρ)ᴴ * furtherSlice (longOut F bundleSort bundleSort Pc) ρ) ⊗ₖ
        (1 : Matrix (Lx × F.Tup bundleSort) (Lx × F.Tup bundleSort) ℂ)) * yv := by
    intro ρ
    have hadj := adjRight_tailVec_eq_slice F bundleSort bundleSort Pc ρ (listRight_bundle hM (Pi.single ρ 1))
    have hbal := balanceWith_balance (isRightActionOf_adjRight (sort := bundleSort4) Pc) hl'
      (tailVec F bundleSort bundleSort (Pi.single ρ 1))
    rw [hlt ρ, hadj] at hbal
    have hbal' := congrArg conjTranspose hbal
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hBh, hAh,
      conjTranspose_conjTranspose] at hbal'
    rw [← hby, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hbal']
  -- the target comparison on the balanced products, and the passage
  have hcrux := longPassOut_unit_of_balanced (longOut F bundleSort bundleSort Pc) hΓu.1 hΓu.2 τ
    (F.frameMul bundleSort) (unitIns (F := F) bundleSort Y) (unitIns (F := F) bundleSort4 Y) hO _ hy
  rw [← hyv, ← Matrix.mul_assoc (longPassOut _ _ _) R', hpass, Matrix.mul_assoc (R ⊗ₖ _),
    longPassIn_pairOnesIns bundleSort _ _ _ (F.frame_mul_unit bundleSort)
      (furtherPass_unitAcross F bundleSort bundleSort Pc) _ _ hO,
    conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc, kron_one_mul_pairOnesIns, Matrix.mul_assoc, Matrix.mul_assoc,
    ← one_kron_pairOnesIns_assoc] at hcrux
  rw [hLy, hB, ← hyv]
  ext ⟨y₀, ⟨x, o⟩⟩ z
  have e := congrFun (congrFun hcrux ((y₀, x), o)) z
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, id] at e
  rw [← e]
  simp only [Matrix.mul_assoc]

end Core

section Bundle

open SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **Lemma 15.57, the lift of a bundle at the first numbers passes a string as the bundle does**: read on the free
modules, the passage `R_{X^♮₁,T}` of the lift of `X` at the first numbers of `𝒪 ⊗ 𝒪'` through a string `T` of legs,
on `(x ⊗ 𝟙) ⊗ t`, is the passage `R̲_{X,T}` of the bundle followed by the insertion of the unit of `𝒪'`:
`freeLA^* R_{X^♮₁,T} freeRA ((· ⊗ 𝟙) ⊗ 1) = (1 ⊗ (· ⊗ 𝟙)) R̲_{X,T}`. -/
theorem bundleFirst_pass_ones (T : List Bool) :
    (freeLA bundleSort4 (strType q T) ((shoreKindCharts M).strCarrier T) B.first.Λ.bim.l)ᴴ * B.first.R T *
        freeRA bundleSort4 (strType q T) B.first.Λ.bim.r *
        ((show Matrix B.first.Λ.L B.L ℂ from pairOnesIns (F := shoreFamily M) bundleSort B.L) ⊗ₖ
          (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
          (show Matrix B.first.Λ.L B.L ℂ from pairOnesIns (F := shoreFamily M) bundleSort B.L)) *
        (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) := by
  have hLL := longer_lists M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.i B.hi B.hii
  exact firstPass_ones_of_passage (shoreFamily_mixedLiteral (M := M)) ((shoreKindCharts M).strCarrier T)
    B.first.Λ.bim.isRightActionOf B.first.Λ.bim.isLeftActionOf B.base.Λ.bim.isRightActionOf
    (longTau M bundleSort bundleSort (longerPassN M xfer roots conj keep positive d bundleSort bundleSort hpc B.X) B.i)
    hLL.2.1.1.1 (fun ρ => hLL.1.2.1 (Pi.single ρ 1)) (B.first.R T) (B.first.isPass T).1 (B.first.isPass T).2.1
    (B.base.R T) (B.base.isPass T).1 (B.base.isPass T).2.1 (hLL.2.2.1 T)

end Bundle

end SymPlGH.Paper.Section15Steps
