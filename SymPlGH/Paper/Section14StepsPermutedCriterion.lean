module

public import SymPlGH.Paper.Section13StepsNumberedAlgebra
public import SymPlGH.Paper.Section14StepsPermutedPassage

/-!
# A carried decomposition for a family whose wires are permuted (Lemma 14.26(ii)(f), the second line)

The setting is a passage `P_{NY}` of the list wire of a family through a wire `Y` (`ListPass`), which may
carry each wire `L_i` to the wire `L_{σ(i)}` with the labels of `L_i` (by `eX i`), and the number `j` of
`L_i` to the number `eJ i j` of `L_{σ(i)}`. The passage of `L_i` through `Y`, read as a map to
`Y ⊗ L_{σ(i)}`, is `permFMat L i`.

* `slide_mat_perm`: `P_{NY} (γ^{(i)}_j ⊗ 1) = (1 ⊗ γ^{(σ(i))}_{eJ i j}) f_i`.
* `pn_lact_perm`: `P_{NY} lm_{γ^{(i)}_j(e_a)} = ∑_b (f_i(b, a) ⊗ lm_{γ^{(σ(i))}_{eJ i j}(e_b)}) P_{NY}`.
* `criterion_perm` (Lemma 13.22 for the family, with the change of wording of Lemma 14.26(ii)(f)): a
  decomposition `θ = θ' f_i` of `Y` by `L_i`, with `θ' : Y ⊗ L_{σ(i)} → Y` commuting with the passages, is
  carried by the projections `Q'_b = θ'(· ⊗ e_b)`, with the elements `γ^{(σ(i))}_{eJ i j}(e_b)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPermutedCriterion

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.StepsNumberedAlgebra
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section General

variable {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K} {ι : Type} {X : ι → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {W : NumWires A ι X J} {σ : ι → ι} {eX : ∀ i, X i ≃ X (σ i)} {eJ : ∀ i, J i → J (σ i)}
  {Y : Type} [Fintype Y] [DecidableEq Y] (L : ListPass A W σ eX eJ Y)

/-- **The passage `f_i` of `L_i` through `Y`**, read as a map from `L_i ⊗ Y` to `Y ⊗ L_{σ(i)}`. -/
def permFMat (i : ι) : Matrix (Y × X (σ i)) (X i × Y) ℂ := (L.p i).submatrix id (Prod.map (eX i) id)

/-- The entry of a passage with different labels in and out, an operator on `Y`. -/
def rblock {U V : Type} (P : Matrix (Y × V) (U × Y) ℂ) (v : V) (u : U) : Matrix Y Y ℂ :=
  fun y z => P (y, v) (u, z)

theorem rblock_fMat (i : ι) (b : X (σ i)) (a : X i) :
    rblock (permFMat L i) b a = passageBlock (L.p i) b (eX i a) := rfl

/-- **The slide in matrix form**: `P_{NY} (γ^{(i)}_j ⊗ 1) = (1 ⊗ γ^{(σ(i))}_{eJ i j}) f_i`. -/
theorem slide_mat_perm (i : ι) (j : J i) :
    L.Pn * (W.Gam i j ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ W.Gam (σ i) (eJ i j)) * permFMat L i := by
  ext ⟨y', t⟩ ⟨x, y⟩
  have e := congrFun (congrFun (L.slide i j x (Matrix.of fun z (_ : Unit) => if z = y then 1 else 0))
    (y', t)) ((), ())
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.mul_apply, Matrix.of_apply, StepsNumberedAlgebra.col,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    NumWires.Gam, passageBlock, permFMat, Matrix.submatrix_apply, id, Prod.map] at e ⊢
  rw [e]
  rw [Finset.sum_eq_single y']
  · simp only [ite_true, one_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- **A numbered label passes `Y` under the left multiplication**:
`P_{NY} lm_{γ^{(i)}_j(e_a)} = ∑_b (f_i(b, a) ⊗ lm_{γ^{(σ(i))}_{eJ i j}(e_b)}) P_{NY}`. -/
theorem pn_lact_perm (iw : ι) (i : J iw) (a : X iw) :
    L.Pn * A.lact (W.γ iw i a) =
      ∑ b, (rblock (permFMat L iw) b a ⊗ₖ leftMulM A.m (W.γ (σ iw) (eJ iw i) b)) * L.Pn := by
  set Pn := L.Pn with hPn
  have prodE : ∀ (v u₁ u₂ : K) (y' y : Y), ∑ w, A.m w (u₁, u₂) * Pn (y', v) (w, y) =
      ∑ w₁, ∑ w₂, A.m v (w₁, w₂) * ∑ y'', Pn (y', w₁) (u₁, y'') * Pn (y'', w₂) (u₂, y) := by
    intro v u₁ u₂ y' y
    have e := L.mul y' v u₁ u₂ y
    rw [show (∑ w, A.m w (u₁, u₂) * Pn (y', v) (w, y)) = ∑ t, Pn (y', v) (t, y) * A.m t (u₁, u₂) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, e]
    rw [Finset.sum_comm, NumberedWires.sum3_swap13']
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have slotE : ∀ (v : K) (x : X iw) (y' y : Y), ∑ w, W.Gam iw i w x * Pn (y', v) (w, y) =
      ∑ x', W.Gam (σ iw) (eJ iw i) v x' * permFMat L iw (y', x') (x, y) := by
    intro v x y' y
    have e := congrFun (congrFun (slide_mat_perm L iw i) (y', v)) (x, y)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [Finset.sum_congr rfl fun w _ => mul_comm _ _, e, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ext ⟨y', v⟩ ⟨u, y⟩
  erw [Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Matrix.sum_apply]
  have l : ∀ w, ∑ y'', Pn (y', v) (w, y'') * A.lact (W.γ iw i a) (w, y'') (u, y) =
      Pn (y', v) (w, y) * ∑ j, A.m w (j, u) * W.Gam iw i j a := by
    intro w
    rw [Finset.sum_eq_single y]
    · simp [NumAlg.lact, leftMulM, NumWires.Gam]
    · intro b _ hb; simp [NumAlg.lact, hb]
    · simp
  rw [Finset.sum_congr rfl fun w _ => l w]
  have r : ∀ b, ((rblock (permFMat L iw) b a ⊗ₖ leftMulM A.m (W.γ (σ iw) (eJ iw i) b)) * Pn)
      (y', v) (u, y) = ∑ y'', ∑ w, permFMat L iw (y', b) (a, y'') *
        (∑ w₁, A.m v (w₁, w) * W.Gam (σ iw) (eJ iw i) w₁ b) * Pn (y'', w) (u, y) := by
    intro b
    erw [Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    simp [rblock, leftMulM, NumWires.Gam, kroneckerMap_apply]
  rw [Finset.sum_congr rfl fun b _ => r b]
  calc ∑ w, Pn (y', v) (w, y) * ∑ j, A.m w (j, u) * W.Gam iw i j a
      = ∑ j, W.Gam iw i j a * ∑ w, A.m w (j, u) * Pn (y', v) (w, y) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, W.Gam iw i j a * ∑ w₁, ∑ w₂, A.m v (w₁, w₂) *
          ∑ y'', Pn (y', w₁) (j, y'') * Pn (y'', w₂) (u, y) := by simp only [prodE]
    _ = ∑ j, ∑ w₁, ∑ w₂, ∑ y'', W.Gam iw i j a * Pn (y', w₁) (j, y'') *
          (A.m v (w₁, w₂) * Pn (y'', w₂) (u, y)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w₁, ∑ w₂, ∑ y'', (∑ j, W.Gam iw i j a * Pn (y', w₁) (j, y'')) *
          (A.m v (w₁, w₂) * Pn (y'', w₂) (u, y)) := by
        rw [sum4_cycle]
        simp only [Finset.sum_mul]
    _ = ∑ w₁, ∑ w₂, ∑ y'', (∑ x', W.Gam (σ iw) (eJ iw i) w₁ x' * permFMat L iw (y', x') (a, y'')) *
          (A.m v (w₁, w₂) * Pn (y'', w₂) (u, y)) := by simp only [slotE]
    _ = ∑ w₁, ∑ w₂, ∑ y'', ∑ x', permFMat L iw (y', x') (a, y'') *
          (A.m v (w₁, w₂) * W.Gam (σ iw) (eJ iw i) w₁ x') * Pn (y'', w₂) (u, y) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [numSum4_rev]
        simp only [Finset.sum_mul, Finset.mul_sum]

/-- **Lemma 13.22 for a family whose wires are permuted** (Lemma 14.26(ii)(f), the second line): let `θ`
decompose `Y` by the wire `L_i`, with `Θ_j` commuting with both actions; let `θ' : Y ⊗ L_{σ(i)} → Y`
commute with the passages of `L_i` (which passes `Y` by `f_i`, arriving as `L_{σ(i)}`, and then
`L_{σ(i)}` by its self-passage `pii`, which fixes the copying tensor), with `Q'_b = θ'(· ⊗ e_b)`
projections of sum `1`, and `θ = θ' f_i`. Then the decomposition is carried by the `Q'_b`, with the
elements `γ^{(σ(i))}_{eJ i j}(e_b)`: `P_{NY} Θ_j P_{NY}⁻¹ = ∑_b Q'_b ⊗ lm_{γ^{(σ(i))}_{eJ i j}(e_b)}`. -/
theorem criterion_perm (iw : ι) (θ : Matrix Y (X iw × Y) ℂ) (hΘ : ∀ j, A.Commutes L.Pn L.Pn (W.Theta θ j))
    (pcol : ∀ a h x, rblock (permFMat L iw) h a * rblock (permFMat L iw) x a =
      if h = x then rblock (permFMat L iw) h a else 0)
    (prow : ∀ b, ∑ a, rblock (permFMat L iw) b a = 1)
    (pii : Matrix (X (σ iw) × X (σ iw)) (X (σ iw) × X (σ iw)) ℂ)
    (hfix : pii * SymPlGH.Evaluation.Frames.copyMatrix (X (σ iw)) =
      SymPlGH.Evaluation.Frames.copyMatrix (X (σ iw)))
    (θ' : Matrix Y (Y × X (σ iw)) ℂ)
    (passes' : ∀ b a, rblock (permFMat L iw) b a * θ' =
      θ' * ∑ h, rblock (permFMat L iw) h a ⊗ₖ passageBlock pii b h)
    (herm' : ∀ b, (Matrix.of fun y y' => θ' y (y', b)).IsHermitian)
    (idem' : ∀ b, (Matrix.of fun y y' => θ' y (y', b)) * (Matrix.of fun y y' => θ' y (y', b)) =
      Matrix.of fun y y' => θ' y (y', b))
    (sum' : ∑ b, (Matrix.of fun y y' => θ' y (y', b)) = 1)
    (hθ : θ = θ' * permFMat L iw) (j : J iw) :
    L.Pn * W.Theta θ j * L.Pnᴴ =
      ∑ b, (Matrix.of fun y y' => θ' y (y', b)) ⊗ₖ (leftMulM A.m (W.γ (σ iw) (eJ iw j) b) * A.O) := by
  set Q' : X (σ iw) → Matrix Y Y ℂ := fun b => Matrix.of fun y y' => θ' y (y', b) with hQ'
  set Pn := L.Pn with hPn
  have hQ : ∀ a, NumWires.decQ θ a = ∑ x, Q' x * rblock (permFMat L iw) x a := by
    intro a
    ext y y'
    simp only [NumWires.decQ, hθ, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, rblock, hQ']
    rw [Finset.sum_comm]
  have pQ : ∀ b a x, rblock (permFMat L iw) b a * Q' x =
      ∑ h, ∑ c, passageBlock pii b h c x • (Q' c * rblock (permFMat L iw) h a) := by
    intro b a x
    ext y' y
    have e := congrFun (congrFun (passes' b a) y') (y, x)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, kroneckerMap_apply] at e
    simp only [hQ', Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    change ∑ x_1, rblock (permFMat L iw) b a y' x_1 * θ' x_1 (y, x) = _
    rw [show (∑ x_1, rblock (permFMat L iw) b a y' x_1 * θ' x_1 (y, x)) =
      ∑ x_1, (rblock (permFMat L iw) b a) y' x_1 * θ' x_1 (y, x) from rfl]
    simp only [rblock] at e ⊢
    rw [e]
    simp only [Finset.mul_sum]
    rw [NumberedWires.sum3_swap13']
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have fix : ∀ b x c, passageBlock pii b x c x = if c = b ∧ b = x then 1 else 0 := by
    intro b x c
    have e := congrFun (congrFun hfix (c, b)) x
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x] at e
    · rw [Finset.sum_eq_single x] at e
      · simp only [SymPlGH.Evaluation.Frames.copyMatrix, and_self, ite_true, mul_one] at e
        show pii (c, b) (x, x) = _
        rw [e]
        by_cases h1 : c = x <;> by_cases h2 : b = x <;> simp [h1, h2]
      · intro c' _ hc'; simp [SymPlGH.Evaluation.Frames.copyMatrix, hc']
      · simp
    · intro c' _ hc'; refine Finset.sum_eq_zero fun d _ => ?_
      simp [SymPlGH.Evaluation.Frames.copyMatrix, hc']
    · simp
  have hS : ∀ b, ∑ a, rblock (permFMat L iw) b a * NumWires.decQ θ a = Q' b := by
    intro b
    simp only [hQ, Matrix.mul_sum, ← Matrix.mul_assoc, pQ, Matrix.sum_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, pcol, mul_ite, Matrix.mul_zero, smul_ite, smul_zero]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, fix, ite_smul, one_smul, zero_smul]
    simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Matrix.mul_sum, prow, Matrix.mul_one]
  have hproj : Pnᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) = Pnᴴ := by
    have h := congrArg Matrix.conjTranspose L.proj
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, A.O_adj,
      Matrix.conjTranspose_one] at h
  have c1 : W.Theta θ j * Pnᴴ = ∑ a, ((A.lact (W.γ iw j a) * Pnᴴ :
      Matrix (K × Y) (Y × K) ℂ) * (NumWires.decQ θ a ⊗ₖ (1 : Matrix K K ℂ)) : Matrix (K × Y) (Y × K) ℂ) := by
    refine A.eq_of_vecYN' ?_ ?_ fun z w hw => W.Theta_pn_vec θ j Pn L.reg (hΘ j) z hw
    · rw [Matrix.mul_assoc, hproj]
    · rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have kc : (NumWires.decQ θ a ⊗ₖ (1 : Matrix K K ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) =
          ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) * (NumWires.decQ θ a ⊗ₖ (1 : Matrix K K ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
      simp only [Matrix.mul_assoc, kc]
      simp only [← Matrix.mul_assoc Pnᴴ, hproj]
  have hpp : Pn * Pnᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O := L.coiso
  rw [Matrix.mul_assoc, c1, Matrix.mul_sum]
  calc ∑ a, Pn * (A.lact (Y := Y) (W.γ iw j a) * Pnᴴ * (NumWires.decQ θ a ⊗ₖ (1 : Matrix K K ℂ)))
      = ∑ a, ∑ b, (rblock (permFMat L iw) b a * NumWires.decQ θ a) ⊗ₖ
          (leftMulM A.m (W.γ (σ iw) (eJ iw j) b) * A.O) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pn_lact_perm L iw j a,
          Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_assoc _ Pn, hpp, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        simp only [Matrix.mul_one, Matrix.one_mul]
    _ = ∑ b, (∑ a, rblock (permFMat L iw) b a * NumWires.decQ θ a) ⊗ₖ
          (leftMulM A.m (W.γ (σ iw) (eJ iw j) b) * A.O) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (numSum_kron _ _).symm
    _ = _ := by simp only [hS]; rfl

end General

/-! ### The criterion for the list wire of a family passing `Y` with a permutation -/

section PermPassesCriterion

open SymPlGH.Paper.StepsPermuted SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {π : Equiv.Perm σ}
  {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y) {n : ℕ}
  (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX : ∀ s, F.X s ≃ F.X (π s))

theorem permPass_rblock (s : σ) (b : F.X (π s)) (a : F.X s) :
    rblock (permFMat (K.permPass sort R full eX) s) b a = passageBlock K.fpass ⟨π s, b⟩ ⟨s, a⟩ := by
  rw [rblock_fMat]; exact K.passageBlock_passOf eX s b a

/-- The passages `f_s` of the list wire: for one label `a` of `L_s` the blocks are orthogonal. -/
theorem permPass_col (s : σ) (a : F.X s) (h x : F.X (π s)) :
    rblock (permFMat (K.permPass sort R full eX) s) h a * rblock (permFMat (K.permPass sort R full eX) s) x a =
      if h = x then rblock (permFMat (K.permPass sort R full eX) s) h a else 0 := by
  simp only [permPass_rblock]
  rw [K.fpass_magic.columnProduct]
  by_cases hx : h = x
  · subst hx; simp
  · rw [if_neg (fun e => hx (eq_of_heq (Sigma.mk.inj e).2)), if_neg hx]

/-- The passages `f_s` of the list wire: for one label `b` of `L_{π(s)}` the blocks sum to `1`. -/
theorem permPass_row (s : σ) (b : F.X (π s)) :
    ∑ a, rblock (permFMat (K.permPass sort R full eX) s) b a = 1 := by
  simp only [permPass_rblock]
  have h := K.fpass_magic.rowSum ⟨π s, b⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single s] at h
  · exact h
  · intro c _ hc
    exact Finset.sum_eq_zero fun x _ => K.fpass_shift _ _ fun e => hc (π.injective e).symm
  · simp

/-- **Lemma 14.26(ii)(f), the criterion**, for the list wire of a family that passes `Y` with the
permutation `π`: a decomposition by `L_s` is carried by the projections `Q'_b = θ'(· ⊗ e_b)` of a map
`θ' : Y ⊗ L_{π(s)} → Y` that commutes with the passages and satisfies `θ = θ' f_s`. -/
theorem permPass_criterion (s : σ) (θ : Matrix Y (F.X s × Y) ℂ)
    (hΘ : ∀ j, (famAlg R).Commutes (K.permPass sort R full eX).Pn (K.permPass sort R full eX).Pn
      ((famWires R full).Theta θ j))
    (pii : Matrix (F.X (π s) × F.X (π s)) (F.X (π s) × F.X (π s)) ℂ)
    (hfix : pii * SymPlGH.Evaluation.Frames.copyMatrix (F.X (π s)) =
      SymPlGH.Evaluation.Frames.copyMatrix (F.X (π s)))
    (θ' : Matrix Y (Y × F.X (π s)) ℂ)
    (passes' : ∀ b a, passageBlock K.fpass ⟨π s, b⟩ ⟨s, a⟩ * θ' =
      θ' * ∑ h, passageBlock K.fpass ⟨π s, h⟩ ⟨s, a⟩ ⊗ₖ passageBlock pii b h)
    (herm' : ∀ b, (Matrix.of fun y y' => θ' y (y', b)).IsHermitian)
    (idem' : ∀ b, (Matrix.of fun y y' => θ' y (y', b)) * (Matrix.of fun y y' => θ' y (y', b)) =
      Matrix.of fun y y' => θ' y (y', b))
    (sum' : ∑ b, (Matrix.of fun y y' => θ' y (y', b)) = 1)
    (hθ : θ = θ' * permFMat (K.permPass sort R full eX) s) (j : Fin (F.slotCount sort s)) :
    (K.permPass sort R full eX).Pn * (famWires R full).Theta θ j * (K.permPass sort R full eX).Pnᴴ =
      ∑ b, (Matrix.of fun y y' => θ' y (y', b)) ⊗ₖ
        (leftMulM (famAlg R).m ((famWires R full).γ (π s) (PermPasses.numShift sort full eX s j) b) * (famAlg R).O) :=
  criterion_perm (K.permPass sort R full eX) s θ hΘ (permPass_col K sort R full eX s)
    (permPass_row K sort R full eX s) pii hfix θ'
    (fun b a => by simp only [permPass_rblock]; exact passes' b a) herm' idem' sum' hθ j

end PermPassesCriterion

end SymPlGH.Paper.StepsPermutedCriterion
