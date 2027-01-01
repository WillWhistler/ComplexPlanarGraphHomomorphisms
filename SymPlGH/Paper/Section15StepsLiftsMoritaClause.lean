module

public import SymPlGH.Paper.Section15StepsLiftsMoritaHostLaw

/-!
# Section 15.11, Lemma 15.43(iv): the Morita clause of the lift

With `κ = ev^*(𝟙)` the cup of the leg (`legKappa`, `κ = √c ω`):

* `cupIns_kappa`: `(e^* ⊗ M)(M ⊗ κ) P = √c ι P` and `capCon_kappa`: `(κ^* ⊗ H)(H ⊗ e) = √c β (H ⊗ E)`, the
  `ω`-formulas of the insertion and the contraction;
* `liftPsi_kappa`: `(ψ ⊗ M)(l ⊗ κ) = √c i l`, `liftPhi_adj_kappa`: `(H ⊗ φ^*)(κ ⊗ l) = √c i l`;
* `liftMorita`: **the Morita clause** `(H ⊗ φ)(ψ ⊗ M)(l ⊗ κ) = (H ⊗ φ φ^*)(κ ⊗ l)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section MoritaGeneric

variable {Gm Gh Eh Xo L : Type} [Fintype Gm] [DecidableEq Gm] [Fintype Gh] [DecidableEq Gh] [Fintype Eh]
  [DecidableEq Eh] [Fintype Xo] [DecidableEq Xo] [Fintype L] [DecidableEq L]
variable {Gm Gh Eh Xo L Y : Type} [Fintype Gm] [DecidableEq Gm] [Fintype Gh] [DecidableEq Gh] [Fintype Eh]
  [DecidableEq Eh] [Fintype Xo] [DecidableEq Xo] [Fintype L] [DecidableEq L] [Fintype Y] [DecidableEq Y]

/-- `M → (M ⊗ H) ⊗ M`, `m ↦ m ⊗ κ`. -/
def kapIns (κ : Gh × Gm → ℂ) : Matrix ((Gm × Gh) × Gm) Gm ℂ := Matrix.of fun p m => if p.1.1 = m then κ (p.1.2, p.2) else 0
/-- `H ⊗ (M ⊗ H) → H`, `h ⊗ m ⊗ h' ↦ κ^*(h ⊗ m) h'`. -/
def kapCap (κ : Gh × Gm → ℂ) : Matrix Gh (Gh × (Gm × Gh)) ℂ :=
  Matrix.of fun h₀ p => if p.2.2 = h₀ then star (κ (p.1, p.2.1)) else 0

theorem psi_kron_vec {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix (Gh × Xo) (Y × Gh) ℂ) (i : Matrix Y L ℂ)
    (l : L → ℂ) (κ : Gh × Gm → ℂ) :
    ((A * (i ⊗ₖ (1 : Matrix Gh Gh ℂ))) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gh Xo Gm).symm
        (Equiv.prodAssoc L Gh Gm).symm *ᵥ (fun p => l p.1 * κ p.2) =
      (A ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gh Xo Gm).symm (Equiv.prodAssoc Y Gh Gm).symm *ᵥ
        (fun p => (i *ᵥ l) p.1 * κ p.2) := by
  funext ⟨h, x, m⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2, x.2.1, x.1)
      invFun := fun x => (x.2.2, x.2.1, x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

theorem psi_blocks_vec (VV : Xo → Xo → Matrix Gh (Gh × (Gm × Gh)) ℂ) (u : Xo × (Gh × Gm) → ℂ) (κ : Gh × Gm → ℂ) :
    ((blkMat VV).submatrix (Equiv.prodComm Gh Xo) (legEquivV Xo Gh Gm) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix
        (Equiv.prodAssoc Gh Xo Gm).symm (Equiv.prodAssoc (Xo × (Gh × Gm)) Gh Gm).symm *ᵥ (fun p => u p.1 * κ p.2) =
      fun r => (blkMat (fun a y => Matrix.of fun (p q : Gh × Gm) => ∑ h₁, VV a y p.1 (q.1, (q.2, h₁)) * κ (h₁, p.2)) *ᵥ
        u) (r.2.1, (r.1, r.2.2)) := by
  funext ⟨h, x, m⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum, blkMat, legEquivV, Equiv.prodComm_apply, Equiv.coe_fn_mk,
    Matrix.of_apply, Prod.fst_swap, Prod.snd_swap]
  simp only [← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem psi_block_entries (hv : Matrix Gh (Gh × Eh) ℂ) (eh : Matrix Eh (Gm × Gh) ℂ) (κ : Gh × Gm → ℂ) :
    Matrix.of (fun (p q : Gh × Gm) => ∑ h₁, (hv * ((1 : Matrix Gh Gh ℂ) ⊗ₖ eh)) p.1 (q.1, (q.2, h₁)) * κ (h₁, p.2)) =
      (hv ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((eh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns κ)) := by
  ext ⟨h, m⟩ ⟨h', m'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, kapIns,
    Matrix.one_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum, Matrix.of_apply]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun x => by
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring)

theorem phi_adj_vec {Y : Type} [Fintype Y] [DecidableEq Y] (Wm : Matrix (Gm × Y) (Xo × Gm) ℂ) (i : Matrix Y L ℂ)
    (l : L → ℂ) (κ : Gh × Gm → ℂ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Gm Gm ℂ) ⊗ₖ iᴴ) * Wm)ᴴ) *ᵥ (fun p : Gh × (Gm × L) => κ (p.1, p.2.1) * l p.2.2) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ Wmᴴ) *ᵥ (fun p : Gh × (Gm × Y) => κ (p.1, p.2.1) * (i *ᵥ l) p.2.2) := by
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
  funext ⟨h, x, m⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply,
    ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.1, x.2.2, x.2.1)
      invFun := fun x => (x.1, x.2.2, x.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

theorem phi_blocks_vec (WW : Xo → Xo → Matrix ((Gm × Gh) × Gm) Gm ℂ) (u : Xo × (Gh × Gm) → ℂ) (κ : Gh × Gm → ℂ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((blkMat WW).submatrix (legEquivW Gm Xo Gh Gm) id)ᴴ) *ᵥ
        (fun p => κ (p.1, p.2.1) * u p.2.2) =
      fun r => (blkMat (fun x y => Matrix.of fun (p q : Gh × Gm) => ∑ g, star (WW y x ((g, q.1), q.2) p.2) * κ (p.1, g)) *ᵥ
        u) (r.2.1, (r.1, r.2.2)) := by
  funext ⟨h, x, m⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Matrix.submatrix_apply, ite_mul, mul_ite, one_mul, mul_one, star_mul',
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum, blkMat, legEquivW, Equiv.coe_fn_mk,
    Matrix.of_apply, id]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.1, x.2.2.1, x.2.2.2, x.1)
      invFun := fun x => (x.2.2.2, x.1, x.2.1, x.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

theorem phi_block_entries (e : Matrix (Gm × Gh) Eh ℂ) (w : Matrix (Eh × Gm) Gm ℂ) (κ : Gh × Gm → ℂ) :
    (Matrix.of fun (p q : Gh × Gm) => ∑ g, star (((e ⊗ₖ (1 : Matrix Gm Gm ℂ)) * w) ((g, q.1), q.2) p.2) * κ (p.1, g))ᴴ =
      ((kapCap κ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ e)) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ w) := by
  ext ⟨h, m⟩ ⟨h', m'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, kapCap, Matrix.conjTranspose_apply,
    Matrix.one_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    star_sum, star_mul', star_star, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum, Matrix.of_apply]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun x => by
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring)

theorem cap_cut_beside (bt : Matrix Gh (Gh × Eh) ℂ) (E' : Matrix Eh Eh ℂ) (w : Matrix (Eh × Gm) Gm ℂ) :
    ((bt * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E')) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ w) =
      (bt ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((E' ⊗ₖ (1 : Matrix Gm Gm ℂ)) * w)) := by
  ext ⟨h, m⟩ ⟨h', m'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun x => by
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring)

/-- Two maps on `(A₁ ⊗ A₂) ⊗ A₃` that agree on the product vectors agree. -/
theorem matrix_ext_prod3l {R A₁ A₂ A₃ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype A₃] [DecidableEq A₃] {X Y : Matrix R ((A₁ × A₂) × A₃) ℂ}
    (h : ∀ (x₁ : A₁ → ℂ) (x₂ : A₂ → ℂ) (x₃ : A₃ → ℂ),
      X *ᵥ (fun p => (x₁ p.1.1 * x₂ p.1.2) * x₃ p.2) = Y *ᵥ (fun p => (x₁ p.1.1 * x₂ p.1.2) * x₃ p.2)) :
    X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1.1 1) (Pi.single j.1.2 1) (Pi.single j.2 1)) r
  have hs : (fun p : (A₁ × A₂) × A₃ => ((Pi.single j.1.1 (1 : ℂ) : A₁ → ℂ) p.1.1 *
      (Pi.single j.1.2 (1 : ℂ) : A₂ → ℂ) p.1.2) * (Pi.single j.2 (1 : ℂ) : A₃ → ℂ) p.2) = Pi.single j 1 := by
    funext p
    obtain ⟨⟨a, b⟩, d⟩ := p
    obtain ⟨⟨a', b'⟩, d'⟩ := j
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

theorem kapIns_adj_mulVec (κ : Gh × Gm → ℂ) (x : Gm → ℂ) (y : Gh → ℂ) (x' : Gm → ℂ) :
    (kapIns κ)ᴴ *ᵥ (fun p : (Gm × Gh) × Gm => (x p.1.1 * y p.1.2) * x' p.2) =
      (∑ r : Gh × Gm, star (κ r) * (y r.1 * x' r.2)) • x := by
  funext m
  simp only [Matrix.mulVec, dotProduct, kapIns, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Pi.smul_apply, smul_eq_mul, apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kapCap_mulVec (κ : Gh × Gm → ℂ) (v : Gh → ℂ) (x : Gm → ℂ) (y : Gh → ℂ) :
    kapCap κ *ᵥ (fun p : Gh × (Gm × Gh) => v p.1 * (x p.2.1 * y p.2.2)) =
      (∑ r : Gh × Gm, star (κ r) * (v r.1 * x r.2)) • y := by
  funext h
  simp only [Matrix.mulVec, dotProduct, kapCap, Matrix.of_apply, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A sum in the second factor of a product vector. -/
theorem prodVec_sum_right {A B ι : Type} [Fintype ι] (v : A → ℂ) (cf : ι → ℂ) (f : ι → B → ℂ) :
    (fun p : A × B => v p.1 * (∑ k, cf k • f k) p.2) = ∑ k, cf k • fun p : A × B => v p.1 * f k p.2 := by
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A sum in the first factor of a product vector. -/
theorem prodVec_sum_left {A B ι : Type} [Fintype ι] (v : B → ℂ) (cf : ι → ℂ) (f : ι → A → ℂ) :
    (fun p : A × B => (∑ k, cf k • f k) p.1 * v p.2) = ∑ k, cf k • fun p : A × B => f k p.1 * v p.2 := by
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end MoritaGeneric

section Counit

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- `∑_b c(a, b) 𝟙^*(e_b λ) = λ(a)`. -/
theorem coUnit_unitPair_left (lam : G → ℂ) (a : G) :
    ∑ b, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * ∑ g, F.frameProd sort (Pi.single b 1) lam g = lam a := by
  simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  have e : ∑ b, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * ∑ g, ∑ y, F.frameMul sort g (b, y) * lam y =
      ∑ y, lam y * ∑ g, ∑ b, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * F.frameMul sort g (b, y) := by
    simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      { toFun := fun x => (x.2.2, x.2.1, x.1)
        invFun := fun x => (x.2.2, x.2.1, x.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)
  rw [e]
  simp only [coUnit_central_right, ← star_sum, F.frame_mul_unit sort]
  simp

/-- `∑_a c(a, b) 𝟙^*(μ e_a) = μ(b)`. -/
theorem coUnit_unitPair_right (mu : G → ℂ) (b : G) :
    ∑ a, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * ∑ g, F.frameProd sort mu (Pi.single a 1) g = mu b := by
  simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  have e : ∑ a, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * ∑ g, ∑ x, F.frameMul sort g (x, a) * mu x =
      ∑ x, mu x * ∑ g, ∑ a, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * F.frameMul sort g (x, a) := by
    simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      { toFun := fun x => (x.2.2, x.2.1, x.1)
        invFun := fun x => (x.2.2, x.2.1, x.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)
  rw [e]
  simp only [coUnit_central_left, ← star_sum, F.frame_unit_mul sort]
  simp

variable {sort}

/-- A left action at `μ`, through the counit: `l(μ) = ∑ c(a, b) s(a) l(e_b)` when `∑_a c(a, b) s(a) = μ(b)`. -/
theorem leftAction_coUnit {X : Type} [Fintype X] [DecidableEq X] {lX : (G → ℂ) → Matrix X X ℂ}
    (hl : IsLeftActionOf sort lX) (mu s : G → ℂ)
    (hs : ∀ b, ∑ a, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * s a = mu b) :
    lX mu = ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p • (s p.1 • lX (Pi.single p.2 1)) := by
  rw [hl.expand mu, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hs b, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]

/-- A right action at `λ`, through the counit: `r(λ) = ∑ c(a, b) s(b) r(e_a)` when `∑_b c(a, b) s(b) = λ(a)`. -/
theorem rightAction_coUnit {X : Type} [Fintype X] [DecidableEq X] {rX : (G → ℂ) → Matrix X X ℂ}
    (hr : IsRightActionOf sort rX) (lam s : G → ℂ)
    (hs : ∀ a, ∑ b, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * s b = lam a) :
    rX lam = ∑ p : G × G, coUnit (F.frameMul sort) (F.frameUnit sort) p • (s p.2 • rX (Pi.single p.1 1)) := by
  rw [hr.expand lam, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hs a, Finset.sum_smul]
  exact Finset.sum_congr rfl fun b _ => by rw [smul_smul]

end Counit

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ιN" => cupIns M sort pc c
local notation "βN" => capCon M sort pc c
local notation "aN" => normCapN M sort pc c
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "rtc" => ((Real.sqrt c : ℝ) : ℂ)

variable (M sort pc) in
/-- **The cup of the leg** `κ = ev^*(𝟙) ∈ H ⊗ M`. -/
def legKappa : Gh × Gm → ℂ := (legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort

/-- `κ^* w = √c 𝟙^* a(w)`. -/
theorem legKappa_pair (hc : 0 < c) (w : Gh × Gm → ℂ) :
    ∑ r, star (legKappa M sort pc r) * w r = rtc * ∑ g, (aN *ᵥ w) (nilPt M sort g) := by
  have hs : rtc * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hc).ne', Complex.ofReal_one]
  have e : ∑ g, (aN *ᵥ w) (nilPt M sort g) =
      ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) * ∑ g, ∑ r, legCap (shoreKindCharts M) sort pc g r * w r := by
    simp only [normCapN, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  rw [e, ← mul_assoc, hs, one_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [legKappa, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one,
    star_sum, star_star, Finset.sum_mul]

theorem conc_cols {X₀ : Type} (A B : Matrix X₀ (Eh × Gm) ℂ)
    (h : A * (εE ⊗ₖ (1 : Matrix Gm Gm ℂ)) = B * (εE ⊗ₖ (1 : Matrix Gm Gm ℂ))) : A = B := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have e1 : ∀ X : Matrix X₀ (Eh × Gm) ℂ,
      X = X * (εE ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (εEᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    intro X
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hco, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e1 A, h, ← e1]

/-- The host against the concatenation, on a product vector: `e ε(x ⊗ y) = B(P x ⊗ Q y)`, expanded. -/
theorem host_conc_mulVec (x : Gm → ℂ) (y : Gh → ℂ) :
    (εEᴴ * E) *ᵥ (εE *ᵥ fun r => x r.1 * y r.2) =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        fun r => (rM (Pi.single p.1 1) *ᵥ (Pm *ᵥ x)) r.1 * (lH (Pi.single p.2 1) *ᵥ (Qh *ᵥ y)) r.2 := by
  rw [Matrix.mulVec_mulVec, host_mh, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, balanceWith_mulVec_prod_morita]

/-- **The `ω`-formula of the insertion**: `P (e^* ⊗ M)(M ⊗ κ))^* = √c P ι^*`. -/
theorem cupIns_kappa_adj (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    Pm * (((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns (legKappa M sort pc))ᴴ = rtc • (Pm * ιNᴴ) := by
  have hr := isRightActionOf_adjRight (Y := strType q [true]) (sort := sort)
    (KindCharts.strCarrier (shoreKindCharts M) [true])
  have hcutQ : aN * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = aN := by
    conv_lhs => rw [← normCapN_cut M sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, normCapN_cut M sort pc c hQi hPi]
  have hQa : ∀ (v : Gh → ℂ) (x : Gm → ℂ), aN *ᵥ (fun r : Gh × Gm => (Qh *ᵥ v) r.1 * x r.2) =
      aN *ᵥ fun r => v r.1 * x r.2 := by
    intro v x
    rw [show (fun r : Gh × Gm => (Qh *ᵥ v) r.1 * x r.2) = (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => v r.1 * x r.2 by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec], Matrix.mulVec_mulVec, hcutQ]
  have hPr : ∀ (lam : Gs → ℂ) (x : Gm → ℂ), Pm *ᵥ (rM lam *ᵥ x) = rM lam *ᵥ (Pm *ᵥ x) := by
    intro lam x
    simp only [Matrix.mulVec_mulVec]
    rw [show Pm * rM lam = rM lam * Pm from adjLeft_adjRight_comm _ sort _ pc lam]
  have hPP : ∀ x : Gm → ℂ, Pm *ᵥ (Pm *ᵥ x) = Pm *ᵥ x := fun x => by rw [Matrix.mulVec_mulVec, hPi]
  refine conc_cols _ _ (matrix_ext_prod3l fun x y x' => ?_)
  -- the left side
  have hL : (Pm * (((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns (legKappa M sort pc))ᴴ *
      (εE ⊗ₖ (1 : Matrix Gm Gm ℂ))) *ᵥ (fun p => (x p.1.1 * y p.1.2) * x' p.2) =
      rtc • (rM (fun g => (aN *ᵥ fun r : Gh × Gm => y r.1 * x' r.2) (nilPt M sort g)) *ᵥ (Pm *ᵥ x)) := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
    simp only [← Matrix.mulVec_mulVec]
    rw [kron_mulVec_prodVec εE (1 : Matrix Gm Gm ℂ) (fun r : Gm × Gh => x r.1 * y r.2) x', Matrix.one_mulVec,
      kron_mulVec_prodVec (εEᴴ * E) (1 : Matrix Gm Gm ℂ), Matrix.one_mulVec,
      host_conc_mulVec, prodVec_sum_left, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, kapIns_adj_mulVec, legKappa_pair hc, normCapN_left_vec, hQa]
    rw [rightAction_coUnit hr _ _ (coUnit_unitPair_left sort _), Matrix.sum_mulVec, Matrix.mulVec_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, hPr, hPP, smul_smul,
      smul_smul, smul_smul]
    congr 1
    ring
  have hR : (rtc • (Pm * ιNᴴ) * (εE ⊗ₖ (1 : Matrix Gm Gm ℂ))) *ᵥ (fun p => (x p.1.1 * y p.1.2) * x' p.2) =
      rtc • (rM (fun g => (aN *ᵥ fun r : Gh × Gm => y r.1 * x' r.2) (nilPt M sort g)) *ᵥ (Pm *ᵥ x)) := by
    rw [Matrix.smul_mul, Matrix.smul_mulVec]
    simp only [← Matrix.mulVec_mulVec]
    rw [kron_mulVec_prodVec εE (1 : Matrix Gm Gm ℂ) (fun r : Gm × Gh => x r.1 * y r.2) x', Matrix.one_mulVec,
      cupIns_adj_mulVec, hPr]
  rw [hL, hR]

/-- **The `ω`-formula of the insertion**, on `M`: `(e^* ⊗ M)(M ⊗ κ) P = √c ι P`. -/
theorem cupIns_kappa (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hPh : Pmᴴ = Pm) :
    (((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * kapIns (legKappa M sort pc)) * Pm = rtc • (ιN * Pm) := by
  have h := congrArg conjTranspose (cupIns_kappa_adj (M := M) hc hQi hPi)
  rw [conjTranspose_mul Pm, conjTranspose_conjTranspose, hPh, conjTranspose_smul, conjTranspose_mul Pm,
    conjTranspose_conjTranspose, hPh, Complex.star_def, Complex.conj_ofReal] at h
  exact h

/-- **The `ω`-formula of the contraction**: `(κ^* ⊗ H)(H ⊗ e) = √c β (H ⊗ E)`. -/
theorem capCon_kappa (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    kapCap (legKappa M sort pc) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)) =
      rtc • (βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E)) := by
  have hl := isLeftActionOf_adjLeft (Y := strType q [false]) (F := shoreFamily M) (sort := sort)
  refine capCon_cols M sort _ _ (matrix_ext_prod3' fun v x y => ?_)
  have hL : (kapCap (legKappa M sort pc) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)) *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE)) *ᵥ (fun p => v p.1 * (x p.2.1 * y p.2.2)) =
      rtc • (lH (fun g => (aN *ᵥ fun r : Gh × Gm => v r.1 * (Pm *ᵥ x) r.2) (nilPt M sort g)) *ᵥ (Qh *ᵥ y)) := by
    rw [← Matrix.mulVec_mulVec, one_kron_conc_mulVec, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec (1 : Matrix Gh Gh ℂ) (εEᴴ * E), Matrix.one_mulVec, host_conc_mulVec, prodVec_sum_right,
      Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, kapCap_mulVec, legKappa_pair hc, normCapN_right_vec]
    rw [leftAction_coUnit hl _ _ (coUnit_unitPair_right sort _), Matrix.sum_mulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.smul_mulVec, smul_smul]
    congr 1
    ring
  have hR : (rtc • (βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE)) *ᵥ
      (fun p => v p.1 * (x p.2.1 * y p.2.2)) =
      rtc • (lH (fun g => (aN *ᵥ fun r : Gh × Gm => v r.1 * (Pm *ᵥ x) r.2) (nilPt M sort g)) *ᵥ (Qh *ᵥ y)) := by
    rw [Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      returning_host_concat, show (1 : Matrix Gh Gh ℂ) ⊗ₖ (εE * (Pm ⊗ₖ Qh)) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Pm ⊗ₖ Qh)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec (1 : Matrix Gh Gh ℂ) (Pm ⊗ₖ Qh) v (fun r : Gm × Gh => x r.1 * y r.2), Matrix.one_mulVec,
      kron_mulVec_prodVec Pm Qh x y, one_kron_conc_mulVec, capCon_mulVec]
  rw [hL, hR]


theorem submatrix_smul' {R' C' R'' C'' : Type} (a : ℂ) (A : Matrix R' C' ℂ) (f : R'' → R') (g : C'' → C') :
    (a • A).submatrix f g = a • A.submatrix f g := by
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.smul_apply]

theorem blkMat_smul {D R C' : Type} (a : ℂ) (B : D → D → Matrix R C' ℂ) :
    a • blkMat B = blkMat fun y x => a • B y x := by
  ext p q
  simp only [blkMat, Matrix.smul_apply, Matrix.of_apply]

/-- **`(V ⊗ M)(Y ⊗ κ) = √c Π`** on the entries, on the cut of `M`. -/
theorem hostPi_kappa_block (H : HostHyps pc c s) (a y : Xo) :
    Matrix.of (fun (p q : Gh × Gm) => ∑ h₁, hostVV pc c s a y p.1 (q.1, (q.2, h₁)) * legKappa M sort pc (h₁, p.2)) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = rtc • (hostPi pc c s a y * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) := by
  rw [show hostVV pc c s a y = hostV pc c s a y * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) from rfl,
    psi_block_entries, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    cupIns_kappa H.hc H.hQi H.hPi H.hPh, Matrix.kronecker_smul, Matrix.mul_smul, hostPi_eq_v, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem hostPi_kappa_full (H : HostHyps pc c s) :
    blkMat (fun a y => Matrix.of fun (p q : Gh × Gm) =>
        ∑ h₁, hostVV pc c s a y p.1 (q.1, (q.2, h₁)) * legKappa M sort pc (h₁, p.2)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) =
      rtc • (hostPiFull pc c s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm))) := by
  rw [blkMat_kron_one, hostPiFull, blkMat_kron_one, blkMat_smul]
  exact congrArg blkMat (funext fun a => funext fun y => hostPi_kappa_block H a y)

/-- **`(ψ ⊗ M)(l ⊗ κ) = √c i l`**. -/
theorem liftPsi_kappa (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) (l : L → ℂ) :
    ((liftPsi pc c s i ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gh Xo Gm).symm
        (Equiv.prodAssoc L Gh Gm).symm) *ᵥ (fun p => l p.1 * legKappa M sort pc p.2) =
      fun r => (rtc • (i *ᵥ l)) (r.2.1, (r.1, r.2.2)) := by
  have hP : ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm)) * i = i := lift_i_fix i hi hii (hostPiFull_Mcut H)
  have hPii : hostPiFull pc c s * i = i := by rw [← hii, Matrix.mul_assoc, hi, Matrix.mul_one]
  have key : blkMat (fun a y => Matrix.of fun (p q : Gh × Gm) =>
      ∑ h₁, hostVV pc c s a y p.1 (q.1, (q.2, h₁)) * legKappa M sort pc (h₁, p.2)) * i = rtc • i := by
    rw [← hP, ← Matrix.mul_assoc, hostPi_kappa_full H, Matrix.smul_mul, Matrix.mul_assoc, hP, hPii]
  rw [liftPsi, psi_kron_vec, hostVFull, psi_blocks_vec, Matrix.mulVec_mulVec, key, Matrix.smul_mulVec]

/-- **`(H ⊗ W^*)(κ ⊗ Y) = √c Π^*`** on the entries. -/
theorem hostPi_kappa_adj_block (H : HostHyps pc c s) (x y : Xo) :
    (Matrix.of fun (p q : Gh × Gm) =>
        ∑ g, star (hostWW pc c s y x ((g, q.1), q.2) p.2) * legKappa M sort pc (p.1, g))ᴴ =
      rtc • hostPi pc c s y x := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  rw [show hostWW pc c s y x = ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostInsW pc c s y x from rfl,
    phi_block_entries, capCon_kappa H.hc H.hQi H.hPi, Matrix.smul_kronecker, submatrix_smul', Matrix.smul_mul,
    cap_cut_beside, hostW_Ecut H.hU H.hEh hEE]
  rfl

/-- **`(H ⊗ φ^*)(κ ⊗ l) = √c i l`**. -/
theorem liftPhi_adj_kappa (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) (l : L → ℂ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (liftPhi pc c s i)ᴴ) *ᵥ
        (fun p : Gh × (Gm × L) => legKappa M sort pc (p.1, p.2.1) * l p.2.2) =
      fun r => (rtc • (i *ᵥ l)) (r.2.1, (r.1, r.2.2)) := by
  have hPii : hostPiFull pc c s * i = i := by rw [← hii, Matrix.mul_assoc, hi, Matrix.mul_one]
  have hW : blkMat (fun x y => Matrix.of fun (p q : Gh × Gm) =>
      ∑ g, star (hostWW pc c s y x ((g, q.1), q.2) p.2) * legKappa M sort pc (p.1, g)) = rtc • hostPiFull pc c s := by
    have e : ∀ x y, (Matrix.of fun (p q : Gh × Gm) =>
        ∑ g, star (hostWW pc c s y x ((g, q.1), q.2) p.2) * legKappa M sort pc (p.1, g)) =
        rtc • (hostPi pc c s y x)ᴴ := by
      intro x y
      have h := hostPi_kappa_adj_block H x y
      conv_lhs => rw [← conjTranspose_conjTranspose (Matrix.of _), h]
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [e]
    rw [← blkMat_smul, ← blkMat_conjTranspose, ← hostPiFull, hostPiFull_herm H]
  rw [liftPhi, phi_adj_vec, hostWFull, phi_blocks_vec, Matrix.mulVec_mulVec, hW, Matrix.smul_mul, hPii,
    Matrix.smul_mulVec]

/-- **The Morita clause of the lift** (Lemma 15.43(iv)): `ψ` followed by `φ`, applied to `l ⊗ ev^*(𝟙)`,
is `φ φ^*` applied to `ev^*(𝟙) ⊗ l`. -/
theorem liftMorita (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) (l : L → ℂ) :
    (((1 : Matrix Gh Gh ℂ) ⊗ₖ liftPhi pc c s i) *
      ((liftPsi pc c s i ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gh Xo Gm).symm
        (Equiv.prodAssoc L Gh Gm).symm)) *ᵥ
      (fun p : L × (Gh × Gm) => l p.1 * ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (liftPhi pc c s i * (liftPhi pc c s i)ᴴ)) *ᵥ
      (fun p : Gh × (Gm × L) =>
        ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * l p.2.2) := by
  have h1 := liftPsi_kappa H i hi hii l
  have h2 := liftPhi_adj_kappa H i hi hii l
  simp only [legKappa] at h1 h2
  rw [← Matrix.mulVec_mulVec, h1, show (1 : Matrix Gh Gh ℂ) ⊗ₖ (liftPhi pc c s i * (liftPhi pc c s i)ᴴ) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ liftPhi pc c s i) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (liftPhi pc c s i)ᴴ) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mulVec_mulVec, h2]

end Shores

end SymPlGH.Paper.Section15Steps
