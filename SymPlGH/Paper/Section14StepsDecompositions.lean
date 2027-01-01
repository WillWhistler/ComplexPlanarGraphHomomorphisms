module

public import SymPlGH.Paper.Section14StepsSeenRight
public import SymPlGH.Paper.Section14StepsFromRight

/-!
# The decompositions of a displacement wire, with a numbering adjoined (Lemmas 14.30, 14.31)

A displacement wire `𝕄 = W 𝒜_s` of a side (`DisplacementWire`) has the basis `X_g = W E_g / √d`; the
algebra of the side is the label wire `𝒜_s` with the basis `e_g = E_g / √d`, and is itself the
displacement wire with `W = 1` (`DisplacementWire.one`). The decomposition of `𝕄` by `𝒜_s` is the
multiplication from the left, `ϑ(e_g ⊗ X) = E_g X`, with the projections `Π_g X_{g'} = [g = π(g')] X_{g'}`;
the multiplication from the right is `ϑ'(X ⊗ e_g) = X E_g`, with `Π'_g X_{g'} = [g = g'] X_{g'}`.

With a numbering adjoined the label wire `𝒜_s` is the code `s` of a family `F` of label wires, its
labels named by `ℓ : F.X s ≃ Fin r`, and `𝕄` is a carrier `P` of the family in the basis `(X_g)`.
The passages of `𝒜_s` are those of the colour applied to both legs of a matrix and restricted to the
algebra (the paragraph `The passages of 𝒜_s through the factors' and Lemma 14.27): with `T^X` as in
Lemma 14.27,
`T^𝕄(e_a ⊗ X) = ∑_b T_{ba} X ⊗ e_b` for the passage `T_𝕄 = P.pass s` (`IsSidePassage`), and the
self-passage of `𝒜_s` is the restriction of `T^{𝒜_s}` in the same way.

* `colour_mul`: the products of matrices commute with the passages of the colour (the second family of
  maps), for any three wires of matrices whose passages read off a column (`pass_apply_col`).
* `leftDecomposition`: `ϑ` is a decomposition of `𝕄` by `𝒜_s` (the paragraph `Decompositions').
* `right_passes`, `left_eq_right_mul`: `ϑ'` commutes with the passages of `𝒜_s`, and
  `ϑ = ϑ' ∘ T_𝕄` (Lemma 14.29, (14.fromright)).
* `lemma_14_30` (**Lemma 14.30**) and `lemma_14_31` (**Lemma 14.31**) for strings of displacement wires and
  for a displacement wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDecompositions

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsFromRight SymPlGH.Paper.StepsBothLegs
open SymPlGH.Paper.StepsNumbering (numSum_kron numKron_sum)
open scoped Matrix Kronecker ComplexConjugate

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-! ### The basis of a displacement wire -/

section Basis

variable (M : DisplacementWire A)

theorem W_adjoint_mul : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary

theorem conjE' (h : Fin r) : M.Wᴴ * A.E h * M.W = A.E (M.π.symm h) := by
  have e := M.conjE (M.π.symm h)
  rw [Equiv.apply_symm_apply] at e
  calc M.Wᴴ * A.E h * M.W = M.Wᴴ * (M.W * A.E (M.π.symm h) * M.Wᴴ) * M.W := by rw [e]
    _ = (M.Wᴴ * M.W) * A.E (M.π.symm h) * (M.Wᴴ * M.W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [W_adjoint_mul, Matrix.one_mul, Matrix.mul_one]

/-- `E_h X_g = [h = π(g)] X_g`. -/
theorem E_mul_basis (h g : Fin r) :
    A.E h * basis M g = if h = M.π g then basis M g else 0 := by
  have e : A.E h * M.W = M.W * A.E (M.π.symm h) := by
    rw [← conjE' M h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, M.unitary, Matrix.one_mul]
  rw [basis, Matrix.mul_smul, ← Matrix.mul_assoc, e, Matrix.mul_assoc, A.orth]
  by_cases hh : h = M.π g
  · rw [if_pos (by rw [hh, Equiv.symm_apply_apply]), if_pos hh, hh, Equiv.symm_apply_apply]
  · rw [if_neg (fun e' => hh (by rw [← e', Equiv.apply_symm_apply])), if_neg hh, Matrix.mul_zero,
      smul_zero]

/-- `X_g E_h = [g = h] X_g`. -/
theorem basis_mul_E (g h : Fin r) : basis M g * A.E h = if g = h then basis M g else 0 := by
  rw [basis, Matrix.smul_mul, Matrix.mul_assoc, A.orth]
  split_ifs <;> simp

theorem sqd_ne_zero_of (hd : d ≠ 0) : sqd d ≠ 0 := by
  intro h
  have := sqd_sq (d := d)
  rw [h, zero_mul] at this
  exact hd (by exact_mod_cast this.symm)

/-- **The columns of the basis are orthogonal**:
`∑_u conj(X_h(u, x')) X_g(u, x') = [h = g] (d r)⁻¹`. -/
theorem basis_col_orth (h g : Fin r) (x' : ι) :
    ∑ u, conj (basis M h u x') * basis M g u x' = if h = g then ((d : ℂ) * r)⁻¹ else 0 := by
  have e : ∑ u, conj (basis M h u x') * basis M g u x' = ((basis M h)ᴴ * basis M g) x' x' := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hE : (A.E h)ᴴ = A.E h := by
    ext a b; rw [Matrix.conjTranspose_apply]; exact E_conj h b a
  rw [e, basis, basis, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_mul, hE, Matrix.mul_assoc, ← Matrix.mul_assoc M.Wᴴ, W_adjoint_mul,
    Matrix.one_mul, A.orth]
  have hd : star (sqd d)⁻¹ * (sqd d)⁻¹ = (d : ℂ)⁻¹ := by
    rw [star_inv₀, show star (sqd d) = sqd d from conj_sqd, ← mul_inv, sqd_sq]
  split_ifs with hhg
  · subst hhg
    rw [Matrix.smul_apply, hd, A.E_eq, if_pos rfl, smul_eq_mul]
    have hv := A.v_abs h x'
    rw [mul_comm (A.v h x'), hv, mul_inv]
  · simp

/-- **An element of the displacement wire is determined by one column.** -/
theorem elt_col_inj (x' : ι) {c c' : Fin r → ℂ} (hc : ∀ u, elt M c u x' = elt M c' u x') : c = c' := by
  have hd : d ≠ 0 := by have := (A.part x').pos; omega
  have hk : ((d : ℂ) * r)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact mul_ne_zero (by exact_mod_cast hd) (by exact_mod_cast NeZero.ne r)
  funext h
  have key : ∀ c : Fin r → ℂ, ∑ u, conj (basis M h u x') * elt M c u x' = ((d : ℂ) * r)⁻¹ * c h := by
    intro c
    simp only [elt_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, mul_left_comm _ (c _)]
    simp only [basis_col_orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have := key c
  rw [Finset.sum_congr rfl fun u _ => by rw [hc u], key c'] at this
  exact (mul_left_cancel₀ hk this).symm

end Basis

/-- **The algebra of the side as a displacement wire**, with `W = 1`. -/
def DisplacementWire.one (A : SideAlgebra ι r d) : DisplacementWire A where
  W := 1
  unitary := by simp
  fixOne := by simp
  τ := 1
  parts := fun x a h => by
    rw [Matrix.one_apply_ne]
    intro e; subst e; exact h rfl
  π := 1
  conjE := fun g => by simp

/-! ### Wires of matrices and the products -/

section Products

/-- A wire of matrices with the basis `b`, whose colour passage `L` reads off a column:
`(L_{x'x} X)(u, x') = [u = x] X(x, x')`. -/
def ReadsColumn {V : Type} [Fintype V] (b : V → Matrix ι ι ℂ) (L : ι → ι → Matrix V V ℂ) : Prop :=
  ∀ x' x u (c : V → ℂ), (∑ v, (L x' x *ᵥ c) v • b v) u x' = if u = x then (∑ v, c v • b v) x x' else 0

theorem readsColumn_wire (M : DisplacementWire A) : ReadsColumn (basis M) (pass M) := by
  intro x' x u c
  have h := pass_apply_col M x' x u c
  simp only [elt] at h
  exact h

/-- **The products of matrices commute with the passages of the colour** (the second family of maps):
if `μ(e_v ⊗ e_w) = κ b₁(v) b₂(w)` in the basis `b₃`, then `L_{x'x} μ = μ ∑_{x''} L₁_{x''x} ⊗ L₂_{x'x''}`,
the colour passing the first wire and then the second. The target is determined by one column. -/
theorem colour_mul {V₁ V₂ V₃ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃]
    {b₁ : V₁ → Matrix ι ι ℂ} {L₁ : ι → ι → Matrix V₁ V₁ ℂ} (h₁ : ReadsColumn b₁ L₁)
    {b₂ : V₂ → Matrix ι ι ℂ} {L₂ : ι → ι → Matrix V₂ V₂ ℂ} (h₂ : ReadsColumn b₂ L₂)
    {b₃ : V₃ → Matrix ι ι ℂ} {L₃ : ι → ι → Matrix V₃ V₃ ℂ} (h₃ : ReadsColumn b₃ L₃)
    (inj : ∀ x' (c c' : V₃ → ℂ), (∀ u, (∑ v, c v • b₃ v) u x' = (∑ v, c' v • b₃ v) u x') → c = c')
    (κ : ℂ) (μ : Matrix V₃ (V₁ × V₂) ℂ)
    (hμ : ∀ v w, ∑ t, μ t (v, w) • b₃ t = κ • (b₁ v * b₂ w)) (x' x : ι) :
    L₃ x' x * μ = μ * ∑ x'', L₁ x'' x ⊗ₖ L₂ x' x'' := by
  -- `μ` on product vectors
  have hμv : ∀ (c₁ : V₁ → ℂ) (c₂ : V₂ → ℂ),
      ∑ t, (μ *ᵥ fun q => c₁ q.1 * c₂ q.2) t • b₃ t = κ • ((∑ v, c₁ v • b₁ v) * ∑ w, c₂ w • b₂ w) := by
    intro c₁ c₂
    calc ∑ t, (μ *ᵥ fun q => c₁ q.1 * c₂ q.2) t • b₃ t
        = ∑ t, ∑ v, ∑ w, (μ t (v, w) * (c₁ v * c₂ w)) • b₃ t := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_smul]
      _ = ∑ v, ∑ w, (c₁ v * c₂ w) • ∑ t, μ t (v, w) • b₃ t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul, mul_comm]
      _ = ∑ v, ∑ w, (c₁ v * c₂ w) • (κ • (b₁ v * b₂ w)) := by simp only [hμ]
      _ = _ := by
          rw [Finset.sum_mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [smul_mul_smul_comm, smul_comm]
  have sv : ∀ (v : V₁) (w : V₂), (Pi.single (v, w) 1 : V₁ × V₂ → ℂ) = fun q => (Pi.single v 1 : V₁ → ℂ) q.1 *
      (Pi.single w 1 : V₂ → ℂ) q.2 := by
    intro v w
    funext q; obtain ⟨a, b⟩ := q
    by_cases ha : a = v <;> by_cases hb : b = w <;> simp [Pi.single_apply, ha, hb]
  have kv : ∀ (v : V₁) (w : V₂) x'', (L₁ x'' x ⊗ₖ L₂ x' x'') *ᵥ (fun q : V₁ × V₂ =>
      (Pi.single v 1 : V₁ → ℂ) q.1 * (Pi.single w 1 : V₂ → ℂ) q.2) =
        fun q => (L₁ x'' x *ᵥ Pi.single v 1) q.1 * (L₂ x' x'' *ᵥ Pi.single w 1) q.2 := by
    intro v w x''
    funext q
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  suffices cols : ∀ v w, (L₃ x' x * μ) *ᵥ Pi.single (v, w) 1 =
      (μ * ∑ x'', L₁ x'' x ⊗ₖ L₂ x' x'') *ᵥ Pi.single (v, w) 1 by
    ext t ⟨v, w⟩
    have := congrFun (cols v w) t
    simpa [Matrix.mulVec_single] using this
  intro v w
  apply inj x'
  intro u
  rw [← Matrix.mulVec_mulVec, h₃, sv, hμv, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec]
  simp only [kv, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hμv, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, ← Finset.mul_sum]
  split_ifs with hu
  · congr 1
    refine Finset.sum_congr rfl fun x'' _ => ?_
    rw [Finset.sum_eq_single x'']
    · rw [h₂, if_pos rfl]
      have := h₁ x'' x u (Pi.single v 1)
      rw [hu] at this ⊢
      rw [this, if_pos rfl]
    · intro y _ hy
      rw [h₂, if_neg hy, mul_zero]
    · simp
  · symm
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun x'' _ => ?_
    rw [Finset.sum_eq_single x'']
    · rw [h₁, if_neg hu, zero_mul]
    · intro y _ hy
      rw [h₂, if_neg hy, mul_zero]
    · simp

end Products

/-! ### The label wire of the side -/

theorem sum4_outer_inner_swap {A₁ B₁ C₁ D₁ N : Type} [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype D₁]
    [AddCommMonoid N] (f : A₁ → B₁ → C₁ → D₁ → N) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ c, ∑ b, ∑ e, f a b c e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ e, ∑ b, f a b c e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

section Labels

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (ℓ : F.X s ≃ Fin r)

variable (A) in
/-- **The basis vector `e_a = E_{ℓ(a)} / √d`** of the label wire `𝒜_s`, as a matrix on the colours. -/
def eLab (a : F.X s) : Matrix ι ι ℂ := basis (DisplacementWire.one A) (ℓ a)

variable (A) in
/-- **The passage of the colour through `𝒜_s`**, in the basis of its labels. -/
def sidePassA : Matrix (F.X s × ι) (ι × F.X s) ℂ :=
  fun p q => pass (DisplacementWire.one A) p.2 q.1 (ℓ p.1) (ℓ q.2)

theorem passageBlock_sidePassA (x' x : ι) (a b : F.X s) :
    passageBlock (sidePassA A F s ℓ) x' x a b = pass (DisplacementWire.one A) x' x (ℓ a) (ℓ b) := rfl

variable (A) in
/-- **A passage of `𝒜_s` through a wire `V` is the restriction of `T^V`**: the colour applied to both
legs of `e_a` and then read in the basis of the labels, `T^V(e_a ⊗ ξ) = ∑_b T_{ba} ξ ⊗ e_b`. -/
def IsSidePassage {V : Type} [Fintype V] [DecidableEq V] (pass : Matrix (V × ι) (ι × V) ℂ)
    (T : Matrix (V × F.X s) (F.X s × V) ℂ) : Prop :=
  ∀ a x' z', carry pass (eLab A F s ℓ a) x' z' = ∑ b, eLab A F s ℓ b x' z' • passageBlock T b a

theorem readsColumn_labels : ReadsColumn (eLab A F s ℓ) (fun x' x => passageBlock (sidePassA A F s ℓ) x' x) := by
  intro x' x u c
  have h := readsColumn_wire (DisplacementWire.one A) x' x u (fun g => c (ℓ.symm g))
  have e1 : ∀ (f : Fin r → Matrix ι ι ℂ), ∑ v, f (ℓ v) = ∑ g, f g :=
    fun f => Fintype.sum_equiv ℓ _ _ (fun _ => rfl)
  have hv : ∀ v, (passageBlock (sidePassA A F s ℓ) x' x *ᵥ c) v =
      (pass (DisplacementWire.one A) x' x *ᵥ fun g => c (ℓ.symm g)) (ℓ v) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, passageBlock_sidePassA]
    exact (Fintype.sum_equiv ℓ _ _ (fun w => by simp)).trans rfl
  simp only [hv, eLab]
  rw [e1 (fun g => (pass (DisplacementWire.one A) x' x *ᵥ fun g => c (ℓ.symm g)) g •
    basis (DisplacementWire.one A) g)]
  rw [h]
  congr 1
  simp only [← e1 (fun g => c (ℓ.symm g) • basis (DisplacementWire.one A) g), Equiv.symm_apply_apply]

/-- **The labels are orthonormal**: `∑_{x, z} conj(e_{a'}(x, z)) e_a(x, z) = [a = a']`. -/
theorem eLab_orth [Nonempty ι] (a a' : F.X s) :
    ∑ x, ∑ z, conj (eLab A F s ℓ a' x z) * eLab A F s ℓ a x z = if a = a' then 1 else 0 := by
  rw [Finset.sum_comm]
  simp only [eLab, basis_col_orth, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_eq A]
  by_cases h : a = a'
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have hd : d ≠ 0 := by have := (A.part (Classical.arbitrary ι)).pos; omega
    push_cast
    field_simp [NeZero.ne r]
  · rw [if_neg (fun e => h (ℓ.injective e).symm), if_neg h]

/-- **Step I in the basis of the labels** (Lemma 14.27): a map that commutes with the passages of the
colour commutes with those of `𝒜_s`, the passages of `𝒜_s` being restrictions of `T^V`. -/
theorem side_passes_of_colour [Nonempty ι] {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {pass : Matrix (V × ι) (ι × V) ℂ} {pass' : Matrix (W × ι) (ι × W) ℂ}
    {T : Matrix (V × F.X s) (F.X s × V) ℂ} {T' : Matrix (W × F.X s) (F.X s × W) ℂ}
    (hT : IsSidePassage A F s ℓ pass T) (hT' : IsSidePassage A F s ℓ pass' T') {f : Matrix W V ℂ}
    (hf : ∀ x' x, passageBlock pass' x' x * f = f * passageBlock pass x' x) (a b : F.X s) :
    passageBlock T' b a * f = f * passageBlock T b a := by
  have hc : ∀ Z x' z', carry pass' Z x' z' * f = f * carry pass Z x' z' := by
    intro Z x' z'
    simp only [carry, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hf, Matrix.mul_assoc]
  have key : ∀ x' z', ∑ c, eLab A F s ℓ c x' z' • (passageBlock T' c a * f) =
      ∑ c, eLab A F s ℓ c x' z' • (f * passageBlock T c a) := by
    intro x' z'
    have := hc (eLab A F s ℓ a) x' z'
    rw [hT' a x' z', hT a x' z', Matrix.sum_mul, Matrix.mul_sum] at this
    simpa only [Matrix.smul_mul, Matrix.mul_smul] using this
  have ext : ∀ (G : F.X s → Matrix W V ℂ), ∑ x', ∑ z', conj (eLab A F s ℓ b x' z') •
      ∑ c, eLab A F s ℓ c x' z' • G c = G b := by
    intro G
    calc ∑ x', ∑ z', conj (eLab A F s ℓ b x' z') • ∑ c, eLab A F s ℓ c x' z' • G c
        = ∑ x', ∑ z', ∑ c, (conj (eLab A F s ℓ b x' z') * eLab A F s ℓ c x' z') • G c := by
          simp only [Finset.smul_sum, smul_smul]
      _ = ∑ c, (∑ x', ∑ z', conj (eLab A F s ℓ b x' z') * eLab A F s ℓ c x' z') • G c := by
          rw [Finset.sum_congr rfl fun x' _ => Finset.sum_comm, Finset.sum_comm]
          simp only [Finset.sum_smul]
      _ = G b := by
          simp only [eLab_orth F s ℓ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
  rw [← ext (fun c => passageBlock T' c a * f), ← ext (fun c => f * passageBlock T c a)]
  simp only [key]

/-- **The passage of `𝒜_s` through a string is a restriction** when the passages through its wires
are: the label passes the first wire and then the second. -/
theorem isSidePassage_string {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {p₁ : Matrix (V₁ × ι) (ι × V₁) ℂ} {p₂ : Matrix (V₂ × ι) (ι × V₂) ℂ}
    {T₁ : Matrix (V₁ × F.X s) (F.X s × V₁) ℂ} {T₂ : Matrix (V₂ × F.X s) (F.X s × V₂) ℂ}
    (h₁ : IsSidePassage A F s ℓ p₁ T₁) (h₂ : IsSidePassage A F s ℓ p₂ T₂) :
    IsSidePassage A F s ℓ (stringPass p₁ p₂) (successiveCarrierPassage T₁ T₂) := by
  unfold IsSidePassage at h₁ h₂ ⊢
  intro a x' z'
  have expand : ∀ Z : Matrix ι ι ℂ, carry (stringPass p₁ p₂) Z x' z' =
      ∑ x'', ∑ z'', carry p₁ Z x'' z'' ⊗ₖ (passageBlock p₂ x' x'' * passageBlock p₂ z' z'') := by
    intro Z
    calc carry (stringPass p₁ p₂) Z x' z'
        = ∑ x, ∑ z, ∑ x'', ∑ z'', Z x z • ((passageBlock p₁ x'' x * passageBlock p₁ z'' z) ⊗ₖ
            (passageBlock p₂ x' x'' * passageBlock p₂ z' z'')) := by
          simp only [carry, passageBlock_stringPass, Finset.sum_mul, Finset.mul_sum,
            ← Matrix.mul_kronecker_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x'', ∑ z'', ∑ x, ∑ z, Z x z • ((passageBlock p₁ x'' x * passageBlock p₁ z'' z) ⊗ₖ
            (passageBlock p₂ x' x'' * passageBlock p₂ z' z'')) := sum4_outer_inner_swap _
      _ = _ := by
          refine Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun z'' _ => ?_
          simp only [carry, numSum_kron, Matrix.smul_kronecker]
  calc carry (stringPass p₁ p₂) (eLab A F s ℓ a) x' z'
      = ∑ x'', ∑ z'', (∑ c, eLab A F s ℓ c x'' z'' • passageBlock T₁ c a) ⊗ₖ
          (passageBlock p₂ x' x'' * passageBlock p₂ z' z'') := by
        rw [expand]; simp only [h₁]
    _ = ∑ c, passageBlock T₁ c a ⊗ₖ carry p₂ (eLab A F s ℓ c) x' z' := by
        simp only [numSum_kron, Matrix.smul_kronecker, carry, numKron_sum, Matrix.kronecker_smul]
        rw [Finset.sum_congr rfl fun x'' _ => Finset.sum_comm, Finset.sum_comm]
    _ = ∑ c, passageBlock T₁ c a ⊗ₖ ∑ b, eLab A F s ℓ b x' z' • passageBlock T₂ b c := by
        simp only [h₂]
    _ = _ := by
        simp only [numKron_sum, Matrix.kronecker_smul, passageBlock_successiveCarrierPassage, Finset.smul_sum]
        exact Finset.sum_comm

end Labels

/-! ### The two decompositions of a displacement wire -/

section Wire

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (ℓ : F.X s ≃ Fin r)
  [Nonempty ι] (M : DisplacementWire A)

theorem d_ne_zero (A' : SideAlgebra ι r d) : d ≠ 0 := by
  have := (A'.part (Classical.arbitrary ι)).pos; omega

/-- **The decomposition by the multiplication from the left**, `ϑ(e_a ⊗ X_{g'}) = E_{ℓ(a)} X_{g'}`, in the
basis `(X_g)`. -/
def leftMat : Matrix (Fin r) (F.X s × Fin r) ℂ :=
  Matrix.of fun y q => if y = q.2 ∧ ℓ q.1 = M.π q.2 then 1 else 0

/-- **The multiplication from the right**, `ϑ'(X_{g'} ⊗ e_a) = X_{g'} E_{ℓ(a)}`, in the basis `(X_g)`. -/
def rightMat : Matrix (Fin r) (Fin r × F.X s) ℂ :=
  Matrix.of fun y q => if y = q.1 ∧ q.1 = ℓ q.2 then 1 else 0

theorem eLab_eq (a : F.X s) : eLab A F s ℓ a = (sqd d)⁻¹ • A.E (ℓ a) := by
  simp [eLab, basis, DisplacementWire.one]

theorem leftMat_basis (a : F.X s) (y' : Fin r) :
    ∑ t, leftMat F s ℓ M t (a, y') • basis M t = sqd d • (eLab A F s ℓ a * basis M y') := by
  rw [eLab_eq, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ (sqd_ne_zero_of (d_ne_zero A)), one_smul,
    E_mul_basis]
  rw [Finset.sum_eq_single y']
  · simp only [leftMat, Matrix.of_apply, true_and]
    split_ifs <;> simp
  · intro t _ ht; simp [leftMat, ht]
  · simp

theorem rightMat_basis (y' : Fin r) (b : F.X s) :
    ∑ t, rightMat F s ℓ t (y', b) • basis M t = sqd d • (basis M y' * eLab A F s ℓ b) := by
  rw [eLab_eq, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (sqd_ne_zero_of (d_ne_zero A)), one_smul,
    basis_mul_E]
  rw [Finset.sum_eq_single y']
  · simp only [rightMat, Matrix.of_apply, true_and]
    split_ifs <;> simp
  · intro t _ ht; simp [rightMat, ht]
  · simp

theorem elt_inj' (x' : ι) (c c' : Fin r → ℂ)
    (h : ∀ u, (∑ v, c v • basis M v) u x' = (∑ v, c' v • basis M v) u x') : c = c' :=
  elt_col_inj M x' h

/-- The multiplication from the left commutes with the passages of the colour. -/
theorem left_colour (x' x : ι) :
    passageBlock (passM M) x' x * leftMat F s ℓ M =
      leftMat F s ℓ M * passageBlock (stringPass (sidePassA A F s ℓ) (passM M)) x' x :=
  colour_mul (readsColumn_labels F s ℓ) (readsColumn_wire M) (readsColumn_wire M)
    (fun x' c c' h => elt_inj' M x' c c' h) (sqd d) (leftMat F s ℓ M) (leftMat_basis F s ℓ M) x' x

/-- The multiplication from the right commutes with the passages of the colour. -/
theorem right_colour (x' x : ι) :
    passageBlock (passM M) x' x * rightMat F s ℓ =
      rightMat F s ℓ * passageBlock (stringPass (passM M) (sidePassA A F s ℓ)) x' x :=
  colour_mul (readsColumn_wire M) (readsColumn_labels F s ℓ) (readsColumn_wire M)
    (fun x' c c' h => elt_inj' M x' c c' h) (sqd d) (rightMat F s ℓ) (rightMat_basis F s ℓ M) x' x

variable {F s ℓ M} {P : F.Carrier (Fin r)} (hM : IsSidePassage A F s ℓ (passM M) (P.pass s))
  (hA : IsSidePassage A F s ℓ (sidePassA A F s ℓ) (F.cross s s))

include hM hA in
/-- **The decomposition by the multiplication from the left commutes with the passages of `𝒜_s`**
(the paragraph `Decompositions', with Step I). -/
theorem left_passes (a b : F.X s) :
    passageBlock (P.pass s) a b * leftMat F s ℓ M =
      leftMat F s ℓ M * passageBlock (successiveCarrierPassage (F.cross s s) (P.pass s)) a b :=
  side_passes_of_colour F s ℓ (isSidePassage_string F s ℓ hA hM) hM (left_colour F s ℓ M) b a

include hM hA in
/-- **The multiplication from the right commutes with the passages of `𝒜_s`.** -/
theorem right_passes (a b : F.X s) :
    passageBlock (P.pass s) a b * rightMat F s ℓ =
      rightMat F s ℓ * passageBlock (successiveCarrierPassage (P.pass s) (F.cross s s)) a b :=
  side_passes_of_colour F s ℓ (isSidePassage_string F s ℓ hM hA) hM (right_colour F s ℓ M) b a

theorem diag_herm (p : Fin r → Prop) [DecidablePred p] :
    (Matrix.of fun y y' : Fin r => if y = y' ∧ p y' then (1 : ℂ) else 0).IsHermitian := by
  ext y y'
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : y = y'
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

theorem diag_idem (p : Fin r → Prop) [DecidablePred p] :
    (Matrix.of fun y y' : Fin r => if y = y' ∧ p y' then (1 : ℂ) else 0) *
      (Matrix.of fun y y' : Fin r => if y = y' ∧ p y' then (1 : ℂ) else 0) =
    Matrix.of fun y y' : Fin r => if y = y' ∧ p y' then (1 : ℂ) else 0 := by
  ext y y'
  rw [Matrix.mul_apply, Finset.sum_eq_single y']
  · simp only [Matrix.of_apply]
    by_cases h : y = y' <;> by_cases hp : p y' <;> simp [h, hp]
  · intro t _ ht
    simp only [Matrix.of_apply]
    rw [if_neg (show ¬(t = y' ∧ p y') from fun e => ht e.1), mul_zero]
  · simp

/-- **The decomposition of a displacement wire by `𝒜_s`**: the multiplication from the left, with the
projections `Π_a X_{g'} = [ℓ(a) = π(g')] X_{g'}` (the paragraph `Decompositions'). -/
def leftDecomposition : StepsNumbering.Decomposition F s P where
  θ := leftMat F s ℓ M
  passes := fun a b => left_passes hM hA a b
  herm := fun a => by
    simpa [leftMat] using diag_herm (fun y' => ℓ a = M.π y')
  idem := fun a => by
    simpa [leftMat] using diag_idem (fun y' => ℓ a = M.π y')
  sum := by
    ext y y'
    simp only [Matrix.sum_apply, Matrix.of_apply, leftMat, Matrix.one_apply]
    by_cases h : y = y'
    · subst h
      simp only [true_and, ite_true]
      rw [Finset.sum_eq_single (ℓ.symm (M.π y))]
      · simp
      · intro a _ ha
        rw [if_neg]
        intro e; exact ha (by rw [← e, Equiv.symm_apply_apply])
      · simp
    · simp [h]

theorem leftDecomposition_θ : (leftDecomposition hM hA).θ = leftMat F s ℓ M := rfl

theorem eltM_sum_smul {κ : Type} [Fintype κ] (k : κ → ℂ) (v : κ → Fin r → ℂ) :
    elt M (∑ b, k b • v b) = ∑ b, k b • elt M (v b) := by
  simp only [elt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem eltM_sum {κ : Type} [Fintype κ] (v : κ → Fin r → ℂ) :
    elt M (∑ b, v b) = ∑ b, elt M (v b) := by
  simpa using eltM_sum_smul (M := M) (fun _ => (1 : ℂ)) v

theorem E_mul_elt (h : Fin r) (c : Fin r → ℂ) :
    A.E h * elt M c = elt M (fun y => if h = M.π y then c y else 0) := by
  simp only [elt, Matrix.mul_sum, Matrix.mul_smul, E_mul_basis]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem elt_mul_E (h : Fin r) (c : Fin r → ℂ) :
    elt M c * A.E h = elt M (fun y => if y = h then c y else 0) := by
  simp only [elt, Matrix.sum_mul, Matrix.smul_mul, basis_mul_E]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem sum_mul_single_apply (Y : ι → ι → Matrix ι ι ℂ) (u w : ι) :
    (∑ x', ∑ z', Y x' z' * Matrix.single x' z' (1 : ℂ)) u w = ∑ x', Y x' w u x' := by
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single w]
  · rw [Matrix.mul_apply, Finset.sum_eq_single x']
    · simp [Matrix.single_apply]
    · intro t _ ht; simp [Matrix.single_apply, Ne.symm ht]
    · simp
  · intro z' _ hz
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun t _ => by simp [Matrix.single_apply, hz]
  · simp

include hM in
/-- **(14.fromright) in the basis**: `E_{ℓ(a)} X = ∑_b (T_{ba} X) E_{ℓ(b)}`, the passage `T_𝕄` of
`𝒜_s` through `𝕄` being the restriction of `T^𝕄`. -/
theorem fromRight_side (a : F.X s) (c : Fin r → ℂ) :
    A.E (ℓ a) * elt M c = ∑ b, elt M (passageBlock (P.pass s) b a *ᵥ c) * A.E (ℓ b) := by
  have h := fromRight M (ℓ a) c
  have he : (sqd d)⁻¹ • A.E (ℓ a) = eLab A F s ℓ a := (eLab_eq F s ℓ a).symm
  rw [he] at h
  rw [← h]
  ext u w
  rw [Matrix.smul_apply, sum_mul_single_apply, Matrix.sum_apply]
  simp only [hM a, Matrix.sum_mulVec, Matrix.smul_mulVec, eltM_sum_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, eLab_eq]
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have hs : sqd d * (sqd d)⁻¹ = 1 := mul_inv_cancel₀ (sqd_ne_zero_of (d_ne_zero A))
  calc sqd d * ((sqd d)⁻¹ * A.E (ℓ b) x' w * elt M (passageBlock (P.pass s) b a *ᵥ c) u x')
      = (sqd d * (sqd d)⁻¹) * (elt M (passageBlock (P.pass s) b a *ᵥ c) u x' * A.E (ℓ b) x' w) := by ring
    _ = _ := by rw [hs, one_mul]

include hM in
/-- **The decomposition is the multiplication from the right after the passage** (Lemma 14.29,
(14.fromright)): `ϑ = ϑ' ∘ T_𝕄`. -/
theorem left_eq_right_mul : leftMat F s ℓ M = rightMat F s ℓ * P.pass s := by
  have key : ∀ (a : F.X s) (c : Fin r → ℂ) (y : Fin r),
      (passageBlock (P.pass s) (ℓ.symm y) a *ᵥ c) y = if ℓ a = M.π y then c y else 0 := by
    intro a c
    have h := fromRight_side hM a c
    rw [E_mul_elt] at h
    simp only [elt_mul_E] at h
    rw [← eltM_sum] at h
    have h' := elt_col_inj M (Classical.arbitrary ι) (fun u => congrFun (congrFun h u) _)
    intro y
    have := congrFun h' y
    rw [this, Finset.sum_apply, Finset.sum_eq_single (ℓ.symm y)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e; exact hb (by rw [e, Equiv.symm_apply_apply])
    · simp
  ext y ⟨a, y'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single (ℓ.symm y)]
    · have := key a (Pi.single y' 1) y
      have e : (passageBlock (P.pass s) (ℓ.symm y) a *ᵥ Pi.single y' 1) y =
          P.pass s (y, ℓ.symm y) (a, y') := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, passageBlock]
      rw [e] at this
      simp only [rightMat, leftMat, Matrix.of_apply, Equiv.apply_symm_apply, and_self, ite_true, one_mul]
      rw [this]
      by_cases h1 : y = y'
      · subst h1; simp
      · simp [h1, Pi.single_apply]
    · intro b _ hb
      simp only [rightMat, Matrix.of_apply]
      rw [if_neg (fun e => hb (by rw [e.2, Equiv.symm_apply_apply])), zero_mul]
    · simp
  · intro y'' _ hy
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [rightMat, Matrix.of_apply]
    rw [if_neg (fun e => hy e.1.symm), zero_mul]
  · simp

end Wire

/-! ### Lemmas 14.30 and 14.31 for displacement wires -/

section Printed

open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.StepsNumbers SymPlGH.Paper.StepsSeenRight

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {s : σ} {ℓ : F.X s ≃ Fin r}
  [Nonempty ι] {n : ℕ}

/-- **Lemma 14.30 (numbers)**. Let `X_1 ⋯ X_k` be a string of displacement wires `Ms j` of the side
`s` (the first `k` of them), with a numbering adjoined: the label wire `𝒜_s` is the code `s` of a
family with `n + 2` labels, each `Ms j` a carrier `Ps j` whose passage is that of `𝒜_s`, and `D j` the
decomposition of `Ms j` by the multiplication from the left. Then:
the formula `Θ^{(j)}_i (ϱ ⊗ X) = ∑_g ϱ · γ_i(e_g) ⊗ Π_g X`; for each `j < k` the `Θ^{(j)}_i` are
projections, pairwise orthogonal, with sum `1`; those of different indices commute; and
`N ⊗ X_1 ⊗ ⋯ ⊗ X_k` is the orthogonal sum, over the tuples of numbers, of the ranges of
`Θ^{(1)}_{i_1} ⋯ Θ^{(k)}_{i_k}`. -/
theorem lemma_14_30 (full : Fintype.card (F.X s) = n + 2) (Ms : ℕ → DisplacementWire A)
    (Ps : ℕ → F.Carrier (Fin r)) (hMs : ∀ j, IsSidePassage A F s ℓ (passM (Ms j)) ((Ps j).pass s))
    (hA : IsSidePassage A F s ℓ (sidePassA A F s ℓ) (F.cross s s)) :
    let D : ∀ j, Decomposition F s (Ps j) := fun j => leftDecomposition (hMs j) hA
    (∀ (j : ℕ) (i : Fin (n + 2)), thetaStr F s n Ps D (j + 1) j i =
      reN F s n (∑ g, rightAct F s n ((strCarrier F Ps j).pass s) (gam F s n i g) ⊗ₖ
        (Matrix.of fun y y' => leftMat F s ℓ (Ms j) y (g, y')))) ∧
    (∀ k j, j < k →
      (∀ i, (thetaStr F s n Ps D k j i)ᴴ = thetaStr F s n Ps D k j i) ∧
      (∀ i i', thetaStr F s n Ps D k j i * thetaStr F s n Ps D k j i' =
        if i = i' then thetaStr F s n Ps D k j i else 0) ∧
      ∑ i, thetaStr F s n Ps D k j i = F.regularProjection s n ⊗ₖ (1 : Matrix (Str (Fin r) k) _ ℂ)) ∧
    (∀ k j l, j < l → l < k → ∀ i i', thetaStr F s n Ps D k j i * thetaStr F s n Ps D k l i' =
      thetaStr F s n Ps D k l i' * thetaStr F s n Ps D k j i) ∧
    (∀ k (t : Fin (k + 1) → Fin (n + 2)), tupleProj F s n Ps D (k + 1) t =
      (List.ofFn fun j : Fin (k + 1) => thetaStr F s n Ps D (k + 1) j (t j)).prod) ∧
    (∀ k,
      (∀ t, (tupleProj F s n Ps D k t)ᴴ = tupleProj F s n Ps D k t ∧
        tupleProj F s n Ps D k t * tupleProj F s n Ps D k t = tupleProj F s n Ps D k t) ∧
      (∀ t t', t ≠ t' → tupleProj F s n Ps D k t * tupleProj F s n Ps D k t' = 0) ∧
      ∑ t, tupleProj F s n Ps D k t = F.regularProjection s n ⊗ₖ (1 : Matrix (Str (Fin r) k) _ ℂ)) := by
  intro D
  refine ⟨fun j i => thetaStr_formula F s n Ps D j i, fun k j hj => thetaStr_projections F s n Ps D full k j hj,
    fun k j l hjl hl i i' => thetaStr_comm F s n Ps D full k j l hjl hl i i',
    fun k t => tupleProj_eq_prod F s n Ps D full k t, fun k => (tupleProj_props F s n Ps D full k).2⟩

/-- The projections `Π'_a X_{g'} = [g' = ℓ(a)] X_{g'}` of the multiplication from the right. -/
theorem rightMat_herm (a : F.X s) :
    (Matrix.of fun y y' => rightMat F s ℓ y (y', a)).IsHermitian := by
  simpa [rightMat] using diag_herm (fun y' => y' = ℓ a)

theorem rightMat_idem (a : F.X s) :
    (Matrix.of fun y y' => rightMat F s ℓ y (y', a)) * (Matrix.of fun y y' => rightMat F s ℓ y (y', a)) =
      Matrix.of fun y y' => rightMat F s ℓ y (y', a) := by
  simpa [rightMat] using diag_idem (fun y' => y' = ℓ a)

theorem rightMat_sum : ∑ a, (Matrix.of fun y y' => rightMat F s ℓ y (y', a)) = 1 := by
  ext y y'
  simp only [Matrix.sum_apply, Matrix.of_apply, rightMat, Matrix.one_apply]
  by_cases h : y = y'
  · subst h
    simp only [true_and, ite_true]
    rw [Finset.sum_eq_single (ℓ.symm y)]
    · simp
    · intro a _ ha
      rw [if_neg]
      intro e; exact ha (by rw [e, Equiv.symm_apply_apply])
    · simp
  · simp [h]

/-- **Lemma 14.31 (seen from the right), (14.seenright)**: for a displacement wire `𝕄` of the side `s`,
with a numbering adjoined, and every number `i`, `P_𝕄 Θ_i = Θ'_i P_𝕄`, where
`Θ'_i (X ⊗ η) = ∑_g Π'_g X ⊗ γ_i(e_g) η` with the projections `Π'_g` of the multiplication from the
right: the decomposition of `𝕄` is carried by the `Π'_g`, with the elements `γ_i(e_g)` of `N`. -/
theorem lemma_14_31 (full : Fintype.card (F.X s) = n + 2) {M : DisplacementWire A} {P : F.Carrier (Fin r)}
    (hM : IsSidePassage A F s ℓ (passM M) (P.pass s))
    (hA : IsSidePassage A F s ℓ (sidePassA A F s ℓ) (F.cross s s)) (i : Fin (n + 2)) :
    numPass F s n (P.pass s) * Theta F s n (leftDecomposition hM hA) i =
      thetaRight F s n (fun a => Matrix.of fun y y' => rightMat F s ℓ y (y', a)) i *
        numPass F s n (P.pass s) :=
  seenRight_carried F s n full P (leftDecomposition hM hA) (rightMat F s ℓ) (right_passes hM hA)
    rightMat_herm rightMat_idem rightMat_sum (left_eq_right_mul hM) i

end Printed

end SymPlGH.Paper.StepsDecompositions
