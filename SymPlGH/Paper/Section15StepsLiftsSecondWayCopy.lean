module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayColumns
public import SymPlGH.Paper.Section15StepsLiftsSecondWayOnRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.48 ((10d)): the second way respects the coproduct, and is a passage on `Z`

The padding `c^Z_D = (1 ⊗ 1 ⊗ ψ_P)(1 ⊗ u^* ⊗ 1)(φ_P ⊗ 1 ⊗ 1)` of `u^* = u_{Y,P}^*` respects the coproduct of the
letter `D`: the lift of the coproduct `μ^* : D → D D` is `U μ^{♮*}`, and

* `φ_P` and `ψ_P` respect it, by the padding of the product (8b) and the lift of `μ` read through its adjoint
  (`phi_coproduct`, `psi_coproduct`, with `j μ^* = Δ`, the copying of `D`);
* `u^*` respects it, by the adjoint of (15.umult) (`umult_of_dom`: both sides of (15.umult) vanish off the
  products over `𝒩`).

So the columns of `c^Z_D` are orthogonal idempotents; as it is a partial isometry from `D ⊗ Π_Z` onto `Π_Z ⊗ D`
it is a passage on the range of `Π_Z` (Lemma 13.4), and so is the second way realised in `T_Y⁺` on the range
of `Q_Z`.

* `stringJuxt_adjoint_mul`, `stringJuxt_mul_adjoint`, `stringJuxt_mul_strMul_adjoint`.
* `copyMat`, `phi_copy_apply`, `psi_copy_apply`, `w_copy_apply`: the three clauses entrywise.
* `mul_gram_of_idem`, `isLiftOf_conjTranspose`: partial isometries; lifting respects adjoints.
* `secondPassRaw_onRange`, `secondPassZ_onRange`, `secondPass_onRange`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strings
variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

theorem stringJuxt_adjoint_mul (L L' : List FineLetter) : (stringJuxt d L L')ᴴ * stringJuxt d L L' = 1 := by
  ext x y
  simp only [stringJuxt, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, (stringAppendEquiv d L L').injective.eq_iff]
  by_cases h : x = y <;> simp [h, eq_comm]

theorem stringJuxt_mul_adjoint (L L' : List FineLetter) : stringJuxt d L L' * (stringJuxt d L L')ᴴ = 1 := by
  ext p p'
  simp only [stringJuxt, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  rw [← (stringAppendEquiv d L L').symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : p' = p
  · simp [h]
  · simp only [h, ite_false]; rw [if_neg (fun e => h e.symm)]

/-- **The coproduct of a letter**: `j μ^* = Δ`, the copying `x ↦ x ⊗ x`. -/
theorem stringJuxt_mul_strMul_adjoint (b : Bool)
    (j : Matrix (stringWire d [(b, false)] × stringWire d [(b, false)]) (stringWire d [(b, false), (b, false)]) ℂ)
    (hj : j = stringJuxt d [(b, false)] [(b, false)]) :
    j * (strMul d b)ᴴ =
      Matrix.of fun (p : stringWire d [(b, false)] × stringWire d [(b, false)]) (x : stringWire d [(b, false)]) =>
        if p.1 = x ∧ p.2 = x then (1 : ℂ) else 0 := by
  subst hj
  ext p x
  rw [Matrix.mul_apply, Finset.sum_eq_single ((stringAppendEquiv d [(b, false)] [(b, false)]).symm p)]
  · simp only [stringJuxt, Matrix.of_apply, Equiv.apply_symm_apply, ite_true, one_mul, conjTranspose_apply, strMul]
    obtain ⟨⟨f1, u1⟩, ⟨f2, u2⟩⟩ := p
    obtain ⟨x1, u⟩ := x
    cases u1; cases u2; cases u
    show star (if x1 = f1 ∧ x1 = f2 then (1 : ℂ) else 0) = _
    have hp1 : ((f1, PUnit.unit) : stringWire d [(b, false)]) = (x1, PUnit.unit) ↔ x1 = f1 :=
      ⟨fun e => (congrArg Prod.fst e).symm, fun e => e ▸ rfl⟩
    have hp2 : ((f2, PUnit.unit) : stringWire d [(b, false)]) = (x1, PUnit.unit) ↔ x1 = f2 :=
      ⟨fun e => (congrArg Prod.fst e).symm, fun e => e ▸ rfl⟩
    split_ifs with ha hb hb
    · simp
    · exact absurd ⟨hp1.2 ha.1, hp2.2 ha.2⟩ hb
    · exact absurd ⟨hp1.1 hb.1, hp2.1 hb.2⟩ ha
    · simp
  · intro y _ hy
    simp only [stringJuxt, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h; apply hy; rw [← h]; simp
  · simp
end Strings

section Generic

variable {Mt Ut Lt Ht Xo : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xo] [DecidableEq Xo]

/-- The copying `x ↦ x ⊗ x` of a label wire. -/
def copyMat (Xo : Type) [DecidableEq Xo] : Matrix (Xo × Xo) Xo ℂ :=
  Matrix.of fun p x => if p.1 = x ∧ p.2 = x then 1 else 0

theorem phi_copy_apply (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (m : Matrix (Lt × Lt) Lt ℂ)
    (h : ((1 : Matrix Mt Mt ℂ) ⊗ₖ m) * φ =
      (φ ⊗ₖ (1 : Matrix Lt Lt ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (copyMat Xo ⊗ₖ (1 : Matrix Mt Mt ℂ)))
    (x : Xo) (mm : Mt) (p q : Lt) (m₀ : Mt) :
    ∑ m₁, φ (mm, p) (x, m₁) * φ (m₁, q) (x, m₀) = ∑ r, m (p, q) r * φ (mm, r) (x, m₀) := by
  have e := congrFun (congrFun h (mm, (p, q))) (x, m₀)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, copyMat,
    Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and] at e
  rw [← e]

theorem psi_copy_apply (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (m : Matrix (Lt × Lt) Lt ℂ)
    (h : ((1 : Matrix Ht Ht ℂ) ⊗ₖ copyMat Xo) * ψ =
      (ψ ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix Lt Lt ℂ) ⊗ₖ ψ).submatrix id (Equiv.prodAssoc _ _ _) * (m ⊗ₖ (1 : Matrix Ht Ht ℂ)))
    (a c : Xo) (h₁ h₀ : Ht) (r' : Lt) :
    ∑ p', ∑ q', (∑ k, ψ (h₁, a) (p', k) * ψ (k, c) (q', h₀)) * m (p', q') r' =
      if a = c then ψ (h₁, a) (r', h₀) else 0 := by
  have e := congrFun (congrFun h (h₁, (a, c))) (r', h₀)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, copyMat,
    Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and] at e
  rw [← e]
  by_cases hac : a = c
  · subst hac; simp
  · rw [if_neg (Ne.symm hac), if_neg hac]

theorem w_copy_apply (u : Matrix (Lt × Ut) (Ut × Lt) ℂ) (μ : Matrix Lt (Lt × Lt) ℂ)
    (h : u * ((1 : Matrix Ut Ut ℂ) ⊗ₖ μ) =
      (μ ⊗ₖ (1 : Matrix Ut Ut ℂ)).submatrix id (Equiv.prodAssoc Lt Lt Ut).symm * ((1 : Matrix Lt Lt ℂ) ⊗ₖ u) *
        (u ⊗ₖ (1 : Matrix Lt Lt ℂ)).submatrix (Equiv.prodAssoc Lt Ut Lt).symm (Equiv.prodAssoc Ut Lt Lt).symm)
    (y : Ut) (p' q' r : Lt) (y₀ : Ut) :
    ∑ p, ∑ q, (∑ y₁, uᴴ (y, p') (p, y₁) * uᴴ (y₁, q') (q, y₀)) * μᴴ (p, q) r =
      ∑ r', μᴴ (p', q') r' * uᴴ (y, r') (r, y₀) := by
  have e := congrFun (congrFun h (r, y₀)) (y, (p', q'))
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and] at e
  have e' := congrArg star e
  simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul] at e'
  simp only [conjTranspose_apply, Finset.sum_mul]
  rw [e']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring
end Generic

section Partial
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
/-- A map whose Gram matrix is idempotent is a partial isometry: `u (u^* u) = u`. -/
theorem mul_gram_of_idem (u : Matrix m n ℂ) (h : (uᴴ * u) * (uᴴ * u) = uᴴ * u) : u * (uᴴ * u) = u := by
  have hv : (u * (uᴴ * u) - u)ᴴ * (u * (uᴴ * u) - u) = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
    have e1 : uᴴ * u * uᴴ * (u * (uᴴ * u)) = uᴴ * u := by
      rw [show uᴴ * u * uᴴ * (u * (uᴴ * u)) = (uᴴ * u) * (uᴴ * u) * (uᴴ * u) by simp only [Matrix.mul_assoc], h, h]
    have e2 : uᴴ * u * uᴴ * u = uᴴ * u := by rw [show uᴴ * u * uᴴ * u = (uᴴ * u) * (uᴴ * u) by
      simp only [Matrix.mul_assoc], h]
    have e3 : uᴴ * (u * (uᴴ * u)) = uᴴ * u := by rw [← Matrix.mul_assoc, h]
    rw [e1, e2, e3]; abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hv)
end Partial

section Hetero

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}
  {X X₁ X₂ : Type} [Fintype X] [DecidableEq X] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

theorem balanceWith_pass_right (rX : (F.Tup sort → ℂ) → Matrix X X ℂ) (l₁ : (F.Tup sort → ℂ) → Matrix X₁ X₁ ℂ)
    (l₂ : (F.Tup sort → ℂ) → Matrix X₂ X₂ ℂ) (g : Matrix X₂ X₁ ℂ) (hg : ∀ η, g * l₁ η = l₂ η * g) :
    balanceWith sort rX l₂ * ((1 : Matrix X X ℂ) ⊗ₖ g) = ((1 : Matrix X X ℂ) ⊗ₖ g) * balanceWith sort rX l₁ := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hg, Matrix.one_mul, Matrix.mul_one]

theorem balanceWith_pass_left (r₁ : (F.Tup sort → ℂ) → Matrix X₁ X₁ ℂ) (r₂ : (F.Tup sort → ℂ) → Matrix X₂ X₂ ℂ)
    (lX : (F.Tup sort → ℂ) → Matrix X X ℂ) (g : Matrix X₂ X₁ ℂ) (hg : ∀ η, g * r₁ η = r₂ η * g) :
    balanceWith sort r₂ lX * (g ⊗ₖ (1 : Matrix X X ℂ)) = (g ⊗ₖ (1 : Matrix X X ℂ)) * balanceWith sort r₁ lX := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hg, Matrix.one_mul, Matrix.mul_one]

/-- The adjoint of a map of bimodules is a map of bimodules. -/
theorem bimodHom_conjTranspose {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    {B₁ : BimoduleWire (F.frameMul sort) (F.frameUnit sort) L₁}
    {B₂ : BimoduleWire (F.frameMul sort) (F.frameUnit sort) L₂} {g : Matrix L₂ L₁ ℂ}
    (hg : BimodHom sort B₁ B₂ g) : BimodHom sort B₂ B₁ gᴴ := by
  intro η
  obtain ⟨θ, hθ⟩ := listLeft_star F sort η
  have l₁ : (B₁.l θ)ᴴ = B₁.l η := by rw [← B₁.l_adj η θ hθ, conjTranspose_conjTranspose]
  have l₂ : (B₂.l θ)ᴴ = B₂.l η := by rw [← B₂.l_adj η θ hθ, conjTranspose_conjTranspose]
  have r₁ : (B₁.r θ)ᴴ = B₁.r η := by rw [← B₁.r_adj η θ hθ, conjTranspose_conjTranspose]
  have r₂ : (B₂.r θ)ᴴ = B₂.r η := by rw [← B₂.r_adj η θ hθ, conjTranspose_conjTranspose]
  have kl := congrArg conjTranspose (hg θ).1
  have kr := congrArg conjTranspose (hg θ).2
  simp only [conjTranspose_mul, l₁, l₂, r₁, r₂] at kl kr
  exact ⟨kl.symm, kr.symm⟩

end Hetero

section Dom

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem kron_mul_term_left (μ : Matrix B (B × B) ℂ) (X : Matrix A A ℂ) (Yl : Matrix B B ℂ)
    (h : μ * (Yl ⊗ₖ (1 : Matrix B B ℂ)) = Yl * μ) :
    ((1 : Matrix A A ℂ) ⊗ₖ μ) *
        ((X ⊗ₖ Yl) ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc A B B).symm (Equiv.prodAssoc A B B).symm =
      (X ⊗ₖ Yl) * ((1 : Matrix A A ℂ) ⊗ₖ μ) := by
  rw [kronecker_assoc', ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h]

theorem kron_mul_term_right (u : Matrix (B × A) (A × B) ℂ) (Xr Xl : Matrix B B ℂ) (Yr : Matrix A A ℂ)
    (h : u * ((1 : Matrix A A ℂ) ⊗ₖ Xr) = ((1 : Matrix B B ℂ) ⊗ₖ Yr) * u) :
    (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ (Xr ⊗ₖ Xl)) =
      ((1 : Matrix B B ℂ) ⊗ₖ (Yr ⊗ₖ Xl)) *
        (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm := by
  rw [← kronecker_assoc' (1 : Matrix A A ℂ) Xr Xl, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, h, ← kronecker_assoc' (1 : Matrix B B ℂ) Yr Xl,
    show (((1 : Matrix B B ℂ) ⊗ₖ Yr) * u) ⊗ₖ Xl = (((1 : Matrix B B ℂ) ⊗ₖ Yr) ⊗ₖ Xl) * (u ⊗ₖ (1 : Matrix B B ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc B A B).symm _]

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}

/-- **The lifted product clause without its domain**: both sides of `u (1 ⊗ μ) = (μ ⊗ 1)(1 ⊗ u)(u ⊗ 1)` already
vanish off `Y ⊗_𝒩 P ⊗_𝒩 P`, so the clause on that domain is the clause everywhere. -/
theorem umult_of_dom (BY : BimoduleWire (F.frameMul sort) (F.frameUnit sort) A)
    (BP : BimoduleWire (F.frameMul sort) (F.frameUnit sort) B) (u : Matrix (B × A) (A × B) ℂ)
    (μ : Matrix B (B × B) ℂ) (hu1 : uᴴ * u = balanceWith sort BY.r BP.l)
    (hur : ∀ η, u * ((1 : Matrix A A ℂ) ⊗ₖ BP.r η) = ((1 : Matrix B B ℂ) ⊗ₖ BY.r η) * u)
    (hμb : μ * balanceWith sort BP.r BP.l = μ) (hμl : ∀ η, μ * (BP.l η ⊗ₖ (1 : Matrix B B ℂ)) = BP.l η * μ)
    (hm : u * ((1 : Matrix A A ℂ) ⊗ₖ μ) *
        ((balanceWith sort BY.r BP.l ⊗ₖ (1 : Matrix B B ℂ)).submatrix
            (Equiv.prodAssoc A B B).symm (Equiv.prodAssoc A B B).symm *
          ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort BP.r BP.l)) =
      (μ ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc B B A).symm * ((1 : Matrix B B ℂ) ⊗ₖ u) *
        (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm *
        ((balanceWith sort BY.r BP.l ⊗ₖ (1 : Matrix B B ℂ)).submatrix
            (Equiv.prodAssoc A B B).symm (Equiv.prodAssoc A B B).symm *
          ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort BP.r BP.l))) :
    u * ((1 : Matrix A A ℂ) ⊗ₖ μ) =
      (μ ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc B B A).symm * ((1 : Matrix B B ℂ) ⊗ₖ u) *
        (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm := by
  have hP1 : u * balanceWith sort BY.r BP.l = u := by
    rw [← hu1]
    refine mul_gram_of_idem u ?_
    rw [hu1]
    exact balanceWith_idem BY.isRightActionOf BP.isLeftActionOf
  have hD1 : ((1 : Matrix A A ℂ) ⊗ₖ μ) * (balanceWith sort BY.r BP.l ⊗ₖ (1 : Matrix B B ℂ)).submatrix
      (Equiv.prodAssoc A B B).symm (Equiv.prodAssoc A B B).symm =
      balanceWith sort BY.r BP.l * ((1 : Matrix A A ℂ) ⊗ₖ μ) := by
    unfold balanceWith
    rw [sum_smul_kronecker_left, submatrix_sum_smul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, kron_mul_term_left μ _ _ (hμl _)]
  have hD2 : ((1 : Matrix A A ℂ) ⊗ₖ μ) * ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort BP.r BP.l) =
      (1 : Matrix A A ℂ) ⊗ₖ μ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hμb]
  have hE1 : (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm *
      (balanceWith sort BY.r BP.l ⊗ₖ (1 : Matrix B B ℂ)).submatrix
        (Equiv.prodAssoc A B B).symm (Equiv.prodAssoc A B B).symm =
      (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hP1]
  have hE2 : (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm *
      ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort BP.r BP.l) =
      ((1 : Matrix B B ℂ) ⊗ₖ balanceWith sort BY.r BP.l) *
        (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm := by
    unfold balanceWith
    rw [sum_smul_kronecker_right, sum_smul_kronecker_right, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, kron_mul_term_right u _ _ _ (hur _)]
  have hE3 : ((1 : Matrix B B ℂ) ⊗ₖ u) * ((1 : Matrix B B ℂ) ⊗ₖ balanceWith sort BY.r BP.l) =
      (1 : Matrix B B ℂ) ⊗ₖ u := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP1]
  have hL : u * ((1 : Matrix A A ℂ) ⊗ₖ μ) *
      ((balanceWith sort BY.r BP.l ⊗ₖ (1 : Matrix B B ℂ)).submatrix
          (Equiv.prodAssoc A B B).symm (Equiv.prodAssoc A B B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort BP.r BP.l)) = u * ((1 : Matrix A A ℂ) ⊗ₖ μ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix A A ℂ) ⊗ₖ μ), hD1, Matrix.mul_assoc, hD2,
      ← Matrix.mul_assoc, hP1]
  have hR : (μ ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc B B A).symm * ((1 : Matrix B B ℂ) ⊗ₖ u) *
        (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm *
        ((balanceWith sort BY.r BP.l ⊗ₖ (1 : Matrix B B ℂ)).submatrix
            (Equiv.prodAssoc A B B).symm (Equiv.prodAssoc A B B).symm *
          ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort BP.r BP.l)) =
      (μ ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc B B A).symm * ((1 : Matrix B B ℂ) ⊗ₖ u) *
        (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm := by
    rw [Matrix.mul_assoc _ ((u ⊗ₖ (1 : Matrix B B ℂ)).submatrix _ _), ← Matrix.mul_assoc
      ((u ⊗ₖ (1 : Matrix B B ℂ)).submatrix _ _), hE1, hE2, ← Matrix.mul_assoc, Matrix.mul_assoc _ ((1 : Matrix B B ℂ) ⊗ₖ u),
      hE3]
  rw [← hL, hm, hR]

end Dom

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo Xo2 : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo2] [DecidableEq Xo2]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX2 : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo2)
    (Xo2 × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

theorem lift_phi_partial_of (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ = Y.Λ.φ := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  rw [Matrix.mul_assoc]
  refine mul_gram_of_idem _ ?_
  rw [Y.Λ.φ_source, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact congrArg _ (hl _).1

theorem lift_psi_partial_of (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    Y.Λ.ψ * Y.Λ.ψᴴ * Y.Λ.ψ = Y.Λ.ψ := by
  obtain ⟨-, hr, -⟩ := isPlace_facts hpc
  have k := mul_gram_of_idem Y.Λ.ψᴴ (by
    rw [conjTranspose_conjTranspose, Y.Λ.ψ_range, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact congrArg (· ⊗ₖ (1 : Matrix Xo Xo ℂ)) (hr _ _).1)
  have k' := congrArg conjTranspose k
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at k'
  rw [Matrix.mul_assoc] at k' ⊢
  exact k'

theorem kron_one_comm' {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A']
    [DecidableEq A'] [Fintype B'] [DecidableEq B'] (f : Matrix A' A ℂ) (g : Matrix B' B ℂ) :
    f ⊗ₖ (1 : Matrix B' B' ℂ) * ((1 : Matrix A A ℂ) ⊗ₖ g) = (1 : Matrix A' A' ℂ) ⊗ₖ g * (f ⊗ₖ (1 : Matrix B B ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- **Lifting respects adjoints** (L2): the adjoint of a lift of `f` is a lift of `f^*`. -/
theorem isLiftOf_conjTranspose (hpc : IsPlace M sort pc) {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo2 cX2} {f : Matrix Xo2 Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : IsLiftOf Y Y' f fl) : IsLiftOf Y' Y fᴴ flᴴ := by
  obtain ⟨hb, hc1, hc2⟩ := h
  have hbA := bimodHom_conjTranspose hb
  have hφP : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) = Y.Λ.φ := by
    rw [← Y.Λ.φ_source, ← Matrix.mul_assoc, lift_phi_partial_of hpc Y]
  have hQψ : (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Xo2 Xo2 ℂ)) * Y'.Λ.ψ = Y'.Λ.ψ := by
    rw [← Y'.Λ.ψ_range, lift_psi_partial_of hpc Y']
  have hc1A : (fᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * Y'.Λ.φᴴ = Y.Λ.φᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ flᴴ) := by
    have k := congrArg conjTranspose hc1
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using k
  have hc2A : (flᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Y'.Λ.ψᴴ = Y.Λ.ψᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ fᴴ) := by
    have k := congrArg conjTranspose hc2
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using k
  refine ⟨hbA, ?_, ?_⟩
  · conv_lhs => rw [← hφP, Matrix.mul_assoc, ← kron_one_comm', ← Y'.Λ.φ_source, ← Matrix.mul_assoc (fᴴ ⊗ₖ _), hc1A,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Y.Λ.φ_range, Matrix.mul_assoc (legMs (q := q) sort pc ⊗ₖ _),
      balanceWith_pass_right _ _ _ _ (fun η => (hbA η).1), ← Matrix.mul_assoc, kron_one_comm',
      Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ flᴴ), ← Y'.Λ.φ_range, Matrix.mul_assoc, lift_phi_partial_of hpc Y']
  · symm
    conv_lhs => rw [← hQψ, ← Matrix.mul_assoc, ← kron_one_comm', ← Y.Λ.ψ_range, Matrix.mul_assoc Y.Λ.ψ Y.Λ.ψᴴ,
      ← hc2A, ← Matrix.mul_assoc, Matrix.mul_assoc (Y.Λ.ψ * _), Y'.Λ.ψ_source, Matrix.mul_assoc Y.Λ.ψ,
      ← Matrix.mul_assoc (flᴴ ⊗ₖ _),
      ← balanceWith_pass_left _ _ _ _ (fun η => (hbA η).2), Matrix.mul_assoc (balanceWith _ _ _),
      kron_one_comm', ← Matrix.mul_assoc (balanceWith _ _ _), ← Y.Λ.ψ_source, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, lift_psi_partial_of hpc Y]

/-- **`φ` respects the coproduct**: for the lift `P₂` of the juxtaposition of a wire with itself (by `j`, read
through `U`) and the lift `μ^♮` of a map `f` from it, `(1 ⊗ U μ^{♮*}) φ = (φ ⊗ 1)(1 ⊗ φ)(j f^* ⊗ 1)`. -/
theorem phi_coproduct (hpc : IsPlace M sort pc) (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (P2 : PlaceLift (M := M) (sort := sort) (pc := pc) Xo2 cX2) (j : Matrix (Xo × Xo) Xo2 ℂ)
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (f : Matrix Xo Xo2 ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (hprod : IsProductLift Pw Pw P2 j U) (hμ : IsLiftOf P2 Pw f μl) (hj : jᴴ * j = 1) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ (U * μlᴴ)) * Pw.Λ.φ =
      (Pw.Λ.φ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pw.Λ.φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((j * fᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  obtain ⟨-, hA1, -⟩ := isLiftOf_conjTranspose hpc hμ
  have hP := hprod.2.2.2.2.2.1
  rw [show (1 : Matrix Gm Gm ℂ) ⊗ₖ (U * μlᴴ) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ U) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ μlᴴ) by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc, ← hA1, ← hP,
    show (j * fᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ) = (j ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (fᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul, hj, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_mul]

/-- **`ψ` respects the coproduct**: `(1 ⊗ j f^*) ψ = (ψ ⊗ 1)(1 ⊗ ψ)(U μ^{♮*} ⊗ 1)`. -/
theorem psi_coproduct (hpc : IsPlace M sort pc) (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (P2 : PlaceLift (M := M) (sort := sort) (pc := pc) Xo2 cX2) (j : Matrix (Xo × Xo) Xo2 ℂ)
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (f : Matrix Xo Xo2 ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (hprod : IsProductLift Pw Pw P2 j U) (hμ : IsLiftOf P2 Pw f μl) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (j * fᴴ)) * Pw.Λ.ψ =
      (Pw.Λ.ψ ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ Pw.Λ.ψ).submatrix id (Equiv.prodAssoc _ _ _) *
        ((U * μlᴴ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
  obtain ⟨-, -, hA2⟩ := isLiftOf_conjTranspose hpc hμ
  have hP := hprod.2.2.2.2.2.2
  rw [show (1 : Matrix Gh Gh ℂ) ⊗ₖ (j * fᴴ) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ j) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ fᴴ) by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc, ← hA2, ← Matrix.mul_assoc, hP,
    show (U * μlᴴ) ⊗ₖ (1 : Matrix Gh Gh ℂ) = (U ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (μlᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]

/-- The adjoint of an identification that carries the left action carries it back. -/
theorem adjoint_carries_left_prod {L B : Type} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (BP : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) B)
    (B2 : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L)
    (U : Matrix (B × B) L ℂ) (hU : ∀ η, U * B2.l η = (BP.l η ⊗ₖ (1 : Matrix B B ℂ)) * U) (θ : G → ℂ) :
    Uᴴ * (BP.l θ ⊗ₖ (1 : Matrix B B ℂ)) = B2.l θ * Uᴴ := by
  obtain ⟨η, hη⟩ := listLeft_star (shoreFamily M) sort θ
  have h' : (listLeft (shoreFamily M) sort η)ᴴ = listLeft (shoreFamily M) sort θ := by
    have := congrArg conjTranspose hη
    rw [conjTranspose_conjTranspose] at this
    exact this.symm
  have eP : (BP.l η)ᴴ = BP.l θ := BP.l_adj η θ h'
  have e2 : (B2.l η)ᴴ = B2.l θ := B2.l_adj η θ h'
  have k := congrArg conjTranspose (hU η)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, eP, e2] at k
  exact k.symm

end Shore

section Second

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
  {X' : GradeZeroRange M d sort pc' FP'}

/-- **The raw second way is a passage on the range of `Π_Z`** (Lemma 15.48, the second way of passing one
wire): by (15.umult) the padding of `u_{Y,P}^*` respects the coproduct of the letter, and it is a partial isometry
from `D ⊗ Π_Z` onto `Π_Z ⊗ D` (Lemma 13.4). -/
theorem secondPassRaw_onRange (hpc : IsPlace M sort pc) (Y : Lifted X') (b : Bool)
    (Pw : LiftedString (FP := FP) [(b, false)]) (P2 : LiftedString (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (ul : Matrix Pw.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (hsingle : liftCross_single_statement Y b Pw P2 U μl ul ρP νP)
    (hreal : IsUnitRealisation Pw (fun _ => 1) 1 ρP νP)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U)
    (hμ : IsLiftOf P2 Pw (strMul d b) μl) (hul : IsLiftedVector Pw (fun _ => 1) ul) :
    PassageOnRange (zOp M sort pc Y.Λ.bim) (secondPassRaw Pw.Λ (liftCross Y Pw 1 ρP νP)) := by
  haveI : Nonempty (stringWire d [(b, false)]) := ⟨((FineCodeData.nonempty d b).some, ())⟩
  obtain ⟨hu1, hu2, hact, hmult, -, -⟩ := hsingle hreal hprod hμ hul
  set u := liftCross Y Pw 1 ρP νP with hu
  have hulft : ∀ η, u * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) =
      (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * u := fun η => (hact η).1
  have hur : ∀ η, u * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Pw.Λ.bim.r η) =
      ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η) * u := fun η => (hact η).2
  have hj : (stringJuxt d [(b, false)] [(b, false)])ᴴ * stringJuxt d [(b, false)] [(b, false)] = 1 :=
    stringJuxt_adjoint_mul d _ _
  have hcopy := stringJuxt_mul_strMul_adjoint d b _ rfl
  -- the lifted product without its domain
  have hμb : μl * Uᴴ * balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l = μl * Uᴴ := by
    rw [← hprod.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hprod.1, Matrix.one_mul]
  have hμl : ∀ η, μl * Uᴴ * (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) = Pw.Λ.bim.l η * (μl * Uᴴ) := by
    intro η
    rw [Matrix.mul_assoc, adjoint_carries_left_prod (M := M) (sort := sort) Pw.Λ.bim P2.Λ.bim U hprod.2.2.1 η, ← Matrix.mul_assoc,
      (hμ.1 η).1, Matrix.mul_assoc]
  have hm := umult_of_dom Y.Λ.bim Pw.Λ.bim u (μl * Uᴴ) hu1 hur hμb hμl hmult
  have hmH : (μl * Uᴴ)ᴴ = U * μlᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  -- the three clauses entrywise
  have hφ := phi_copy_apply Pw.Λ.φ (U * μlᴴ) (by
    rw [phi_coproduct hpc Pw P2 _ U (strMul d b) μl hprod hμ hj, hcopy]; rfl)
  have hψ := psi_copy_apply Pw.Λ.ψ (U * μlᴴ) (by
    rw [← psi_coproduct hpc Pw P2 _ U (strMul d b) μl hprod hμ, hcopy]; rfl)
  have hw := w_copy_apply u (μl * Uᴴ) hm
  rw [hmH] at hw
  have hcol := padTriple_columns Pw.Λ.ψ uᴴ Pw.Λ.φ (U * μlᴴ) hφ hw (fun a c h h₀ r' => hψ a c h h₀ r')
  exact secondPassRaw_onRange_of_blocks hpc Pw.Λ Y.Λ.bim u hu1 hu2 hulft hur hcol
    (rows_of_columns _ _ (secondPassRaw_gram_kron Pw.Λ Y.Λ.bim u hu2 hur) (secondPassRaw_cogram Pw.Λ Y.Λ.bim u hu1 hulft)
      (secondPassRaw_fix_left hpc Pw.Λ Y.Λ.bim u hu1 hulft) hcol)

/-- **The second way is a passage on `Z`** (Lemma 15.48): `c^Z_D`, the padding of `u_{Y,P}^*` read on the fine wire,
is a passage on the range of `Π_Z`. -/
theorem secondPassZ_onRange (hpc : IsPlace M sort pc) (Y : Lifted X') (b : Bool)
    (Pw : LiftedString (FP := FP) [(b, false)]) (P2 : LiftedString (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (ul : Matrix Pw.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (hsingle : liftCross_single_statement Y b Pw P2 U μl ul ρP νP)
    (hreal : IsUnitRealisation Pw (fun _ => 1) 1 ρP νP)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U)
    (hμ : IsLiftOf P2 Pw (strMul d b) μl) (hul : IsLiftedVector Pw (fun _ => 1) ul) :
    PassageOnRange (zOp M sort pc Y.Λ.bim) (secondPassZ Y b Pw ρP νP) :=
  (secondPass_onRange_of_raw hpc Y b Pw ρP νP
    (secondPassRaw_onRange hpc Y b Pw P2 U μl ul ρP νP hsingle hreal hprod hμ hul)).1

/-- **The second way realised in `T_Y⁺` is a passage on the range of `Q_Z`** (Lemma 15.48):
`ν_Y⁻¹ (ρ_Y⁺ ⊗ 1) c^Z_D (1 ⊗ ρ_Y⁺*)`, for every realisation `ρ_Y` of the lift of `Y`. -/
theorem secondPass_onRange (hpc : IsPlace M sort pc) (Y : Lifted X') (b : Bool)
    (Pw : LiftedString (FP := FP) [(b, false)]) (P2 : LiftedString (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (ul : Matrix Pw.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (hsingle : liftCross_single_statement Y b Pw P2 U μl ul ρP νP)
    (hreal : IsUnitRealisation Pw (fun _ => 1) 1 ρP νP)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U)
    (hμ : IsLiftOf P2 Pw (strMul d b) μl) (hul : IsLiftedVector Pw (fun _ => 1) ul)
    (n : ℕ) (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (hρ : IsRealisation Y n ρ ν) :
    PassageOnRange (zRange M sort pc Y.Λ.bim (realPow n) ρ ν) (secondPass Y n ρ ν b Pw ρP νP) :=
  (secondPass_onRange_of_raw hpc Y b Pw ρP νP
    (secondPassRaw_onRange hpc Y b Pw P2 U μl ul ρP νP hsingle hreal hprod hμ hul)).2 n ρ ν hρ

end Second

end SymPlGH.Paper.Section15Steps
