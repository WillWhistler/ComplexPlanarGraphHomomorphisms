module

public import SymPlGH.Evaluation.Ordinary.ProbePasses

/-!
# The calculus of the maps passed by a projection

See Lemma 17.9. For a projection `E` on the pair (the code
projection `P_K` or the aggregate probe `P_zero`) the maps passed by `E` (`ProjPasses`) are closed
under composition (`ProjPasses.comp`), under `g ↦ g ⊗ 1` (`ProjPasses.tensor_right`), and, when the
passage of the pair past the identity word is natural for `E` and `E` is idempotent, under
`g ↦ 1 ⊗ g` (`ProjPasses.tensor_left`); so under the tensor product (`ProjPasses.kron`). They contain
the identities (`projPasses_one`). The proofs are those of `ClassCodePasses` with `E` in place of
the code projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
  {E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- The matrix form of `ProjPasses`. -/
theorem projPasses_iff {X Y : Word Unit} (g : Matrix (cI D PK Y) (cI D PK X) ℂ) :
    ProjPasses D PK E g ↔
      cpairM D PK Y * (E ⊗ₖ (1 : Matrix (cI D PK Y) (cI D PK Y) ℂ)) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ g) =
        (g ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          (cpairM D PK X * (E ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ))) := by
  have lhs : ∀ (y : cI D PK Y) (x' q : Fin n × Fin n) (x₀ : cI D PK X),
      (cpairM D PK Y * (E ⊗ₖ (1 : Matrix (cI D PK Y) (cI D PK Y) ℂ)) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ g)) (y, x') (q, x₀) =
      ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Y, cpair D PK Y (y, x') (k, y₀) * E k q * g y₀ x₀ := by
    intro y x' q x₀
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, cpairM, Matrix.of_apply, mul_assoc]
  have inner : ∀ (x₁ : cI D PK X) (x'' q : Fin n × Fin n) (x₀ : cI D PK X),
      (cpairM D PK X * (E ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ))) (x₁, x'') (q, x₀) =
      ∑ k : Fin n × Fin n, cpair D PK X (x₁, x'') (k, x₀) * E k q := by
    intro x₁ x'' q x₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, cpairM, Matrix.of_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have rhs : ∀ (y : cI D PK Y) (x' q : Fin n × Fin n) (x₀ : cI D PK X),
      ((g ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          (cpairM D PK X * (E ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ)))) (y, x') (q, x₀) =
      ∑ x₁ : cI D PK X, g y x₁ * ∑ k : Fin n × Fin n, cpair D PK X (x₁, x') (k, x₀) * E k q := by
    intro y x' q x₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, inner]
  constructor
  · intro h
    ext ⟨y, x'⟩ ⟨q, x₀⟩
    rw [lhs, rhs, h]
  · intro h y x' q x₀
    have := congrFun (congrFun h (y, x')) (q, x₀)
    rwa [lhs, rhs] at this


/-- The maps the code passes are closed under composition. -/
theorem ProjPasses.comp {X Y Z : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    {h : Matrix (cI D PK Z) (cI D PK Y) ℂ} (hg : ProjPasses D PK E g) (hh : ProjPasses D PK E h) :
    ProjPasses D PK E (h * g) := by
  rw [projPasses_iff] at *
  rw [← Matrix.mul_one ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)), Matrix.mul_kronecker_mul,
    ← Matrix.mul_assoc, hh, Matrix.mul_assoc, hg, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

/-- **The maps the code passes are closed under `g ↦ g ⊗ 1`** (cabling in the second variable). -/
theorem ProjPasses.tensor_right {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (hg : ProjPasses D PK E g) (W : Word Unit) :
    ProjPasses D PK E (X := .tensor X W) (Y := .tensor Y W) (g ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ)) := by
  rintro ⟨y, w⟩ x' q ⟨x₀, w₀⟩
  show ∑ k : (Fin n × Fin n), ∑ p : cI D PK Y × cI D PK W, cpair D PK (.tensor Y W) ((y, w), x') (k, p) *
      E k q * (g ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ)) p (x₀, w₀) =
    ∑ p : cI D PK X × cI D PK W, (g ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ)) (y, w) p *
      ∑ k : (Fin n × Fin n), cpair D PK (.tensor X W) (p, x') (k, (x₀, w₀)) * E k q
  simp only [Fintype.sum_prod_type (α₁ := cI D PK Y) (α₂ := cI D PK W),
    Fintype.sum_prod_type (α₁ := cI D PK X) (α₂ := cI D PK W), Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hh : ∀ (k : (Fin n × Fin n)) (a : cI D PK Y),
      cpair D PK (.tensor Y W) ((y, w), x') (k, (a, w₀)) =
        ∑ x'' : (Fin n × Fin n), cpair D PK Y (y, x'') (k, a) * cpair D PK W (w, x') (x'', w₀) :=
    fun k a => cpair_tensor D PK Y W y w x' k a w₀
  have hh₂ : ∀ (x₁ : cI D PK X) (k : (Fin n × Fin n)),
      cpair D PK (.tensor X W) ((x₁, w), x') (k, (x₀, w₀)) =
        ∑ x'' : (Fin n × Fin n), cpair D PK X (x₁, x'') (k, x₀) * cpair D PK W (w, x') (x'', w₀) :=
    fun x₁ k => cpair_tensor D PK X W x₁ w x' k x₀ w₀
  simp only [hh, hh₂]
  -- the passage of `X` resp. `Y` followed by the passage of `W`
  have step : ∀ x'' : (Fin n × Fin n), ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
      cpair D PK Y (y, x'') (k, y₀) * E k q * g y₀ x₀ =
      ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n), cpair D PK X (x₁, x'') (k, x₀) * E k q :=
    fun x'' => hg y x'' q x₀
  calc ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
        (∑ x'', cpair D PK Y (y, x'') (k, y₀) * cpair D PK W (w, x') (x'', w₀)) *
          E k q * g y₀ x₀
      = ∑ x'' : (Fin n × Fin n), (∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
          cpair D PK Y (y, x'') (k, y₀) * E k q * g y₀ x₀) *
            cpair D PK W (w, x') (x'', w₀) := by
        simp only [Finset.sum_mul]
        rw [sum_rot3]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        ring
    _ = ∑ x'' : (Fin n × Fin n), (∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n),
          cpair D PK X (x₁, x'') (k, x₀) * E k q) * cpair D PK W (w, x') (x'', w₀) := by
        simp only [step]
    _ = ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n),
          (∑ x'', cpair D PK X (x₁, x'') (k, x₀) * cpair D PK W (w, x') (x'', w₀)) *
            E k q := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun x'' _ => ?_
        ring

/-- **The maps the code passes are closed under `g ↦ 1 ⊗ g`**, when the passage of the code past
the identity word stays in the code (the naturality of the passage for `P_K`) and `P_K` is
idempotent. -/
theorem ProjPasses.tensor_left {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (hg : ProjPasses D PK E g) (W : Word Unit) (idem : E * E = E)
    (natPK : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E W) :
    ProjPasses D PK E (X := .tensor W X) (Y := .tensor W Y) ((1 : Matrix (cI D PK W) (cI D PK W) ℂ) ⊗ₖ g) := by
  rintro ⟨w, y⟩ x' q ⟨w₀, x₀⟩
  show ∑ k : (Fin n × Fin n), ∑ p : cI D PK W × cI D PK Y, cpair D PK (.tensor W Y) ((w, y), x') (k, p) *
      E k q * ((1 : Matrix (cI D PK W) (cI D PK W) ℂ) ⊗ₖ g) p (w₀, x₀) =
    ∑ p : cI D PK W × cI D PK X, ((1 : Matrix (cI D PK W) (cI D PK W) ℂ) ⊗ₖ g) (w, y) p *
      ∑ k : (Fin n × Fin n), cpair D PK (.tensor W X) (p, x') (k, (w₀, x₀)) * E k q
  simp only [Fintype.sum_prod_type (α₁ := cI D PK W) (α₂ := cI D PK Y),
    Fintype.sum_prod_type (α₁ := cI D PK W) (α₂ := cI D PK X), Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hh : ∀ (k : (Fin n × Fin n)) (a : cI D PK Y),
      cpair D PK (.tensor W Y) ((w, y), x') (k, (w₀, a)) =
        ∑ x'' : (Fin n × Fin n), cpair D PK W (w, x'') (k, w₀) * cpair D PK Y (y, x') (x'', a) :=
    fun k a => cpair_tensor D PK W Y w y x' k w₀ a
  have hh₂ : ∀ (x₁ : cI D PK X) (k : (Fin n × Fin n)),
      cpair D PK (.tensor W X) ((w, x₁), x') (k, (w₀, x₀)) =
        ∑ x'' : (Fin n × Fin n), cpair D PK W (w, x'') (k, w₀) * cpair D PK X (x₁, x') (x'', x₀) :=
    fun x₁ k => cpair_tensor D PK W X w x₁ x' k w₀ x₀
  simp only [hh, hh₂]
  -- the vector `v(x'') = Σ_k c_W((w, x''), (k, w₀)) E(k, q)` lies in the range of `E`
  obtain ⟨v, hvdef⟩ : ∃ v : (Fin n × Fin n) → ℂ,
      ∀ x'', v x'' = ∑ k : (Fin n × Fin n), cpair D PK W (w, x'') (k, w₀) * E k q := ⟨_, fun _ => rfl⟩
  have hv : ∀ x'', v x'' = ∑ x : (Fin n × Fin n), E x'' x * cpair D PK W (w, x) (q, w₀) :=
    fun x'' => (hvdef x'').trans (natPK w x'' q w₀)
  have vK : ∀ x'', ∑ m : (Fin n × Fin n), E x'' m * v m = v x'' := by
    intro x''
    simp only [hv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have := congrFun (congrFun idem x'') x
    rw [Matrix.mul_apply] at this
    exact this
  have step : ∀ m : (Fin n × Fin n), ∑ x'' : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
      cpair D PK Y (y, x') (x'', y₀) * E x'' m * g y₀ x₀ =
      ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n), cpair D PK X (x₁, x') (k, x₀) * E k m :=
    fun m => hg y x' m x₀
  calc ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
        (∑ x'', cpair D PK W (w, x'') (k, w₀) * cpair D PK Y (y, x') (x'', y₀)) *
          E k q * g y₀ x₀
      = ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y), ∑ x'' : (Fin n × Fin n),
          cpair D PK W (w, x'') (k, w₀) * cpair D PK Y (y, x') (x'', y₀) * E k q * g y₀ x₀ := by
        simp only [Finset.sum_mul]
    _ = ∑ x'' : (Fin n × Fin n), ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
          cpair D PK W (w, x'') (k, w₀) * cpair D PK Y (y, x') (x'', y₀) * E k q * g y₀ x₀ :=
        sum_rot3 _
    _ = ∑ x'' : (Fin n × Fin n), (∑ k : (Fin n × Fin n), cpair D PK W (w, x'') (k, w₀) * E k q) *
          ∑ y₀ : (cI D PK Y), cpair D PK Y (y, x') (x'', y₀) * g y₀ x₀ := by
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        ring
    _ = ∑ x'' : (Fin n × Fin n), (∑ m : (Fin n × Fin n), E x'' m * v m) *
          ∑ y₀ : (cI D PK Y), cpair D PK Y (y, x') (x'', y₀) * g y₀ x₀ := by
        simp only [vK]
        simp only [hvdef]
    _ = ∑ x'' : (Fin n × Fin n), ∑ m : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
          E x'' m * v m * (cpair D PK Y (y, x') (x'', y₀) * g y₀ x₀) := by
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_mul_sum]
    _ = ∑ m : (Fin n × Fin n), ∑ x'' : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
          E x'' m * v m * (cpair D PK Y (y, x') (x'', y₀) * g y₀ x₀) := Finset.sum_comm
    _ = ∑ m : (Fin n × Fin n), v m * ∑ x'' : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
          cpair D PK Y (y, x') (x'', y₀) * E x'' m * g y₀ x₀ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        ring
    _ = ∑ m : (Fin n × Fin n), v m * ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n),
          cpair D PK X (x₁, x') (k, x₀) * E k m := by
        simp only [step]
    _ = ∑ m : (Fin n × Fin n), ∑ x₁ : (cI D PK X), ∑ k : (Fin n × Fin n),
          v m * (g y x₁ * (cpair D PK X (x₁, x') (k, x₀) * E k m)) := by
        simp only [Finset.mul_sum]
    _ = ∑ x₁ : (cI D PK X), ∑ k : (Fin n × Fin n), ∑ m : (Fin n × Fin n),
          v m * (g y x₁ * (cpair D PK X (x₁, x') (k, x₀) * E k m)) :=
        (sum_rot3 _).trans (sum_rot3 _)
    _ = ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n), cpair D PK X (x₁, x') (k, x₀) *
          ∑ m : (Fin n × Fin n), E k m * v m := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ = ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n), cpair D PK X (x₁, x') (k, x₀) *
          ∑ k' : (Fin n × Fin n), cpair D PK W (w, k) (k', w₀) * E k' q := by
        simp only [vK]
        simp only [hvdef]
    _ = _ := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun x'' _ => ?_
        ring


/-- **The identity is passed by every projection.** -/
theorem projPasses_one (W : Word Unit) :
    ProjPasses D PK E (1 : Matrix (cI D PK W) (cI D PK W) ℂ) := by
  intro y x' q x₀
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The maps passed by a projection are closed under the tensor product.** -/
theorem ProjPasses.kron {X Y X' Y' : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    {h : Matrix (cI D PK Y') (cI D PK X') ℂ} (hg : ProjPasses D PK E g) (hh : ProjPasses D PK E h)
    (idem : E * E = E)
    (natE : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E Y) :
    ProjPasses D PK E (X := .tensor X X') (Y := .tensor Y Y') (g ⊗ₖ h) := by
  have e : (g ⊗ₖ h : Matrix (cI D PK Y × cI D PK Y') (cI D PK X × cI D PK X') ℂ) =
      ((1 : Matrix (cI D PK Y) (cI D PK Y) ℂ) ⊗ₖ h : Matrix (cI D PK Y × cI D PK Y') (cI D PK Y × cI D PK X') ℂ) *
        (g ⊗ₖ (1 : Matrix (cI D PK X') (cI D PK X') ℂ) :
          Matrix (cI D PK Y × cI D PK X') (cI D PK X × cI D PK X') ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e]
  exact (hg.tensor_right X').comp (hh.tensor_left Y idem natE)

end SymPlGH.Evaluation.Ordinary
