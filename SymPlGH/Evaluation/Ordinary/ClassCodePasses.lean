module

public import SymPlGH.Evaluation.Ordinary.ClassWordCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The maps the code passes

See Section 17. On the code alphabet with the
cabled four-cycle, say that the code passes a matrix `g : X → Y` when
`c_(C, Y) (P_K ⊗ 1) (1 ⊗ g) = (g ⊗ 1) c_(C, X) (P_K ⊗ 1)` for the code pair `C` (`CodePasses`,
written in coordinates; `codePasses_iff` gives the matrix form). The maps the code passes are
closed under composition (`CodePasses.comp`), contain every generated map of the code alphabet
(`codePasses_of_natural`), every state of a word whose passage blocks lie in the code
(`codePasses_state`), and are closed under tensoring with an identity on the right
(`CodePasses.tensor_right`, cabling in the second variable) and on the left
(`CodePasses.tensor_left`, which uses that the passage of the code past a word stays in the code).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- Rotation of a triple sum. -/
theorem sum_rot3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc _ = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The coordinates of a word on the code alphabet. -/
abbrev cI (X : Word Unit) : Type := Index (codeAlphabet D PK).dim X

/-- The crossing of the code pair past a word, as a function of coordinates. -/
def cpair (Y : Word Unit) : cI D PK Y × (Fin n × Fin n) → (Fin n × Fin n) × cI D PK Y → ℂ :=
  fun a b => crossing (codeAlphabet D PK) (codeCross D PK) pair Y a b

/-- Entrywise formula for the code-pair passage through a tensor word as the passages through the
    two words contracted along the middle pair. -/
theorem cpair_tensor (Y W : Word Unit) (y : cI D PK Y) (w : cI D PK W) (x' k : (Fin n × Fin n))
    (y₀ : cI D PK Y) (w₀ : cI D PK W) :
    cpair D PK (.tensor Y W) ((y, w), x') (k, (y₀, w₀)) =
      ∑ x'' : (Fin n × Fin n), cpair D PK Y (y, x'') (k, y₀) * cpair D PK W (w, x') (x'', w₀) :=
  crossing_tensor_right _ _ Y W pair y w x' k y₀ w₀


/-- **The code passes `g`**: `c_(C, Y) (P_K ⊗ 1) (1 ⊗ g) = (g ⊗ 1) c_(C, X) (P_K ⊗ 1)`, in
coordinates. -/
def CodePasses {X Y : Word Unit} (g : Matrix (cI D PK Y) (cI D PK X) ℂ) : Prop :=
  ∀ (y : (cI D PK Y)) (x' q : (Fin n × Fin n)) (x₀ : (cI D PK X)),
    ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y), cpair D PK Y (y, x') (k, y₀) * PK k q * g y₀ x₀ =
      ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n), cpair D PK X (x₁, x') (k, x₀) * PK k q

/-- The crossing of the code pair past a word, as a matrix on the pair coordinates. -/
def cpairM (Y : Word Unit) : Matrix (cI D PK Y × (Fin n × Fin n)) ((Fin n × Fin n) × cI D PK Y) ℂ :=
  Matrix.of (cpair D PK Y)

/-- The matrix form of `CodePasses`. -/
theorem codePasses_iff {X Y : Word Unit} (g : Matrix (cI D PK Y) (cI D PK X) ℂ) :
    CodePasses D PK g ↔
      cpairM D PK Y * (PK ⊗ₖ (1 : Matrix (cI D PK Y) (cI D PK Y) ℂ)) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ g) =
        (g ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          (cpairM D PK X * (PK ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ))) := by
  have lhs : ∀ (y : cI D PK Y) (x' q : Fin n × Fin n) (x₀ : cI D PK X),
      (cpairM D PK Y * (PK ⊗ₖ (1 : Matrix (cI D PK Y) (cI D PK Y) ℂ)) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ g)) (y, x') (q, x₀) =
      ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Y, cpair D PK Y (y, x') (k, y₀) * PK k q * g y₀ x₀ := by
    intro y x' q x₀
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, cpairM, Matrix.of_apply, mul_assoc]
  have inner : ∀ (x₁ : cI D PK X) (x'' q : Fin n × Fin n) (x₀ : cI D PK X),
      (cpairM D PK X * (PK ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ))) (x₁, x'') (q, x₀) =
      ∑ k : Fin n × Fin n, cpair D PK X (x₁, x'') (k, x₀) * PK k q := by
    intro x₁ x'' q x₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, cpairM, Matrix.of_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have rhs : ∀ (y : cI D PK Y) (x' q : Fin n × Fin n) (x₀ : cI D PK X),
      ((g ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          (cpairM D PK X * (PK ⊗ₖ (1 : Matrix (cI D PK X) (cI D PK X) ℂ)))) (y, x') (q, x₀) =
      ∑ x₁ : cI D PK X, g y x₁ * ∑ k : Fin n × Fin n, cpair D PK X (x₁, x') (k, x₀) * PK k q := by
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

variable {D PK}

/-- The maps the code passes are closed under composition. -/
theorem CodePasses.comp {X Y Z : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    {h : Matrix (cI D PK Z) (cI D PK Y) ℂ} (hg : CodePasses D PK g) (hh : CodePasses D PK h) :
    CodePasses D PK (h * g) := by
  rw [codePasses_iff] at *
  rw [← Matrix.mul_one ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)), Matrix.mul_kronecker_mul,
    ← Matrix.mul_assoc, hh, Matrix.mul_assoc, hg, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

/-- **The code passes every map for which the crossing of the pair is natural**, in particular
every generated map of the code alphabet. -/
theorem codePasses_of_natural {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (hg : NaturalRight (codeAlphabet D PK) (codeCross D PK) pair g) : CodePasses D PK g := by
  intro y x' q x₀
  have e : ∀ k : (Fin n × Fin n), ∑ x₁ : cI D PK X, g y x₁ * cpair D PK X (x₁, x') (k, x₀) =
      ∑ z' : cI D PK Y, cpair D PK Y (y, x') (k, z') * g z' x₀ := fun k => hg y x' k x₀
  calc ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y), cpair D PK Y (y, x') (k, y₀) * PK k q * g y₀ x₀
      = ∑ k : (Fin n × Fin n), (∑ y₀ : (cI D PK Y), cpair D PK Y (y, x') (k, y₀) * g y₀ x₀) * PK k q := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y₀ _ => by ring
    _ = ∑ k : (Fin n × Fin n), (∑ x₁ : (cI D PK X), g y x₁ * cpair D PK X (x₁, x') (k, x₀)) * PK k q := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [e k]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The maps the code passes are closed under `g ↦ g ⊗ 1`** (cabling in the second variable). -/
theorem CodePasses.tensor_right {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (hg : CodePasses D PK g) (W : Word Unit) :
    CodePasses D PK (X := .tensor X W) (Y := .tensor Y W) (g ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ)) := by
  rintro ⟨y, w⟩ x' q ⟨x₀, w₀⟩
  show ∑ k : (Fin n × Fin n), ∑ p : cI D PK Y × cI D PK W, cpair D PK (.tensor Y W) ((y, w), x') (k, p) *
      PK k q * (g ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ)) p (x₀, w₀) =
    ∑ p : cI D PK X × cI D PK W, (g ⊗ₖ (1 : Matrix (cI D PK W) (cI D PK W) ℂ)) (y, w) p *
      ∑ k : (Fin n × Fin n), cpair D PK (.tensor X W) (p, x') (k, (x₀, w₀)) * PK k q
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
      cpair D PK Y (y, x'') (k, y₀) * PK k q * g y₀ x₀ =
      ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n), cpair D PK X (x₁, x'') (k, x₀) * PK k q :=
    fun x'' => hg y x'' q x₀
  calc ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
        (∑ x'', cpair D PK Y (y, x'') (k, y₀) * cpair D PK W (w, x') (x'', w₀)) *
          PK k q * g y₀ x₀
      = ∑ x'' : (Fin n × Fin n), (∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
          cpair D PK Y (y, x'') (k, y₀) * PK k q * g y₀ x₀) *
            cpair D PK W (w, x') (x'', w₀) := by
        simp only [Finset.sum_mul]
        rw [sum_rot3]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        ring
    _ = ∑ x'' : (Fin n × Fin n), (∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n),
          cpair D PK X (x₁, x'') (k, x₀) * PK k q) * cpair D PK W (w, x') (x'', w₀) := by
        simp only [step]
    _ = ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n),
          (∑ x'', cpair D PK X (x₁, x'') (k, x₀) * cpair D PK W (w, x') (x'', w₀)) *
            PK k q := by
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
theorem CodePasses.tensor_left {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (hg : CodePasses D PK g) (W : Word Unit) (idem : PK * PK = PK)
    (natPK : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) PK W) :
    CodePasses D PK (X := .tensor W X) (Y := .tensor W Y) ((1 : Matrix (cI D PK W) (cI D PK W) ℂ) ⊗ₖ g) := by
  rintro ⟨w, y⟩ x' q ⟨w₀, x₀⟩
  show ∑ k : (Fin n × Fin n), ∑ p : cI D PK W × cI D PK Y, cpair D PK (.tensor W Y) ((w, y), x') (k, p) *
      PK k q * ((1 : Matrix (cI D PK W) (cI D PK W) ℂ) ⊗ₖ g) p (w₀, x₀) =
    ∑ p : cI D PK W × cI D PK X, ((1 : Matrix (cI D PK W) (cI D PK W) ℂ) ⊗ₖ g) (w, y) p *
      ∑ k : (Fin n × Fin n), cpair D PK (.tensor W X) (p, x') (k, (w₀, x₀)) * PK k q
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
  -- the vector `v(x'') = Σ_k c_W((w, x''), (k, w₀)) P_K(k, q)` lies in the code
  obtain ⟨v, hvdef⟩ : ∃ v : (Fin n × Fin n) → ℂ,
      ∀ x'', v x'' = ∑ k : (Fin n × Fin n), cpair D PK W (w, x'') (k, w₀) * PK k q := ⟨_, fun _ => rfl⟩
  have hv : ∀ x'', v x'' = ∑ x : (Fin n × Fin n), PK x'' x * cpair D PK W (w, x) (q, w₀) :=
    fun x'' => (hvdef x'').trans (natPK w x'' q w₀)
  have vK : ∀ x'', ∑ m : (Fin n × Fin n), PK x'' m * v m = v x'' := by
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
      cpair D PK Y (y, x') (x'', y₀) * PK x'' m * g y₀ x₀ =
      ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n), cpair D PK X (x₁, x') (k, x₀) * PK k m :=
    fun m => hg y x' m x₀
  calc ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
        (∑ x'', cpair D PK W (w, x'') (k, w₀) * cpair D PK Y (y, x') (x'', y₀)) *
          PK k q * g y₀ x₀
      = ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y), ∑ x'' : (Fin n × Fin n),
          cpair D PK W (w, x'') (k, w₀) * cpair D PK Y (y, x') (x'', y₀) * PK k q * g y₀ x₀ := by
        simp only [Finset.sum_mul]
    _ = ∑ x'' : (Fin n × Fin n), ∑ k : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
          cpair D PK W (w, x'') (k, w₀) * cpair D PK Y (y, x') (x'', y₀) * PK k q * g y₀ x₀ :=
        sum_rot3 _
    _ = ∑ x'' : (Fin n × Fin n), (∑ k : (Fin n × Fin n), cpair D PK W (w, x'') (k, w₀) * PK k q) *
          ∑ y₀ : (cI D PK Y), cpair D PK Y (y, x') (x'', y₀) * g y₀ x₀ := by
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        ring
    _ = ∑ x'' : (Fin n × Fin n), (∑ m : (Fin n × Fin n), PK x'' m * v m) *
          ∑ y₀ : (cI D PK Y), cpair D PK Y (y, x') (x'', y₀) * g y₀ x₀ := by
        simp only [vK]
        simp only [hvdef]
    _ = ∑ x'' : (Fin n × Fin n), ∑ m : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
          PK x'' m * v m * (cpair D PK Y (y, x') (x'', y₀) * g y₀ x₀) := by
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_mul_sum]
    _ = ∑ m : (Fin n × Fin n), ∑ x'' : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
          PK x'' m * v m * (cpair D PK Y (y, x') (x'', y₀) * g y₀ x₀) := Finset.sum_comm
    _ = ∑ m : (Fin n × Fin n), v m * ∑ x'' : (Fin n × Fin n), ∑ y₀ : (cI D PK Y),
          cpair D PK Y (y, x') (x'', y₀) * PK x'' m * g y₀ x₀ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        ring
    _ = ∑ m : (Fin n × Fin n), v m * ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n),
          cpair D PK X (x₁, x') (k, x₀) * PK k m := by
        simp only [step]
    _ = ∑ m : (Fin n × Fin n), ∑ x₁ : (cI D PK X), ∑ k : (Fin n × Fin n),
          v m * (g y x₁ * (cpair D PK X (x₁, x') (k, x₀) * PK k m)) := by
        simp only [Finset.mul_sum]
    _ = ∑ x₁ : (cI D PK X), ∑ k : (Fin n × Fin n), ∑ m : (Fin n × Fin n),
          v m * (g y x₁ * (cpair D PK X (x₁, x') (k, x₀) * PK k m)) :=
        (sum_rot3 _).trans (sum_rot3 _)
    _ = ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n), cpair D PK X (x₁, x') (k, x₀) *
          ∑ m : (Fin n × Fin n), PK k m * v m := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ = ∑ x₁ : (cI D PK X), g y x₁ * ∑ k : (Fin n × Fin n), cpair D PK X (x₁, x') (k, x₀) *
          ∑ k' : (Fin n × Fin n), cpair D PK W (w, k) (k', w₀) * PK k' q := by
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

section State

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- **The code passes a state of a word whose passage blocks lie in the code** (Lemma 17.7). -/
theorem codePasses_state (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {Z : Word Unit}
    (σ : cI D (codePK C) Z → ℂ)
    (hW : ∀ z, cableBlock (wordCable D (codePK C) Z) σ z ∈ C.code) :
    CodePasses D (codePK C) (X := .empty) (Y := Z)
      (Matrix.of fun z (_ : cI D (codePK C) .empty) => σ z) := by
  intro z x' q u
  obtain ⟨x₁', x₂'⟩ := x'
  have hl := cable_passes_vec (wordCable_laws D (codePK C) Z) C transpose hW
    (codePK_column_mem C q) z x₁' x₂'
  have e0 : ∀ (x₁ : cI D (codePK C) .empty) (k : Fin n × Fin n),
      cpair D (codePK C) .empty (x₁, (x₁', x₂')) (k, u) = if (x₁', x₂') = k then 1 else 0 :=
    fun x₁ k => crossing_right_empty_apply _ _ pair x₁ (x₁', x₂') k u
  simp only [e0, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  refine Eq.trans ?_ hl
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  rfl

end State

end SymPlGH.Evaluation.Ordinary
