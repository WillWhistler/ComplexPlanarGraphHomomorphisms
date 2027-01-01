module

public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Paper.Section15StepsLiftsBalance
public import SymPlGH.Paper.Section15StepsListStar

/-!
# Section 15.11, group D8: the algebra of the passage of one lift through another (Lemma 15.47)

The passage `c_{X,Y} = ν⁻¹ (ρ^* ⊗ 1) R (1 ⊗ ρ)` of a lift through another is the passage `R` of the first
lift through the string of the second, compressed by the realisation `ρ` of the second. This file proves
its laws from those of `R` and `ρ`:

* `realisation_adjoint_comm`: an isometry up to `ν` that intertwines two families of maps, the first
  closed under adjoints, has its range projection commuting with the first family, and its adjoint
  intertwines them too.
* `balanceWith_compress_right`, `balanceWith_compress_left`, `balanceWith_intertwine_right`: products
  over the list algebra compressed or carried by such a map.
* `mul_balance_of_gram`: a map `R` with `R^* R = B`, `B` idempotent, satisfies `R B = R`.
* `cross_laws`: `c^* c` and `c c^*` are the two balancing projections, `c` commutes with the two
  actions, and `R (1 ⊗ ρ) B = (ρ ⊗ 1) c` (Lemma 15.47, first part, the algebra).
* `liftCross_laws`: the same for the lifts of the shores, from (L4) and a realisation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Core

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {L₁ L₂ S : Type} [Fintype L₁] [DecidableEq L₁]
  [Fintype L₂] [DecidableEq L₂] [Fintype S] [DecidableEq S]

theorem smul_eq_self_of {X : Type} [AddCommMonoid X] [Module ℂ X] (a : ℂ) (M : X) (h : a = 1) : a • M = M := by
  rw [h, one_smul]

theorem ofReal_inv_star (ν : ℝ) : star ((ν : ℂ)⁻¹) = (ν : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- **The range projection of a realisation commutes with a family closed under adjoints**, and the
adjoint of the realisation intertwines the families. -/
theorem realisation_adjoint_comm (ρ : Matrix S L₂ ℂ) (ν : ℝ) (hν : ν ≠ 0) (hiso : ρᴴ * ρ = (ν : ℂ) • 1)
    (A : (F.Tup sort → ℂ) → Matrix S S ℂ) (B : (F.Tup sort → ℂ) → Matrix L₂ L₂ ℂ)
    (hint : ∀ η, ρ * B η = A η * ρ) (hstar : ∀ η, ∃ η', (A η)ᴴ = A η') (η : F.Tup sort → ℂ) :
    ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * A η = A η * ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) ∧ ρᴴ * A η = B η * ρᴴ := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  set E := (ν : ℂ)⁻¹ • (ρ * ρᴴ) with hE
  have hEh : Eᴴ = E := by
    rw [hE, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, ofReal_inv_star]
  have hρE : ρᴴ * E = ρᴴ := by
    rw [hE, Matrix.mul_smul, ← Matrix.mul_assoc, hiso, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hν', one_smul]
  -- `E A E = A E` for every member of the family
  have hEAE : ∀ η, E * A η * E = A η * E := by
    intro η
    have k : ρ * ρᴴ * A η * (ρ * ρᴴ) = (ν : ℂ) • (A η * (ρ * ρᴴ)) := by
      calc ρ * ρᴴ * A η * (ρ * ρᴴ) = ρ * ρᴴ * (A η * ρ) * ρᴴ := by simp only [Matrix.mul_assoc]
        _ = ρ * (ρᴴ * ρ) * B η * ρᴴ := by rw [← hint]; simp only [Matrix.mul_assoc]
        _ = (ν : ℂ) • (ρ * B η * ρᴴ) := by
            rw [hiso, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
        _ = _ := by rw [hint]; simp only [Matrix.mul_assoc]
    rw [hE]
    simp only [Matrix.smul_mul, Matrix.mul_smul, k, smul_smul]
    congr 1
    field_simp
  have hEA : E * A η = A η * E := by
    obtain ⟨η', h'⟩ := hstar η
    have h1 : A η = (A η')ᴴ := by rw [← h', conjTranspose_conjTranspose]
    calc E * A η = (A η' * E)ᴴ := by rw [conjTranspose_mul, hEh, ← h1]
      _ = (E * A η' * E)ᴴ := by rw [hEAE]
      _ = E * A η * E := by rw [conjTranspose_mul, conjTranspose_mul, hEh, ← h1, Matrix.mul_assoc]
      _ = A η * E := hEAE η
  refine ⟨hEA, ?_⟩
  calc ρᴴ * A η = ρᴴ * E * A η := by rw [hρE]
    _ = ρᴴ * A η * E := by rw [Matrix.mul_assoc, hEA, Matrix.mul_assoc]
    _ = (ν : ℂ)⁻¹ • (ρᴴ * (A η * ρ) * ρᴴ) := by
        rw [hE, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
    _ = B η * ρᴴ := by
        rw [← hint η, ← Matrix.mul_assoc ρᴴ ρ, hiso, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, smul_smul,
          inv_mul_cancel₀ hν', one_smul]

/-- **A product over the list algebra compressed on its second factor.** -/
theorem balanceWith_compress_right (r : (F.Tup sort → ℂ) → Matrix L₁ L₁ ℂ) (a : (F.Tup sort → ℂ) → Matrix S S ℂ)
    (l : (F.Tup sort → ℂ) → Matrix L₂ L₂ ℂ) (ρ : Matrix S L₂ ℂ) (ν : ℂ)
    (h : ∀ g, ρᴴ * a (Pi.single g 1) * ρ = ν • l (Pi.single g 1)) :
    ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρᴴ) * balanceWith sort r a * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) =
      ν • balanceWith sort r l := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h, Matrix.kronecker_smul, Finset.smul_sum,
    smul_comm ν]

/-- **A product over the list algebra compressed on its first factor.** -/
theorem balanceWith_compress_left (a : (F.Tup sort → ℂ) → Matrix S S ℂ) (r : (F.Tup sort → ℂ) → Matrix L₂ L₂ ℂ)
    (l : (F.Tup sort → ℂ) → Matrix L₁ L₁ ℂ) (ρ : Matrix S L₂ ℂ) (ν : ℂ)
    (h : ∀ g, ρᴴ * a (Pi.single g 1) * ρ = ν • r (Pi.single g 1)) :
    (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * balanceWith sort a l * (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) =
      ν • balanceWith sort r l := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h, Matrix.smul_kronecker, Finset.smul_sum,
    smul_comm ν]

/-- **A map that intertwines the left actions carries the product over the list algebra.** -/
theorem balanceWith_intertwine_right (r : (F.Tup sort → ℂ) → Matrix L₁ L₁ ℂ) (a : (F.Tup sort → ℂ) → Matrix S S ℂ)
    (l : (F.Tup sort → ℂ) → Matrix L₂ L₂ ℂ) (ρ : Matrix S L₂ ℂ) (h : ∀ g, ρ * l (Pi.single g 1) = a (Pi.single g 1) * ρ) :
    ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) * balanceWith sort r l = balanceWith sort r a * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h]

/-- **A map whose Gram matrix is an idempotent `B` is unchanged by `B`.** -/
theorem mul_balance_of_gram {A C : Type} [Fintype A] [Fintype C] [DecidableEq C] (R : Matrix A C ℂ)
    (B : Matrix C C ℂ) (hR : Rᴴ * R = B) (hB : B * B = B) : R * B = R := by
  have key : (R - R * B)ᴴ * (R - R * B) = 0 := by
    calc (R - R * B)ᴴ * (R - R * B) = Rᴴ * R - Rᴴ * R * B - Bᴴ * (Rᴴ * R) + Bᴴ * (Rᴴ * R) * B := by
          rw [conjTranspose_sub, conjTranspose_mul]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
      _ = 0 := by rw [hR, Matrix.mul_assoc Bᴴ B B, hB]; abel
  exact (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp key)).symm

/-- **The laws of the compressed passage** (Lemma 15.47, first part, the algebra). Let `R` be a passage
from `L₁ ⊗_𝒩 S` onto `S ⊗_𝒩 L₁` that commutes with the actions and with the projection `ν⁻¹ ρ ρ^*`, where
`ρ : L₂ → S` intertwines both actions with `ρ^* ρ = ν`. Then `c = ν⁻¹ (ρ^* ⊗ 1) R (1 ⊗ ρ)` is a partial
isometry from `L₁ ⊗_𝒩 L₂` onto `L₂ ⊗_𝒩 L₁` that commutes with the actions, and
`R (1 ⊗ ρ) B = (ρ ⊗ 1) c`. -/
theorem cross_laws (l₁ r₁ : (F.Tup sort → ℂ) → Matrix L₁ L₁ ℂ) (l₂ r₂ : (F.Tup sort → ℂ) → Matrix L₂ L₂ ℂ)
    (aL aR : (F.Tup sort → ℂ) → Matrix S S ℂ) (hr₁ : IsRightActionOf sort r₁) (haL : IsLeftActionOf sort aL)
    (R : Matrix (S × L₁) (L₁ × S) ℂ) (ρ : Matrix S L₂ ℂ) (ν : ℝ) (hν : ν ≠ 0)
    (hRR : Rᴴ * R = balanceWith sort r₁ aL) (hRR' : R * Rᴴ = balanceWith sort aR l₁)
    (hRl : ∀ η, R * (l₁ η ⊗ₖ (1 : Matrix S S ℂ)) = (aL η ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R)
    (hRr : ∀ η, R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ aR η) = ((1 : Matrix S S ℂ) ⊗ₖ r₁ η) * R)
    (hRE : R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ((ν : ℂ)⁻¹ • (ρ * ρᴴ))) = (((ν : ℂ)⁻¹ • (ρ * ρᴴ)) ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R)
    (hiso : ρᴴ * ρ = (ν : ℂ) • 1)
    (hl : ∀ η, ρ * l₂ η = aL η * ρ) (hr : ∀ η, ρ * r₂ η = aR η * ρ)
    (hl' : ∀ η, ρᴴ * aL η = l₂ η * ρᴴ) (hr' : ∀ η, ρᴴ * aR η = r₂ η * ρᴴ) :
    let c : Matrix (L₂ × L₁) (L₁ × L₂) ℂ :=
      (ν : ℂ)⁻¹ • ((ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ))
    cᴴ * c = balanceWith sort r₁ l₂ ∧ c * cᴴ = balanceWith sort r₂ l₁ ∧
    (∀ η, c * (l₁ η ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) = (l₂ η ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * c ∧
      c * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ r₂ η) = ((1 : Matrix L₂ L₂ ℂ) ⊗ₖ r₁ η) * c) ∧
    R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) * balanceWith sort r₁ l₂ = (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * c := by
  intro c
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  set E := (ν : ℂ)⁻¹ • (ρ * ρᴴ) with hE
  have hEρ : E * ρ = ρ := by
    rw [hE, Matrix.smul_mul, Matrix.mul_assoc, hiso, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hν', one_smul]
  have hρE : ρᴴ * E = ρᴴ := by
    rw [hE, Matrix.mul_smul, ← Matrix.mul_assoc, hiso, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hν', one_smul]
  have hρρ : ρ * ρᴴ = (ν : ℂ) • E := by rw [hE, smul_smul, mul_inv_cancel₀ hν', one_smul]
  -- `(ρ ⊗ 1) c = R (1 ⊗ ρ)`
  have hρc : (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * c = R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) := by
    simp only [c, Matrix.mul_smul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hρρ,
      Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hν', one_smul,
      ← hRE, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hEρ]
  have hcomp_r : ∀ g, ρᴴ * aL (Pi.single g 1) * ρ = (ν : ℂ) • l₂ (Pi.single g 1) := by
    intro g; rw [Matrix.mul_assoc, ← hl, ← Matrix.mul_assoc, hiso, Matrix.smul_mul, Matrix.one_mul]
  have hcomp_l : ∀ g, ρᴴ * aR (Pi.single g 1) * ρ = (ν : ℂ) • r₂ (Pi.single g 1) := by
    intro g; rw [Matrix.mul_assoc, ← hr, ← Matrix.mul_assoc, hiso, Matrix.smul_mul, Matrix.one_mul]
  have hcH : cᴴ = (ν : ℂ)⁻¹ • (((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρᴴ) * Rᴴ * (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ))) := by
    simp only [c, conjTranspose_smul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, ofReal_inv_star, Matrix.mul_assoc]
  refine ⟨?_, ?_, fun η => ⟨?_, ?_⟩, ?_⟩
  · -- `c^* c = B`
    rw [hcH]
    simp only [c, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e : ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρᴴ) * Rᴴ * (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) *
        ((ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ)) =
        (ν : ℂ) • (((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρᴴ) * balanceWith sort r₁ aL * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ)) := by
      have h1 : (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R =
          (ν : ℂ) • (R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ E)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hρρ, Matrix.smul_kronecker, Matrix.smul_mul, hRE]
      calc ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρᴴ) * Rᴴ * (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) *
            ((ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ))
          = ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρᴴ) * Rᴴ *
            ((ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R) * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            have hE1 : ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ E) * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) = (1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ := by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hEρ]
            rw [h1, Matrix.mul_smul, Matrix.smul_mul]
            congr 1
            rw [← hRR]
            simp only [Matrix.mul_assoc]
            rw [hE1]
    rw [e, balanceWith_compress_right r₁ aL l₂ ρ (ν : ℂ) hcomp_r, smul_smul, smul_smul]
    exact smul_eq_self_of _ _ (by field_simp)
  · -- `c c^* = B'`
    rw [hcH]
    simp only [c, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e : (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) *
        (((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρᴴ) * Rᴴ * (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ))) =
        (ν : ℂ) • ((ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * balanceWith sort aR l₁ * (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ))) := by
      have h1 : R * (((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρᴴ)) =
          (ν : ℂ) • ((E ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hρρ, Matrix.kronecker_smul, Matrix.mul_smul, hRE]
      calc (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) *
            (((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρᴴ) * Rᴴ * (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)))
          = (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * (R * (((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρᴴ))) *
            Rᴴ * (ρ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            have hE1 : (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * (E ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) = ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hρE]
            rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
            congr 1
            rw [← Matrix.mul_assoc (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)), hE1,
              Matrix.mul_assoc (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) R Rᴴ, hRR']
    rw [e, balanceWith_compress_left aR r₂ l₁ ρ (ν : ℂ) hcomp_l, smul_smul, smul_smul]
    exact smul_eq_self_of _ _ (by field_simp)
  · -- the left actions
    simp only [c, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show l₁ η ⊗ₖ ρ = (l₁ η ⊗ₖ (1 : Matrix S S ℂ)) * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, Matrix.mul_assoc _ R, hRl, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hl',
      Matrix.mul_one, show (l₂ η * ρᴴ) ⊗ₖ (1 : Matrix L₁ L₁ ℂ) =
        (l₂ η ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
    simp only [Matrix.mul_assoc]
  · -- the right actions
    simp only [c, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hr,
      show (1 : Matrix L₁ L₁ ℂ) ⊗ₖ (aR η * ρ) = ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ aR η) * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, Matrix.mul_assoc _ R, hRr, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one,
      show ρᴴ ⊗ₖ r₁ η = ((1 : Matrix L₂ L₂ ℂ) ⊗ₖ r₁ η) * (ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]]
    simp only [Matrix.mul_assoc]
  · -- `R (1 ⊗ ρ) B = (ρ ⊗ 1) c`
    rw [hρc, Matrix.mul_assoc, balanceWith_intertwine_right r₁ aL l₂ ρ (fun g => hl _), ← Matrix.mul_assoc,
      mul_balance_of_gram R _ hRR (balanceWith_idem hr₁ haL)]

end Core

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}

/-- **A realisation commutes with the two actions in both directions**: its range projection
`ν⁻¹ ρ ρ^*` commutes with the two actions of `𝒩` on `𝒩 ⊗ T`, and `ρ^*` intertwines them with the actions
on the lift. -/
theorem realisation_comm {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {Y : PlaceLift (pc := pc) Xo cX} {n : ℕ}
    {ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ} {ν : ℝ}
    (h : IsRealisation Y n ρ ν) (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * adjLeft (shoreFamily M) sort η =
        adjLeft (shoreFamily M) sort η * ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) ∧
      ρᴴ * adjLeft (shoreFamily M) sort η = Y.Λ.bim.l η * ρᴴ ∧
      ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) η =
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) η * ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) ∧
      ρᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)) η = Y.Λ.bim.r η * ρᴴ := by
  obtain ⟨hν, hiso, hact, -⟩ := h
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have hl := realisation_adjoint_comm ρ ν hν0 hiso (adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort)
    Y.Λ.bim.l (fun η => (hact η).1) (fun η => (adjLeft_star (shoreFamily M) sort η).imp fun _ h => by exact h.2) η
  have hr := realisation_adjoint_comm ρ ν hν0 hiso
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n))) Y.Λ.bim.r
    (fun η => (hact η).2) (fun η => adjRight_star sort _ η) η
  exact ⟨hl.1, hl.2, hr.1, hr.2⟩

/-- The range projection of a realisation is idempotent. -/
theorem realisation_idem {L S : Type} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    (ρ : Matrix S L ℂ) (ν : ℝ) (hν : ν ≠ 0) (hiso : ρᴴ * ρ = (ν : ℂ) • 1) :
    ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) * ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) = (ν : ℂ)⁻¹ • (ρ * ρᴴ) := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show ρ * ρᴴ * (ρ * ρᴴ) = ρ * (ρᴴ * ρ) * ρᴴ by simp only [Matrix.mul_assoc], hiso, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, smul_smul]
  congr 1
  field_simp

/-- **The passage of a lift commutes with the range projection of a realisation** (by (L4)). -/
theorem relRule_realisation {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo]
    [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
      (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {Y₁ : PlaceLift (pc := pc) Xo cX} {Y₂ : PlaceLift (pc := pc') Yo cY} (hL4 : rule_L4 Y₁) {n : ℕ}
    {ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ} {ν : ℝ}
    (h : IsRealisation Y₂ n ρ ν) : relRule Y₁ (realPow n) ((ν : ℂ)⁻¹ • (ρ * ρᴴ)) :=
  hL4 _ _ h.2.2.2 (realisation_idem ρ ν (ne_of_gt h.1) h.2.1)
    (fun η => ⟨(realisation_comm h η).1, (realisation_comm h η).2.2.1⟩)

/-- **Lemma 15.47, first part, the laws of `c_{X,Y}`**: for a lift `Y₁` with (L4) and a realisation `ρ`
of a second lift `Y₂`, the passage `c_{X,Y}` is a partial isometry from `X^♮ ⊗_𝒩 Y^♮` onto
`Y^♮ ⊗_𝒩 X^♮` that commutes with the two actions, with `R_{X,T_Y} (1 ⊗ ρ_Y) = (ρ_Y ⊗ 1) c_{X,Y}` on
`X^♮ ⊗_𝒩 Y^♮`. -/
theorem liftCross_laws {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo]
    [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
      (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (pc := pc) Xo cX) (Y₂ : PlaceLift (pc := pc') Yo cY) (hL4 : rule_L4 Y₁) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (h : IsRealisation Y₂ n ρ ν) :
    let c := liftCross Y₁ Y₂ n ρ ν
    cᴴ * c = balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ∧ c * cᴴ = balanceWith sort Y₂.Λ.bim.r Y₁.Λ.bim.l ∧
    (∀ η, c * (Y₁.Λ.bim.l η ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) = (Y₂.Λ.bim.l η ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * c ∧
      c * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.Λ.bim.r η) = ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.Λ.bim.r η) * c) ∧
    Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) * balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l =
      (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * c := by
  obtain ⟨hRR, hRR', hRl, hRr, -⟩ := Y₁.isPass (realPow n)
  exact cross_laws Y₁.Λ.bim.l Y₁.Λ.bim.r Y₂.Λ.bim.l Y₂.Λ.bim.r (adjLeft (shoreFamily M) sort)
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n))) Y₁.Λ.bim.isRightActionOf
    isLeftActionOf_adjLeft (Y₁.R (realPow n)) ρ ν (ne_of_gt h.1) hRR hRR' hRl hRr (relRule_realisation hL4 h)
    h.2.1 (fun η => (h.2.2.1 η).1) (fun η => (h.2.2.1 η).2) (fun η => (realisation_comm h η).2.1)
    (fun η => (realisation_comm h η).2.2.2)


/-- **Lemma 15.49, naturality in the first argument, the algebra**: a map `f^♮ : X^♮ → X₁^♮` that commutes
with the passages through every string commutes with the passages through a second lift,
`c_{X₁,Y} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Y}`. -/
theorem liftCross_natural_left {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Xo₁ Yo : Type} [Fintype Xo]
    [DecidableEq Xo] [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cX₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁)
      (Xo₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
      (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (pc := pc) Xo cX) (Y₁ : PlaceLift (pc := pc) Xo₁ cX₁) (Y₂ : PlaceLift (pc := pc') Yo cY)
    (fl : Matrix Y₁.Λ.L Y.Λ.L ℂ)
    (hcomm : ∀ T, Y₁.R T * (fl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
      (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ)) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T)
        (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ) ⊗ₖ fl) * Y.R T)
    (n : ℕ) (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) :
    liftCross Y₁ Y₂ n ρ ν * (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * liftCross Y Y₂ n ρ ν := by
  simp only [liftCross, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show fl ⊗ₖ ρ = (fl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n))
      (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) ℂ)) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (Y₁.R (realPow n)), hcomm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one,
    show ρᴴ ⊗ₖ fl = ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * (ρᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]]
  simp only [Matrix.mul_assoc]

/-- **Lemma 15.49, naturality in the first argument**, for maps of `𝔉₀` and (L2). -/
theorem liftCross_natural_left_of_L2 {d : FineCodeData M.X charts.right charts.left}
    {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    {X X₁ : GradeZeroRange M d sort pc FP} {X' : GradeZeroRange M d sort pc' FP'}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') (hL2 : rule_L2 Y Y₁) (f : Matrix X₁.Xo X.Xo ℂ)
    (fl : Matrix Y₁.Λ.L Y.Λ.L ℂ) (hf : F0Map X X₁ f) (hfl : IsLiftOf Y Y₁ f fl) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) :
    liftCross Y₁ Y₂ n ρ ν * (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * liftCross Y Y₂ n ρ ν :=
  liftCross_natural_left Y Y₁ Y₂ fl (hL2.2.2 f fl hf hfl) n ρ ν

end Shores

end SymPlGH.Paper.Section15Steps
