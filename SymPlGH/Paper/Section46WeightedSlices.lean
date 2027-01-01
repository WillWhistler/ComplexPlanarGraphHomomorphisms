module

public import SymPlGH.Paper.Section46MatchgateCyclesStep34Majorana
public import SymPlGH.Paper.Section46MatchgateCyclesStep56Witness
public import SymPlGH.Paper.Section46MatchgateCyclesStep2Closure
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Slices of the matchgate tensor on an image

Write the inclusion of the image of a matchgate matrix `P` as `J` and choose a left inverse `D`.
The tensor `Λ` restricts to the tensor square of this image. Taking a partial trace of the
intertwining equation shows that each slice on the image is the restriction of a Clifford sum.
The same partial trace identity gives invariance of the slice space under conjugation by the
invertible restrictions of the sandwiches `P A P`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix Clifford
open scoped Kronecker

section PartialTrace

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The partial trace on the second factor, allowing different row and column spaces. -/
private def rectPtr (M : Matrix (α × α) (β × β) ℂ) (Y : Matrix β α ℂ) : Matrix α β ℂ :=
  Matrix.of fun i j => ∑ a, ∑ b, M (i, a) (j, b) * Y b a

private theorem rectPtr_left (J : Matrix α β ℂ) (M : Matrix (β × β) (β × β) ℂ)
    (Y : Matrix β α ℂ) :
    rectPtr ((J ⊗ₖ J) * M) Y = J * ptr M (Y * J) := by
  ext i j
  simp only [rectPtr, ptr, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private theorem rectPtr_right (J : Matrix α β ℂ) (L : Matrix (α × α) (α × α) ℂ)
    (Y : Matrix β α ℂ) :
    rectPtr (L * (J ⊗ₖ J)) Y = ptr L (J * Y) * J := by
  ext i j
  simp only [rectPtr, ptr, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun b _ => by ring

/-- A split injection intertwining two tensors carries a slice against `Y` to the slice
against `J Y D`. Here `ptr` pairs the entry with indices `(a,b)` against `Y b a`. -/
theorem ptr_intertwine_of_split [DecidableEq β] {J : Matrix α β ℂ} {D : Matrix β α ℂ}
    {M : Matrix (β × β) (β × β) ℂ} {L : Matrix (α × α) (α × α) ℂ}
    (hDJ : D * J = 1) (h : (J ⊗ₖ J) * M = L * (J ⊗ₖ J)) (Y : Matrix β β ℂ) :
    J * ptr M Y = ptr L (J * (Y * D)) * J := by
  have e := congrArg (fun Z => rectPtr Z (Y * D)) h
  simpa only [rectPtr_left, rectPtr_right, Matrix.mul_assoc, hDJ, Matrix.mul_one] using e

/-- When the tensor square of a unit commutes with a tensor, conjugation by that unit
preserves the range of its partial trace. -/
theorem ptr_conj_mem [DecidableEq β] {M : Matrix (β × β) (β × β) ℂ} {B : Matrix β β ℂ}
    (hB : IsUnit B) (h : (B ⊗ₖ B) * M = M * (B ⊗ₖ B)) :
    ∀ x ∈ Set.range (ptr M), B * x * B⁻¹ ∈ Set.range (ptr M) := by
  rintro _ ⟨Y, rfl⟩
  have hu := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine ⟨B * (Y * B⁻¹), ?_⟩
  rw [ptr_intertwine_of_split (B.nonsing_inv_mul hu) h, Matrix.mul_assoc,
    B.mul_nonsing_inv hu, Matrix.mul_one]

end PartialTrace

variable {l n : ℕ} {P : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
  {J : Matrix (Finset (Fin l)) (Fin n) ℂ} {D : Matrix (Fin n) (Finset (Fin l)) ℂ}

/-- The restriction of `Λ` to the image in both factors, in coordinates given by `J` and `D`. -/
def restrictedLambda (J : Matrix (Finset (Fin l)) (Fin n) ℂ)
    (D : Matrix (Fin n) (Finset (Fin l)) ℂ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  (D ⊗ₖ D) * lambdaOp l * (J ⊗ₖ J)

/-- The image of `P ⊗ P` is stable under `Λ`. -/
theorem restrictedLambda_intertwine (hP : P ∈ matchgateClass l) (hr : J * D * P = P)
    (hq : ∃ Q : Matrix (Finset (Fin l)) (Fin n) ℂ, P * Q = J) :
    (J ⊗ₖ J) * restrictedLambda J D = lambdaOp l * (J ⊗ₖ J) := by
  obtain ⟨Q, hQ⟩ := hq
  have e : lambdaOp l * (J ⊗ₖ J) = (P ⊗ₖ P) * (lambdaOp l * (Q ⊗ₖ Q)) := by
    rw [← hQ, Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hP.2, Matrix.mul_assoc]
  rw [restrictedLambda, Matrix.mul_assoc (D ⊗ₖ D), e]
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hr]

/-- Each slice on the image intertwines with a Clifford sum on the original space. -/
theorem restrictedLambda_slice_lift (hP : P ∈ matchgateClass l) (hDJ : D * J = 1)
    (hr : J * D * P = P) (hq : ∃ Q : Matrix (Finset (Fin l)) (Fin n) ℂ, P * Q = J)
    {x : Matrix (Fin n) (Fin n) ℂ} (hx : x ∈ Set.range (ptr (restrictedLambda J D))) :
    ∃ v : MajoranaIndex l → ℂ, J * x = cliffordSum (majorana l) v * J := by
  obtain ⟨Y, rfl⟩ := hx
  refine ⟨fun k => trace (majorana l k * (J * (Y * D))) * (1 / 2 : ℂ), ?_⟩
  rw [ptr_intertwine_of_split hDJ (restrictedLambda_intertwine hP hr hq), lambdaOp_eq_majorana,
    Finset.smul_sum]
  simp only [← Matrix.smul_kronecker, ptr_sum, ptr_kron, smul_smul, cliffordSum]

private theorem eq_of_mul_inclusion {x y : Matrix (Fin n) (Fin n) ℂ}
    (hDJ : D * J = 1) (h : J * x = J * y) : x = y := by
  have e := congrArg (D * ·) h
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDJ, Matrix.one_mul, Matrix.one_mul] at e

/-- Anticommutators of slices of the restriction are scalar matrices. -/
theorem restrictedLambda_anticomm (hP : P ∈ matchgateClass l) (hDJ : D * J = 1)
    (hr : J * D * P = P) (hq : ∃ Q : Matrix (Finset (Fin l)) (Fin n) ℂ, P * Q = J) :
    ∀ x ∈ Set.range (ptr (restrictedLambda J D)), ∀ y ∈ Set.range (ptr (restrictedLambda J D)),
      ∃ c : ℂ, x * y + y * x = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro x hx y hy
  obtain ⟨v, hv⟩ := restrictedLambda_slice_lift hP hDJ hr hq hx
  obtain ⟨w, hw⟩ := restrictedLambda_slice_lift hP hDJ hr hq hy
  refine ⟨2 * (v ⬝ᵥ w), eq_of_mul_inclusion hDJ ?_⟩
  rw [Matrix.mul_add, ← Matrix.mul_assoc J, ← Matrix.mul_assoc J, hv, hw,
    Matrix.mul_assoc, Matrix.mul_assoc (cliffordSum (majorana l) w), hw, hv,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul,
    cliffordSum_anticomm (isClifford_majorana l), Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one]

private theorem parity_cliffordSum (v : MajoranaIndex l → ℂ) :
    parityOp l * cliffordSum (majorana l) v = -(cliffordSum (majorana l) v * parityOp l) := by
  have h : parityOp l * cliffordSum (majorana l) v * parityOp l = -cliffordSum (majorana l) v := by
    simp only [cliffordSum, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      parityOp_conj_majorana, smul_neg, Finset.sum_neg_distrib]
  have e := congrArg (· * parityOp l) h
  simpa only [Matrix.mul_assoc, parityOp_mul_parityOp, Matrix.mul_one, Matrix.neg_mul] using e

/-- The parity operator preserves the image both for even and for odd `P`. -/
private theorem parity_on_image (hP : P ∈ matchgateClass l) (hr : J * D * P = P)
    (hq : ∃ Q : Matrix (Finset (Fin l)) (Fin n) ℂ, P * Q = J) :
    J * (D * parityOp l * J) = parityOp l * J := by
  have he : J * D * (parityOp l * P) = parityOp l * P := by
    have h := hP.1
    rcases h with h | h
    · have hp := congrArg (· * parityOp l) h
      rw [Matrix.mul_assoc (parityOp l * P), parityOp_mul_parityOp, Matrix.mul_one] at hp
      rw [hp, ← Matrix.mul_assoc, hr]
    · have hp := congrArg (· * parityOp l) h
      rw [Matrix.mul_assoc (parityOp l * P), parityOp_mul_parityOp, Matrix.mul_one, Matrix.neg_mul] at hp
      rw [hp, Matrix.mul_neg, ← Matrix.mul_assoc, hr]
  obtain ⟨Q, hQ⟩ := hq
  simpa only [Matrix.mul_assoc, hQ] using congrArg (· * Q) he

/-- Restricting the parity operator gives one involution that anticommutes with every slice. -/
theorem restrictedLambda_parity (hP : P ∈ matchgateClass l) (hDJ : D * J = 1)
    (hr : J * D * P = P) (hq : ∃ Q : Matrix (Finset (Fin l)) (Fin n) ℂ, P * Q = J) :
    ∃ Z : Matrix (Fin n) (Fin n) ℂ, Z * Z = 1 ∧
      ∀ x ∈ Set.range (ptr (restrictedLambda J D)), Z * x = -(x * Z) := by
  let Z := D * parityOp l * J
  have hZ : J * Z = parityOp l * J := parity_on_image hP hr hq
  refine ⟨Z, eq_of_mul_inclusion hDJ ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hZ, Matrix.mul_assoc, hZ, ← Matrix.mul_assoc,
      parityOp_mul_parityOp, Matrix.one_mul, Matrix.mul_one]
  · intro x hx
    obtain ⟨v, hv⟩ := restrictedLambda_slice_lift hP hDJ hr hq hx
    apply eq_of_mul_inclusion hDJ
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc J x, hZ, hv,
      Matrix.mul_assoc, Matrix.mul_assoc (cliffordSum (majorana l) v), hv, hZ,
      ← Matrix.mul_assoc, parity_cliffordSum, Matrix.neg_mul, Matrix.mul_assoc]

/-- If a matchgate matrix acts on an invariant subspace by `B`, then the tensor square
of `B` commutes with the restriction of `Λ` to the tensor square of that subspace. -/
theorem restrictedLambda_commutes {A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ matchgateClass l) (hDJ : D * J = 1)
    (hΛ : (J ⊗ₖ J) * restrictedLambda J D = lambdaOp l * (J ⊗ₖ J)) (hB : J * B = A * J) :
    (B ⊗ₖ B) * restrictedLambda J D = restrictedLambda J D * (B ⊗ₖ B) := by
  have hk : (J ⊗ₖ J) * (B ⊗ₖ B) = (A ⊗ₖ A) * (J ⊗ₖ J) := by
    rw [← Matrix.mul_kronecker_mul, hB, Matrix.mul_kronecker_mul]
  have hc : (J ⊗ₖ J) * ((B ⊗ₖ B) * restrictedLambda J D) =
      (J ⊗ₖ J) * (restrictedLambda J D * (B ⊗ₖ B)) := by
    rw [← Matrix.mul_assoc, hk, Matrix.mul_assoc, hΛ, ← Matrix.mul_assoc (J ⊗ₖ J),
      hΛ, Matrix.mul_assoc (lambdaOp l), hk, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (lambdaOp l), hA.2]
  have he := congrArg ((D ⊗ₖ D) * ·) hc
  rwa [← Matrix.mul_assoc (D ⊗ₖ D), ← Matrix.mul_assoc (D ⊗ₖ D), ← Matrix.mul_kronecker_mul,
    hDJ, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.one_mul] at he

/-- Conjugation by the invertible restriction of a sandwich `P A P` preserves the slice space. -/
theorem restrictedLambda_conj (hP : P ∈ matchgateClass l) (hDJ : D * J = 1)
    (hr : J * D * P = P) (hq : ∃ Q : Matrix (Finset (Fin l)) (Fin n) ℂ, P * Q = J) :
    ∀ A ∈ matchgateClass l, let B := D * (P * A * P) * J
    IsUnit B → ∀ x ∈ Set.range (ptr (restrictedLambda J D)),
      B * x * B⁻¹ ∈ Set.range (ptr (restrictedLambda J D)) := by
  intro A hA B hB
  have hJB : J * B = P * A * P * J := by simp only [B, ← Matrix.mul_assoc, hr]
  exact ptr_conj_mem hB (restrictedLambda_commutes
    (matchgateClass_mul_mem (matchgateClass_mul_mem hP hA) hP) hDJ
    (restrictedLambda_intertwine hP hr hq) hJB)

/-- The first-factor slices of the restricted tensor have scalar anticommutators, are odd for
a common involution, and are preserved by conjugation by each invertible restricted sandwich. -/
theorem restrictedLambda_slices (hP : P ∈ matchgateClass l) (hDJ : D * J = 1)
    (hr : J * D * P = P) (hq : ∃ Q : Matrix (Finset (Fin l)) (Fin n) ℂ, P * Q = J) :
    (∀ x ∈ Set.range (ptr (restrictedLambda J D)), ∀ y ∈ Set.range (ptr (restrictedLambda J D)),
      ∃ c : ℂ, x * y + y * x = c • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
    (∃ Z : Matrix (Fin n) (Fin n) ℂ, Z * Z = 1 ∧
      ∀ x ∈ Set.range (ptr (restrictedLambda J D)), Z * x = -(x * Z)) ∧
    (∀ A ∈ matchgateClass l, let B := D * (P * A * P) * J
      IsUnit B → ∀ x ∈ Set.range (ptr (restrictedLambda J D)),
        B * x * B⁻¹ ∈ Set.range (ptr (restrictedLambda J D))) :=
  ⟨restrictedLambda_anticomm hP hDJ hr hq, restrictedLambda_parity hP hDJ hr hq,
    restrictedLambda_conj hP hDJ hr hq⟩

end SymPlGH.Paper.MatchgateCycles.Weighted
