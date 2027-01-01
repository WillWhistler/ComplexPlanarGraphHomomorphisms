module

public import SymPlGH.Problem.Odd.OddStarHadamard
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Spans of shifted character rows

A Hadamard row basis identifies a span by its zero pairings.
Multiplying each coordinate by the corresponding character value
translates the row labels and preserves linear independence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.CharacterRows

open scoped BigOperators Classical ComplexConjugate Matrix

variable {q : ℕ} {G : Type*} [AddCommGroup G]

/-- The vector of column character values at an ambient row label. -/
def values (column : Fin q → AddChar G ℂ) (g : G) : Fin q → ℂ :=
  fun j => column j g

/-- The span of the character vectors indexed by a row family. -/
def span (column : Fin q → AddChar G ℂ) {I : Type*} (rows : I → G) :
    Submodule ℂ (Fin q → ℂ) :=
  Submodule.span ℂ (Set.range (values column ∘ rows))

/-- The values lie in the span of the rows. -/
theorem values_mem_span (column : Fin q → AddChar G ℂ) {I : Type*} (rows : I → G) (i : I) :
    values column (rows i) ∈ span column rows :=
  Submodule.subset_span ⟨i, rfl⟩

private def shift (column : Fin q → AddChar G ℂ) (g : G) : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) where
  toFun v j := column j g * v j
  map_add' v w := by funext j; exact mul_add _ _ _
  map_smul' z v := by
    funext j
    change column j g * (z * v j) = z * (column j g * v j)
    exact mul_left_comm _ _ _

private theorem shift_values (column : Fin q → AddChar G ℂ) (g x : G) :
    shift column g (values column x) = values column (g + x) := by
  funext j
  exact ((column j).map_add_eq_mul g x).symm

private theorem shift_injective (column : Fin q → AddChar G ℂ) (g : G) :
    Function.Injective (shift column g) := by
  intro v w eq
  funext j
  have unit : column j g * column j (-g) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have nonzero : column j g ≠ 0 := left_ne_zero_of_mul_eq_one unit
  exact mul_left_cancel₀ nonzero (congrFun eq j)

private theorem map_shift_span (column : Fin q → AddChar G ℂ) {I : Type*} (rows : I → G) (g : G) :
    Submodule.map (shift column g) (span column rows) = span column (fun i => g + rows i) := by
  rw [span, Submodule.map_span, span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (shift_values column g (rows i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, shift_values column g (rows i)⟩

/-- Translating all row labels translates membership in their span. -/
theorem shifted_mem_span_iff (column : Fin q → AddChar G ℂ) {I : Type*} (rows : I → G) (g x : G) :
    values column (g + x) ∈ span column (fun i => g + rows i) ↔
      values column x ∈ span column rows := by
  rw [← map_shift_span, ← shift_values, Submodule.mem_map]
  constructor
  · rintro ⟨v, inside, image⟩
    exact (shift_injective column g image) ▸ inside
  · intro inside
    exact ⟨_, inside, rfl⟩

/-- Pair a vector against a row of a complex matrix. -/
def pairing (H : Matrix (Fin q) (Fin q) ℂ) (c : Fin q) : (Fin q → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ j, v j * star (H c j)
  map_add' v w := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' z v := by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

/-- The pairing vanishes on the span. -/
theorem pairing_eq_zero_of_mem_span (column : Fin q → AddChar G ℂ) (row : Fin q → G)
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard) (read : ∀ i, H i = values column (row i))
    (side : Finset (Fin q)) {v : Fin q → ℂ}
    (inside : v ∈ span column (fun i : {i // i ∈ side} => row i.val))
    (c : Fin q) (outside : c ∉ side) : pairing H c v = 0 := by
  apply LinearMap.mem_ker.mp
  apply (Submodule.span_le.mpr ?_ : span column (fun i : {i // i ∈ side} => row i.val) ≤ _)
    inside
  rintro _ ⟨i, rfl⟩
  apply LinearMap.mem_ker.mpr
  change pairing H c (values column (row i.val)) = 0
  have ne : i.val ≠ c := fun eq => outside (eq ▸ i.property)
  rw [← read, show pairing H c (H i.val) = complexRowPairing H i.val c from rfl,
    complexRowPairing_hadamard H hadamard, ite_eq_right ne]

/-- For a Hadamard matrix, a vector orthogonal to the rows outside a side lies in the span of the
    rows of the side. -/
theorem mem_span_of_pairing_eq_zero (column : Fin q → AddChar G ℂ) (row : Fin q → G)
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard) (positive : 0 < q)
    (read : ∀ i, H i = values column (row i)) (side : Finset (Fin q)) (v : Fin q → ℂ)
    (zero : ∀ c ∉ side, pairing H c v = 0) :
    v ∈ span column (fun i : {i // i ∈ side} => row i.val) := by
  have vector : (fun i => pairing H i v) ᵥ* H = (q : ℂ) • v := by
    change (v ᵥ* Hᴴ) ᵥ* H = _
    rw [Matrix.vecMul_vecMul, hadamard.conjTranspose_mul, Matrix.vecMul_smul, Matrix.vecMul_one, Fintype.card_fin]
  have expansion : (fun i => pairing H i v) ᵥ* H = ∑ i, (pairing H i v) • H i := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have normal : v = (q : ℂ)⁻¹ • ∑ i, (pairing H i v) • H i := by
    rw [← expansion, vector, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr positive.ne'), one_smul]
  set V := span column (fun i : {i // i ∈ side} => row i.val)
  rw [normal]
  apply V.smul_mem
  apply V.sum_mem
  intro c _
  by_cases inside : c ∈ side
  · apply V.smul_mem
    rw [read]
    exact values_mem_span column (fun i : {i // i ∈ side} => row i.val) ⟨c, inside⟩
  · rw [zero c inside, zero_smul]
    exact V.zero_mem

/-- Two equally sized Hadamard row sets have equal span if a translate
of the first has no pairings outside the second. -/
theorem shifted_span_eq_of_support (column : Fin q → AddChar G ℂ)
    (left right : Fin q → G)
    (H₁ H₂ : Matrix (Fin q) (Fin q) ℂ) (first : H₁.IsHadamard) (second : H₂.IsHadamard)
    (positive : 0 < q)
    (leftRead : ∀ i, H₁ i = values column (left i))
    (rightRead : ∀ i, H₂ i = values column (right i))
    (A B : Finset (Fin q)) (count : A.card = B.card) (g : G)
    (support : ∀ a ∈ A, ∀ b ∉ B, pairing H₂ b (values column (g + left a)) = 0) :
    span column (fun a : {a // a ∈ A} => g + left a.val) =
      span column (fun b : {b // b ∈ B} => right b.val) := by
  have inclusion : span column (fun a : {a // a ∈ A} => g + left a.val) ≤
      span column (fun b : {b // b ∈ B} => right b.val) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact mem_span_of_pairing_eq_zero column right H₂ second positive rightRead B _ (support a.val a.property)
  have nonzero : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
    simpa only [Fintype.card_fin] using (Nat.cast_ne_zero.mpr positive.ne' : (q : ℂ) ≠ 0)
  have leftIndependent : LinearIndependent ℂ (fun a : {a // a ∈ A} => values column (g + left a.val)) := by
    have before : LinearIndependent ℂ (fun a : {a // a ∈ A} => H₁ a.val) :=
      (H₁.linearIndependent_rows_of_det_ne_zero (first.det_ne_zero nonzero)).comp
        Subtype.val Subtype.val_injective
    have after := before.map' (shift column g)
      (LinearMap.ker_eq_bot.mpr (shift_injective column g))
    have shifted : (shift column g : (Fin q → ℂ) → (Fin q → ℂ)) ∘
        (fun a : {a // a ∈ A} => H₁ a.val) = (fun a => values column (g + left a.val)) := by
      funext a
      simp only [Function.comp_apply, leftRead, shift_values]
    rwa [shifted] at after
  have rightIndependent : LinearIndependent ℂ (fun b : {b // b ∈ B} => values column (right b.val)) := by
    have before : LinearIndependent ℂ (fun b : {b // b ∈ B} => H₂ b.val) :=
      (H₂.linearIndependent_rows_of_det_ne_zero (second.det_ne_zero nonzero)).comp
        Subtype.val Subtype.val_injective
    simpa only [rightRead] using before
  apply Submodule.eq_of_le_of_finrank_le inclusion
  have aRank := finrank_span_eq_card leftIndependent
  have bRank := finrank_span_eq_card rightIndependent
  change Module.finrank ℂ (span column (fun a : {a // a ∈ A} => g + left a.val)) = _ at aRank
  change Module.finrank ℂ (span column (fun b : {b // b ∈ B} => right b.val)) = _ at bRank
  simp only [aRank, bRank, Fintype.card_coe, count, le_refl]

end SymPlGH.TwoSorted.CharacterRows
