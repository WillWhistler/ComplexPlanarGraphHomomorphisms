module

public import SymPlGH.Paper.Section15GradeZeroNumberedProj
public import SymPlGH.Paper.Section15GradeZeroCarry
public import SymPlGH.Paper.Section15GradeZeroNumberedLabels
public import SymPlGH.Paper.Section15GradeZeroShiftLetters

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31, the step "total grade zero": the string shifts the index by its total grade

With the numbering adjoined at a component, let the letters of a string of the side `b` satisfy the step
"a letter shifts the index" (`LetterShiftAt`): for the numbered part `Θ_γ` of the letter,
`Σ_c (1 ⊗ S_{c,e}) C(Γ(δ,c)) Θ_γ = (Γ(δ ± γ, e) ⊗ 1) Θ_γ` on the component, `C` the carrying of a number
across the letter, a dual letter counting with the negative of its number. Then for every string `X` of
the side and their duals and its numbered parts `Π_γ(X)` of total grade `γ`,
`(1 ⊗ S^X_{0,e}) Π_γ(X) = (Γ(γ,e) ⊗ 1) Π_γ(X)` on the component (`string_shift_cut`).

* `liftTail`, `liftY`: a map of `K ⊗ D` beside the identity, or beside a map, of the tail.
* `RightBlocks`: the maps of `K ⊗ T` whose number blocks commute, carried across the letter, with a map `Θ`.
* `numParts`: the numbered parts of a string of total grade `γ`, the later letters on the left.
* `numParts_cons`: the parts of `l X` are the parts of `X` carried across `l`, times the parts of `l`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Lifts

variable {K Z T : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

/-- A map of `K ⊗ Z` beside a map `Y` of the tail, on `K ⊗ (Z ⊗ T)`. -/
def liftY (M : Matrix (K × Z) (K × Z) ℂ) (Y : Matrix T T ℂ) : Matrix (K × (Z × T)) (K × (Z × T)) ℂ :=
  Matrix.of fun p q => M (p.1, p.2.1) (q.1, q.2.1) * Y p.2.2 q.2.2

/-- A map of `K ⊗ Z` beside the identity of the tail. -/
abbrev liftTail (M : Matrix (K × Z) (K × Z) ℂ) : Matrix (K × (Z × T)) (K × (Z × T)) ℂ :=
  liftY M (1 : Matrix T T ℂ)

theorem liftY_mul (M N : Matrix (K × Z) (K × Z) ℂ) (Y Y' : Matrix T T ℂ) :
    liftY M Y * liftY N Y' = liftY (M * N) (Y * Y') := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [liftY, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  ring

theorem liftY_add (M N : Matrix (K × Z) (K × Z) ℂ) (Y : Matrix T T ℂ) :
    liftY M Y + liftY N Y = liftY (M + N) Y := by
  ext p q; simp only [liftY, Matrix.add_apply, Matrix.of_apply]; ring

theorem liftY_smul (a : ℂ) (M : Matrix (K × Z) (K × Z) ℂ) (Y : Matrix T T ℂ) :
    a • liftY M Y = liftY (a • M) Y := by
  ext p q; simp only [liftY, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring

theorem liftY_sum {ι : Type} (s : Finset ι) (M : ι → Matrix (K × Z) (K × Z) ℂ) (Y : Matrix T T ℂ) :
    ∑ i ∈ s, liftY (M i) Y = liftY (∑ i ∈ s, M i) Y := by
  ext p q; simp only [liftY, Matrix.sum_apply, Matrix.of_apply, Finset.sum_mul]

theorem liftTail_one : (liftTail (1 : Matrix (K × Z) (K × Z) ℂ) : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) = 1 := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [liftY, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : k₁ = k₂ <;> by_cases h2 : z = z' <;> by_cases h3 : u = u' <;> simp [h1, h2, h3]

theorem liftTail_kron (W : Matrix K K ℂ) (A : Matrix Z Z ℂ) :
    (liftTail (W ⊗ₖ A) : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) = W ⊗ₖ (A ⊗ₖ (1 : Matrix T T ℂ)) := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  simp only [liftY, Matrix.of_apply, kroneckerMap_apply]
  ring

theorem carryAcross_kron (Pn : Matrix (Z × K) (K × Z) ℂ) (W : Matrix K K ℂ) (Y : Matrix T T ℂ) :
    carryAcross Pn (W ⊗ₖ Y) = liftY (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) Y := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  rw [carryAcross_kron_apply]
  rfl

/-- The number block of a map of `K ⊗ T` at the tail entries `u`, `u'`. -/
def tailBlock (A : Matrix (K × T) (K × T) ℂ) (u u' : T) : Matrix K K ℂ := Matrix.of fun k k' => A (k, u) (k', u')

/-- **The maps whose number blocks, carried across the letter, commute with `Θ`.** -/
def RightBlocks (Pn : Matrix (Z × K) (K × Z) ℂ) (Θ : Matrix (K × Z) (K × Z) ℂ) (A : Matrix (K × T) (K × T) ℂ) :
    Prop :=
  ∀ u u', Θ * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u') * Pn) =
    (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u') * Pn) * Θ

theorem carryAcross_apply_block (Pn : Matrix (Z × K) (K × Z) ℂ) (A : Matrix (K × T) (K × T) ℂ)
    (k₁ k₂ : K) (z z' : Z) (u u' : T) :
    carryAcross Pn A (k₁, (z, u)) (k₂, (z', u')) =
      (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u') * Pn) (k₁, z) (k₂, z') := by
  rw [carryAcross_apply, conj_one_kron_apply]
  rfl

/-- **A map with commuting blocks, carried across the letter, commutes with `Θ` beside the tail.** -/
theorem RightBlocks.carry_comm {Pn : Matrix (Z × K) (K × Z) ℂ} {Θ : Matrix (K × Z) (K × Z) ℂ}
    {A : Matrix (K × T) (K × T) ℂ} (hA : RightBlocks Pn Θ A) :
    carryAcross Pn A * liftTail Θ = liftTail Θ * carryAcross Pn A := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  have h := congrFun (congrFun (hA u u') (k₁, z)) (k₂, z')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftY, Matrix.of_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, carryAcross_apply_block] at h ⊢
  rw [h]

variable {Pn : Matrix (Z × K) (K × Z) ℂ} {Θ : Matrix (K × Z) (K × Z) ℂ}

theorem tailBlock_mul (A B : Matrix (K × T) (K × T) ℂ) (u u' : T) :
    tailBlock (A * B) u u' = ∑ u₁, tailBlock A u u₁ * tailBlock B u₁ u' := by
  ext k k'
  simp only [tailBlock, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

theorem conj_mul (hco : Pn * Pnᴴ = 1) (W W' : Matrix K K ℂ) :
    Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (W * W')) * Pn =
      (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W') * Pn) := by
  have e : (1 : Matrix Z Z ℂ) ⊗ₖ (W * W') = ((1 : Matrix Z Z ℂ) ⊗ₖ W) * ((1 : Matrix Z Z ℂ) ⊗ₖ W') := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pn Pnᴴ, hco, Matrix.one_mul]

theorem conj_sum {ι : Type} (s : Finset ι) (W : ι → Matrix K K ℂ) :
    Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ (∑ i ∈ s, W i)) * Pn = ∑ i ∈ s, Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W i) * Pn := by
  rw [sum_kronecker_right', Matrix.mul_sum, Matrix.sum_mul]

theorem RightBlocks.mul (hco : Pn * Pnᴴ = 1) {A B : Matrix (K × T) (K × T) ℂ} (hA : RightBlocks Pn Θ A)
    (hB : RightBlocks Pn Θ B) : RightBlocks Pn Θ (A * B) := by
  intro u u'
  rw [tailBlock_mul, conj_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [conj_mul hco, ← Matrix.mul_assoc, hA u u₁, Matrix.mul_assoc, hB u₁ u']
  simp only [Matrix.mul_assoc]

theorem RightBlocks.add {A B : Matrix (K × T) (K × T) ℂ} (hA : RightBlocks Pn Θ A) (hB : RightBlocks Pn Θ B) :
    RightBlocks Pn Θ (A + B) := by
  intro u u'
  have e : tailBlock (A + B) u u' = tailBlock A u u' + tailBlock B u u' := by ext; rfl
  rw [e, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, hA, hB]

theorem RightBlocks.smul (a : ℂ) {A : Matrix (K × T) (K × T) ℂ} (hA : RightBlocks Pn Θ A) :
    RightBlocks Pn Θ (a • A) := by
  intro u u'
  have e : tailBlock (a • A) u u' = a • tailBlock A u u' := by ext; rfl
  rw [e, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hA]

theorem RightBlocks.zero : RightBlocks Pn Θ (0 : Matrix (K × T) (K × T) ℂ) := by
  have h := RightBlocks.smul (Pn := Pn) (Θ := Θ) (T := T) 0 (A := 0) (fun u u' => by
    have e : tailBlock (0 : Matrix (K × T) (K × T) ℂ) u u' = 0 := by ext; rfl
    rw [e, Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul])
  rwa [zero_smul] at h

theorem RightBlocks.sum {ι : Type} (s : Finset ι) {A : ι → Matrix (K × T) (K × T) ℂ}
    (hA : ∀ i ∈ s, RightBlocks Pn Θ (A i)) : RightBlocks Pn Θ (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RightBlocks.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

theorem RightBlocks.one (hiso : Pnᴴ * Pn = 1) : RightBlocks Pn Θ (1 : Matrix (K × T) (K × T) ℂ) := by
  intro u u'
  have e : tailBlock (1 : Matrix (K × T) (K × T) ℂ) u u' = if u = u' then 1 else 0 := by
    ext k k'
    simp only [tailBlock, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h2 : u = u'
    · subst h2; simp [Matrix.one_apply]
    · simp [h2]
  rw [e]
  split_ifs
  · rw [Matrix.one_kronecker_one, Matrix.mul_one, hiso, Matrix.mul_one, Matrix.one_mul]
  · rw [Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]

theorem RightBlocks.kron {W : Matrix K K ℂ} (Y : Matrix T T ℂ)
    (hW : Θ * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) = (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) * Θ) :
    RightBlocks Pn Θ (W ⊗ₖ Y) := by
  intro u u'
  have e : tailBlock (W ⊗ₖ Y) u u' = Y u u' • W := by
    ext k k'; simp [tailBlock, kroneckerMap_apply, mul_comm]
  rw [e, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hW]

/-! ### Blocks commuting on a projection -/

/-- **The maps whose carried number blocks commute with `Θ` on the projection `V₂`**, and commute with `V₂`. -/
def RightBlocksOn (Pn : Matrix (Z × K) (K × Z) ℂ) (Θ V₂ : Matrix (K × Z) (K × Z) ℂ) (A : Matrix (K × T) (K × T) ℂ) :
    Prop :=
  ∀ u u', V₂ * (Θ * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u') * Pn)) =
      V₂ * ((Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u') * Pn) * Θ) ∧
    V₂ * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u') * Pn) = (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u') * Pn) * V₂

theorem liftTail_mul_apply (V₂ : Matrix (K × Z) (K × Z) ℂ) (M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ)
    (k₁ k₂ : K) (z z' : Z) (u u' : T) :
    ((liftTail V₂ : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) * M) (k₁, (z, u)) (k₂, (z', u')) =
      ∑ k, ∑ w, V₂ (k₁, z) (k, w) * M (k, (w, u)) (k₂, (z', u')) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftY, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem carry_mul_liftT_apply (Pn : Matrix (Z × K) (K × Z) ℂ) (A : Matrix (K × T) (K × T) ℂ)
    (Θ : Matrix (K × Z) (K × Z) ℂ) (k₁ k₂ : K) (z z' : Z) (u u' : T) :
    (carryAcross Pn A * (liftTail Θ : Matrix (K × (Z × T)) (K × (Z × T)) ℂ)) (k₁, (z, u)) (k₂, (z', u')) =
      ((Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u') * Pn) * Θ) (k₁, z) (k₂, z') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftY, Matrix.of_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, carryAcross_apply_block]

theorem liftTail_mul_carry_apply (Pn : Matrix (Z × K) (K × Z) ℂ) (A : Matrix (K × T) (K × T) ℂ)
    (Θ : Matrix (K × Z) (K × Z) ℂ) (k₁ k₂ : K) (z z' : Z) (u u' : T) :
    ((liftTail Θ : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) * carryAcross Pn A) (k₁, (z, u)) (k₂, (z', u')) =
      (Θ * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u') * Pn)) (k₁, z) (k₂, z') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftY, Matrix.of_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, carryAcross_apply_block]

/-- **A map with blocks commuting on `V₂`, carried across the letter, commutes with `Θ` on `V₂`.** -/
theorem RightBlocksOn.carry_comm {Pn : Matrix (Z × K) (K × Z) ℂ} {Θ V₂ : Matrix (K × Z) (K × Z) ℂ}
    {A : Matrix (K × T) (K × T) ℂ} (hA : RightBlocksOn Pn Θ V₂ A) :
    (liftTail V₂ : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) * (carryAcross Pn A * liftTail Θ) =
      liftTail V₂ * (liftTail Θ * carryAcross Pn A) := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  rw [liftTail_mul_apply, liftTail_mul_apply]
  simp only [carry_mul_liftT_apply, liftTail_mul_carry_apply]
  have h := congrFun (congrFun (hA u u').1 (k₁, z)) (k₂, z')
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h.symm

theorem RightBlocksOn.mul {Pn : Matrix (Z × K) (K × Z) ℂ} {Θ V₂ : Matrix (K × Z) (K × Z) ℂ}
    (hco : Pn * Pnᴴ = 1) {A B : Matrix (K × T) (K × T) ℂ} (hA : RightBlocksOn Pn Θ V₂ A)
    (hB : RightBlocksOn Pn Θ V₂ B) : RightBlocksOn Pn Θ V₂ (A * B) := by
  intro u u'
  have key : ∀ u₁, V₂ * (Θ * ((Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u₁) * Pn) *
        (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock B u₁ u') * Pn))) =
      V₂ * ((Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u₁) * Pn) *
        (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock B u₁ u') * Pn) * Θ) ∧
      V₂ * ((Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u₁) * Pn) *
        (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock B u₁ u') * Pn)) =
      (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u₁) * Pn) *
        (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock B u₁ u') * Pn) * V₂ := by
    intro u₁
    obtain ⟨a1, a2⟩ := hA u u₁
    obtain ⟨b1, b2⟩ := hB u₁ u'
    generalize Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock A u u₁) * Pn = XA at a1 a2 ⊢
    generalize Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ tailBlock B u₁ u') * Pn = XB at b1 b2 ⊢
    refine ⟨?_, ?_⟩
    · calc V₂ * (Θ * (XA * XB)) = (V₂ * (Θ * XA)) * XB := by simp only [Matrix.mul_assoc]
        _ = (V₂ * (XA * Θ)) * XB := by rw [a1]
        _ = XA * (V₂ * (Θ * XB)) := by rw [← Matrix.mul_assoc V₂ XA Θ, a2]; simp only [Matrix.mul_assoc]
        _ = XA * (V₂ * (XB * Θ)) := by rw [b1]
        _ = V₂ * (XA * XB * Θ) := by rw [← Matrix.mul_assoc XA V₂, ← a2]; simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, a2, Matrix.mul_assoc, b2, Matrix.mul_assoc]
  rw [tailBlock_mul, conj_sum]
  simp only [conj_mul hco]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun u₁ _ => (key u₁).1
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun u₁ _ => (key u₁).2

theorem RightBlocksOn.add {Pn : Matrix (Z × K) (K × Z) ℂ} {Θ V₂ : Matrix (K × Z) (K × Z) ℂ}
    {A B : Matrix (K × T) (K × T) ℂ} (hA : RightBlocksOn Pn Θ V₂ A) (hB : RightBlocksOn Pn Θ V₂ B) :
    RightBlocksOn Pn Θ V₂ (A + B) := by
  intro u u'
  have e : tailBlock (A + B) u u' = tailBlock A u u' + tailBlock B u u' := by ext; rfl
  rw [e, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, (hA u u').1, (hB u u').1]
  · rw [Matrix.mul_add, Matrix.add_mul, (hA u u').2, (hB u u').2]

theorem RightBlocksOn.zero {Pn : Matrix (Z × K) (K × Z) ℂ} {Θ V₂ : Matrix (K × Z) (K × Z) ℂ} :
    RightBlocksOn Pn Θ V₂ (0 : Matrix (K × T) (K × T) ℂ) := by
  intro u u'
  have e : tailBlock (0 : Matrix (K × T) (K × T) ℂ) u u' = 0 := by ext; rfl
  rw [e, Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
  simp

theorem RightBlocksOn.sum {Pn : Matrix (Z × K) (K × Z) ℂ} {Θ V₂ : Matrix (K × Z) (K × Z) ℂ} {ι : Type}
    (s : Finset ι) {A : ι → Matrix (K × T) (K × T) ℂ} (hA : ∀ i ∈ s, RightBlocksOn Pn Θ V₂ (A i)) :
    RightBlocksOn Pn Θ V₂ (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RightBlocksOn.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

theorem RightBlocksOn.one {Pn : Matrix (Z × K) (K × Z) ℂ} {Θ V₂ : Matrix (K × Z) (K × Z) ℂ}
    (hiso : Pnᴴ * Pn = 1) : RightBlocksOn Pn Θ V₂ (1 : Matrix (K × T) (K × T) ℂ) := by
  intro u u'
  have e : tailBlock (1 : Matrix (K × T) (K × T) ℂ) u u' = if u = u' then 1 else 0 := by
    ext k k'
    simp only [tailBlock, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h2 : u = u'
    · subst h2; simp [Matrix.one_apply]
    · simp [h2]
  rw [e]
  split_ifs
  · simp [hiso]
  · simp

theorem RightBlocksOn.kron {Pn : Matrix (Z × K) (K × Z) ℂ} {Θ V₂ : Matrix (K × Z) (K × Z) ℂ}
    {W : Matrix K K ℂ} (Y : Matrix T T ℂ)
    (hW : V₂ * (Θ * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn)) = V₂ * ((Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) * Θ))
    (hWV : V₂ * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) = (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) * V₂) :
    RightBlocksOn Pn Θ V₂ (W ⊗ₖ Y) := by
  intro u u'
  have e : tailBlock (W ⊗ₖ Y) u u' = Y u u' • W := by
    ext k k'; simp [tailBlock, kroneckerMap_apply, mul_comm]
  rw [e, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hW]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hWV]

end Lifts


section Sums

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype κ] [DecidableEq κ]
  {r Y Y' : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (u : ι → κ → Matrix r r ℂ)

theorem gradeSumM_mul_right : ∀ (w : List (Bool × (κ → Matrix Y Y ℂ)))
    (F : ι → Matrix (r × Y) (r × Y) ℂ) (M : Matrix (r × Y) (r × Y) ℂ) (γ : ι),
    gradeSumM u w (fun g => F g * M) γ = gradeSumM u w F γ * M
  | [], _, _, _ => rfl
  | l :: w, F, M, γ => by
    show gradeSumM u w _ γ = gradeSumM u w _ γ * M
    rw [← gradeSumM_mul_right w]
    congr 1
    funext g
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by rw [Matrix.mul_assoc]

theorem gradeSumM_shift : ∀ (w : List (Bool × (κ → Matrix Y Y ℂ))) (F : ι → Matrix (r × Y) (r × Y) ℂ) (a γ : ι),
    gradeSumM u w (fun g => F (g - a)) γ = gradeSumM u w F (γ - a)
  | [], _, _, _ => rfl
  | l :: w, F, a, γ => by
    show gradeSumM u w _ γ = gradeSumM u w _ (γ - a)
    rw [← gradeSumM_shift w _ a γ]
    congr 1
    funext g
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 2
    split_ifs <;> abel

/-- **The sums over the numbers commute with a homomorphism** that carries the numbered parts of one word
to those of another with the same dual flags. -/
theorem gradeSumM_hom (Φ : Matrix (r × Y) (r × Y) ℂ → Matrix (r × Y') (r × Y') ℂ)
    (hmul : ∀ A B, Φ (A * B) = Φ A * Φ B) (hadd : ∀ A B, Φ (A + B) = Φ A + Φ B) (hzero : Φ 0 = 0) :
    ∀ (w : List (Bool × (κ → Matrix Y Y ℂ))) (w' : List (Bool × (κ → Matrix Y' Y' ℂ))),
      List.Forall₂ (fun l l' => l.1 = l'.1 ∧ ∀ h, Φ (numLetter u l.2 h) = numLetter u l'.2 h) w w' →
      ∀ (F : ι → Matrix (r × Y) (r × Y) ℂ) (γ : ι),
        gradeSumM u w' (fun g => Φ (F g)) γ = Φ (gradeSumM u w F γ)
  | [], [], _, _, _ => rfl
  | l :: w, l' :: w', List.Forall₂.cons ⟨h1, h2⟩ hw, F, γ => by
    show gradeSumM u w' _ γ = Φ (gradeSumM u w _ γ)
    rw [← gradeSumM_hom Φ hmul hadd hzero w w' hw]
    congr 1
    funext g
    have hsum : ∀ (s : Finset ι) (f : ι → Matrix (r × Y) (r × Y) ℂ), Φ (∑ h ∈ s, f h) = ∑ h ∈ s, Φ (f h) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hzero
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hmul, h2, h1]

end Sums

section RightSums

variable {K Z T : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype κ] [DecidableEq κ]
  (u : ι → κ → Matrix K K ℂ) {Pn : Matrix (Z × K) (K × Z) ℂ} {Θ : Matrix (K × Z) (K × Z) ℂ}

theorem RightBlocks.gradeSumM (hco : Pn * Pnᴴ = 1) :
    ∀ (w : List (Bool × (κ → Matrix T T ℂ))), (∀ l ∈ w, ∀ h, RightBlocks Pn Θ (numLetter u l.2 h)) →
      ∀ (F : ι → Matrix (K × T) (K × T) ℂ), (∀ g, RightBlocks Pn Θ (F g)) →
        ∀ γ, RightBlocks Pn Θ (SymPlGH.Paper.Section15Steps.gradeSumM u w F γ)
  | [], _, _, hF, γ => hF γ
  | l :: w, hw, F, hF, γ =>
    RightBlocks.gradeSumM hco w (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')) _
      (fun g => RightBlocks.sum _ fun h _ => (hw l List.mem_cons_self h).mul hco (hF _)) γ

theorem RightBlocksOn.gradeSumM {V₂ : Matrix (K × Z) (K × Z) ℂ} (hco : Pn * Pnᴴ = 1) :
    ∀ (w : List (Bool × (κ → Matrix T T ℂ))), (∀ l ∈ w, ∀ h, RightBlocksOn Pn Θ V₂ (numLetter u l.2 h)) →
      ∀ (F : ι → Matrix (K × T) (K × T) ℂ), (∀ g, RightBlocksOn Pn Θ V₂ (F g)) →
        ∀ γ, RightBlocksOn Pn Θ V₂ (SymPlGH.Paper.Section15Steps.gradeSumM u w F γ)
  | [], _, _, hF, γ => hF γ
  | l :: w, hw, F, hF, γ =>
    RightBlocksOn.gradeSumM hco w (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')) _
      (fun g => RightBlocksOn.sum _ fun h _ => (hw l List.mem_cons_self h).mul hco (hF _)) γ

end RightSums

section Steps

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype κ] [DecidableEq κ]
  {r Y Y' : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The numbered parts of a word with a first letter**: the parts of the rest carried by `Φ`, times the
numbered part `Θ'` of the first letter on the right. -/
theorem gradeSumM_cons_carry (u : ι → κ → Matrix r r ℂ) (Φ : Matrix (r × Y) (r × Y) ℂ → Matrix (r × Y') (r × Y') ℂ)
    (hmul : ∀ A B, Φ (A * B) = Φ A * Φ B) (hadd : ∀ A B, Φ (A + B) = Φ A + Φ B) (hzero : Φ 0 = 0)
    (hone : Φ 1 = 1) (w : List (Bool × (κ → Matrix Y Y ℂ))) (w' : List (Bool × (κ → Matrix Y' Y' ℂ)))
    (hw : List.Forall₂ (fun l l' => l.1 = l'.1 ∧ ∀ h, Φ (numLetter u l.2 h) = numLetter u l'.2 h) w w')
    (Θ' : ι → Matrix (r × Y') (r × Y') ℂ) (du : Bool) (γ : ι) :
    gradeSumM u w' (fun g => ∑ h, Θ' h *
        (if (if du then g + h else g - h) = 0 then (1 : Matrix (r × Y') (r × Y') ℂ) else 0)) γ =
      ∑ h, Φ (gradeSumM u w (fun g => if g = 0 then (1 : Matrix (r × Y) (r × Y) ℂ) else 0)
        (if du then γ + h else γ - h)) * Θ' h := by
  have hΦ : ∀ g' : ι, Φ (if g' = 0 then (1 : Matrix (r × Y) (r × Y) ℂ) else 0) = if g' = 0 then 1 else 0 := by
    intro g'
    split_ifs
    · exact hone
    · exact hzero
  have e1 : (fun g => ∑ h, Θ' h *
      (if (if du then g + h else g - h) = 0 then (1 : Matrix (r × Y') (r × Y') ℂ) else 0)) =
      fun g => ∑ h, Φ (if g - (if du then -h else h) = 0 then (1 : Matrix (r × Y) (r × Y) ℂ) else 0) * Θ' h := by
    funext g
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hΦ]
    have hc : ((if du then g + h else g - h) = 0) ↔ (g - (if du then -h else h) = 0) := by
      cases du <;> simp [sub_neg_eq_add]
    by_cases hz : (if du then g + h else g - h) = 0
    · rw [if_pos hz, if_pos (hc.mp hz), Matrix.mul_one, Matrix.one_mul]
    · rw [if_neg hz, if_neg (fun h' => hz (hc.mpr h')), Matrix.mul_zero, Matrix.zero_mul]
  rw [e1, gradeSumM_sum u Finset.univ w' _ γ]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [gradeSumM_mul_right u w' (fun g => Φ (if g - (if du then -h else h) = 0 then
      (1 : Matrix (r × Y) (r × Y) ℂ) else 0)),
    gradeSumM_shift u w' (fun g' => Φ (if g' = 0 then (1 : Matrix (r × Y) (r × Y) ℂ) else 0)),
    gradeSumM_hom u Φ hmul hadd hzero w w' hw]
  cases du <;> simp [sub_neg_eq_add]

variable {K Z T : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

/-- A map carried across a letter commutes with the projection `Pv ⊗ 1` that the letter passes, when the map
commutes with `Pv`. -/
theorem conj_comm_of_pass (Pn : Matrix (Z × K) (K × Z) ℂ) (Pv W : Matrix K K ℂ) (hco : Pn * Pnᴴ = 1)
    (passV : Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Pv) * Pn = Pv ⊗ₖ (1 : Matrix Z Z ℂ)) (hW : Pv * W = W * Pv) :
    (Pv ⊗ₖ (1 : Matrix Z Z ℂ)) * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) =
      (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W) * Pn) * (Pv ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  have hPP : ∀ M : Matrix (Z × K) (K × Z) ℂ, Pn * (Pnᴴ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hco, Matrix.one_mul]
  rw [← passV]
  simp only [Matrix.mul_assoc, hPP]
  rw [← Matrix.mul_assoc ((1 : Matrix Z Z ℂ) ⊗ₖ Pv), ← Matrix.mul_assoc ((1 : Matrix Z Z ℂ) ⊗ₖ W),
    ← mul_kronecker_mul, ← mul_kronecker_mul, hW]

/-- **The step of the string induction**: if a letter shifts the index (`shift`, with the projection `Pv`
carried across the letter, `passV`, and the numbered parts of the letter commuting with the carried parts of
the tail, `comm`) and the tail shifts the index by its total grade (`ih`), so does the string. -/
theorem string_step (Γ : ι → κ → Matrix K K ℂ) (Pv : Matrix K K ℂ) (Pn : Matrix (Z × K) (K × Z) ℂ)
    (A : κ → κ → Matrix Z Z ℂ) (N : κ → Matrix T T ℂ) (Pt : ι → Matrix (K × T) (K × T) ℂ)
    (Θ : ι → Matrix (K × Z) (K × Z) ℂ) (du : Bool) (hu : Pnᴴ * Pn = 1 ∧ Pn * Pnᴴ = 1)
    (passV : Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Pv) * Pn = Pv ⊗ₖ (1 : Matrix Z Z ℂ))
    (ih : ∀ (γ' : ι) (c' : κ), (Pv ⊗ₖ (1 : Matrix T T ℂ)) * (((1 : Matrix K K ℂ) ⊗ₖ N c') * Pt γ') =
      (Pv ⊗ₖ (1 : Matrix T T ℂ)) * ((Γ γ' c' ⊗ₖ (1 : Matrix T T ℂ)) * Pt γ'))
    (hΓV : ∀ (g : ι) (x : κ), Pv * Γ g x = Γ g x * Pv)
    (comm : ∀ (h γ' : ι), (liftTail (Pv ⊗ₖ (1 : Matrix Z Z ℂ)) : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) *
      (carryAcross Pn (Pt γ') * liftTail (Θ h)) =
      liftTail (Pv ⊗ₖ (1 : Matrix Z Z ℂ)) * (liftTail (Θ h) * carryAcross Pn (Pt γ')))
    (shift : ∀ (δ γ : ι) (e : κ), (Pv ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((∑ c', ((1 : Matrix K K ℂ) ⊗ₖ A c' e) * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Γ δ c') * Pn)) * Θ γ) =
      (Pv ⊗ₖ (1 : Matrix Z Z ℂ)) * ((Γ (if du then δ - γ else δ + γ) e ⊗ₖ (1 : Matrix Z Z ℂ)) * Θ γ))
    (γ : ι) (e : κ) :
    (Pv ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) * (((1 : Matrix K K ℂ) ⊗ₖ ∑ c', A c' e ⊗ₖ N c') *
      ∑ h, carryAcross Pn (Pt (if du then γ + h else γ - h)) * liftTail (Θ h)) =
    (Pv ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) * ((Γ γ e ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) *
      ∑ h, carryAcross Pn (Pt (if du then γ + h else γ - h)) * liftTail (Θ h)) := by
  set V2 : Matrix (K × Z) (K × Z) ℂ := Pv ⊗ₖ (1 : Matrix Z Z ℂ) with hV2
  have hLT : ∀ M M' : Matrix (K × Z) (K × Z) ℂ,
      (liftTail M : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) * liftTail M' = liftTail (M * M') := by
    intro M M'; rw [liftY_mul, Matrix.mul_one]
  have hVC : ∀ (g : ι) (x : κ), V2 * (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Γ g x) * Pn) =
      (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Γ g x) * Pn) * V2 := fun g x =>
    conj_comm_of_pass Pn Pv (Γ g x) hu.2 passV (hΓV g x)
  have hVG : ∀ (g : ι) (x : κ), V2 * (Γ g x ⊗ₖ (1 : Matrix Z Z ℂ)) = (Γ g x ⊗ₖ (1 : Matrix Z Z ℂ)) * V2 := by
    intro g x; rw [hV2, ← mul_kronecker_mul, ← mul_kronecker_mul, hΓV]
  have hPk : (Pv ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) = liftTail V2 := by
    rw [hV2, liftTail_kron, Matrix.one_kronecker_one]
  have hPkc : carryAcross Pn (Pv ⊗ₖ (1 : Matrix T T ℂ)) = liftTail V2 := by
    rw [carryAcross_kron, passV]
  have hΓ : ∀ (g : ι) (x : κ), (Γ g x ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) =
      liftTail (Γ g x ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    intro g x; rw [liftTail_kron, Matrix.one_kronecker_one]
  have hS : ∀ c', (1 : Matrix K K ℂ) ⊗ₖ (A c' e ⊗ₖ N c') =
      liftTail ((1 : Matrix K K ℂ) ⊗ₖ A c' e) * carryAcross Pn ((1 : Matrix K K ℂ) ⊗ₖ N c') := by
    intro c'
    rw [carryAcross_one_kron hu.1, liftTail_kron, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have hV : ∀ c', V2 * ((1 : Matrix K K ℂ) ⊗ₖ A c' e) = ((1 : Matrix K K ℂ) ⊗ₖ A c' e) * V2 := by
    intro c'
    rw [hV2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have term : ∀ (h : ι) (c' : κ),
      (Pv ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) * (liftTail ((1 : Matrix K K ℂ) ⊗ₖ A c' e) *
        carryAcross Pn ((1 : Matrix K K ℂ) ⊗ₖ N c') *
        (carryAcross Pn (Pt (if du then γ + h else γ - h)) * liftTail (Θ h))) =
      liftTail (V2 * (((1 : Matrix K K ℂ) ⊗ₖ A c' e) *
        (Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Γ (if du then γ + h else γ - h) c') * Pn) * Θ h)) *
        carryAcross Pn (Pt (if du then γ + h else γ - h)) := by
    intro h c'
    set γ' := if du then γ + h else γ - h
    set A1 : Matrix (K × Z) (K × Z) ℂ := (1 : Matrix K K ℂ) ⊗ₖ A c' e with hA1
    set C : Matrix (K × Z) (K × Z) ℂ := Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Γ γ' c') * Pn with hCdef
    have hV1 : V2 * A1 = A1 * V2 := hV c'
    have hVC1 : V2 * C = C * V2 := hVC γ' c'
    have hC : carryAcross Pn (Γ γ' c' ⊗ₖ (1 : Matrix T T ℂ)) = liftTail C := by
      rw [carryAcross_kron]
    have e3 : (liftTail (V2 * (A1 * (C * Θ h))) : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) =
        liftTail A1 * (liftTail V2 * (liftTail C * liftTail (Θ h))) := by
      rw [hLT, hLT, hLT, ← Matrix.mul_assoc A1 V2, ← hV1]
      simp only [Matrix.mul_assoc]
    calc (Pv ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) * (liftTail A1 *
          carryAcross Pn ((1 : Matrix K K ℂ) ⊗ₖ N c') * (carryAcross Pn (Pt γ') * liftTail (Θ h)))
        = liftTail A1 * carryAcross Pn ((Pv ⊗ₖ (1 : Matrix T T ℂ)) *
            (((1 : Matrix K K ℂ) ⊗ₖ N c') * Pt γ')) * liftTail (Θ h) := by
          rw [carryAcross_mul hu.2, carryAcross_mul hu.2, hPkc, hPk]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (liftTail V2) (liftTail A1), hLT, hV1, ← hLT]
          simp only [Matrix.mul_assoc]
      _ = liftTail A1 * carryAcross Pn ((Pv ⊗ₖ (1 : Matrix T T ℂ)) *
            ((Γ γ' c' ⊗ₖ (1 : Matrix T T ℂ)) * Pt γ')) * liftTail (Θ h) := by rw [ih]
      _ = _ := by
          rw [carryAcross_mul hu.2, carryAcross_mul hu.2, hPkc, hC]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (liftTail V2) (liftTail C), hLT V2 C, hVC1, ← hLT C V2, Matrix.mul_assoc (liftTail C), comm,
            ← Matrix.mul_assoc (liftTail C) (liftTail V2), hLT C V2, ← hVC1, ← hLT V2 C, Matrix.mul_assoc (liftTail V2), e3]
          simp only [Matrix.mul_assoc]
  simp only [sum_kronecker_right', Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [hS, term]
  rw [← Matrix.sum_mul, liftY_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, shift]
  have hγ : (if du then (if du then γ + h else γ - h) - h else (if du then γ + h else γ - h) + h) = γ := by
    cases du <;> simp
  rw [hγ, hPk, hΓ, ← Matrix.mul_assoc (liftTail V2) (liftTail (Γ γ e ⊗ₖ (1 : Matrix Z Z ℂ))), hLT V2, hVG, ← hLT _ V2,
    Matrix.mul_assoc (liftTail (Γ γ e ⊗ₖ (1 : Matrix Z Z ℂ))), comm, ← Matrix.mul_assoc (liftTail V2) (liftTail (Θ h)),
    hLT V2 (Θ h), ← Matrix.mul_assoc (liftTail (Γ γ e ⊗ₖ (1 : Matrix Z Z ℂ))), hLT,
    ← Matrix.mul_assoc (Γ γ e ⊗ₖ (1 : Matrix Z Z ℂ)) V2, ← hVG, Matrix.mul_assoc]

end Steps

section Cut

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

/-- The numbers of the side `b` at the component against the labels. -/
abbrev cutΓ (γ : CutNum c b) (x : Fin (fineCount d b)) : Matrix (Fin c.k) (Fin c.k) ℂ := cutGamma c b γ x

/-- The passage of the list wire through a letter of the side `b` (a dual letter when `du`). -/
abbrev letterPn (du : Bool) : Matrix (fineWire d b × Fin c.k) (Fin c.k × fineWire d b) ℂ :=
  d.codeFamily.compPass (fineLetterCarrier d (b, du)) c.sort c.R.ι

/-- The numbered part of a letter at the number `h`. -/
abbrev letterTheta (du : Bool) (h : CutNum c b) : Matrix (Fin c.k × fineWire d b) (Fin c.k × fineWire d b) ℂ :=
  numLetter (cutΓ c b) (letterRead d (b, du) b) h

/-- **The step "a letter shifts the index"** at the component, for a letter of the side `b` (a dual letter
when `du`): the list wire passes the projection of the component, the numbered parts of the letter commute
with the numbers carried across it, and
`Σ_c (1 ⊗ S_{c,e}) C(Γ(δ,c)) Θ_γ = (Γ(δ ± γ, e) ⊗ 1) Θ_γ` on the component. -/
structure LetterShiftAt (du : Bool) : Prop where
  passV : (letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ (c.V * c.Vᴴ)) * letterPn c b du =
    (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)
  comm : ∀ (h γ : CutNum c b) (x : Fin (fineCount d b)),
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * (letterTheta c b du h *
      ((letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b γ x) * letterPn c b du)) =
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
      (((letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b γ x) * letterPn c b du) *
        letterTheta c b du h)
  shift : ∀ (δ γ : CutNum c b) (e : Fin (fineCount d b)),
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
        ((∑ c', ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ labelShift d b c' e) *
          ((letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b δ c') *
            letterPn c b du)) * letterTheta c b du γ) =
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
        ((cutΓ c b (if du then δ - γ else δ + γ) e ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          letterTheta c b du γ)

/-- **The numbered parts of total grade `γ` of a string of the side `b`**, the later letters on the left. -/
def numParts (δs : List Bool) (γ : CutNum c b) :
    Matrix (Fin c.k × stringWire d (sideString b δs)) (Fin c.k × stringWire d (sideString b δs)) ℂ :=
  gradeSumM (cutΓ c b) (sideReadWord d (sideString b δs) b δs 0) (fun g => if g = 0 then 1 else 0) γ

theorem letterPn_unitary (du : Bool) : (letterPn c b du)ᴴ * letterPn c b du = 1 ∧
    letterPn c b du * (letterPn c b du)ᴴ = 1 :=
  c.R.compPass_unitary' (fineLetterCarrier d (b, du))

/-- The numbered label of a later letter is the numbered label of the tail carried across the first
letter. -/
theorem carry_numLetter (du : Bool) (δs : List Bool) (kk : ℕ) (h : CutNum c b) :
    carryAcross (letterPn c b du) (numLetter (cutΓ c b) (placeRead d (sideString b δs) kk b) h) =
      numLetter (cutΓ c b) (placeRead d (sideString b (du :: δs)) (kk + 1) b) h := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  have e := numRead_succ d c.R c.full (b, du) (sideString b δs) kk b h k₁ k₂ z z' u u'
  refine Eq.trans ?_ e.symm
  unfold numLetter
  rw [carryAcross_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [carryAcross_kron_apply]
  rfl

theorem sideReadWord_carry (du : Bool) (δs : List Bool) : ∀ (fl : List Bool) (kk : ℕ),
    List.Forall₂ (fun (l : Bool × (Fin (fineCount d b) →
        Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ))
      (l' : Bool × (Fin (fineCount d b) → Matrix (fineWire d b × stringWire d (sideString b δs))
        (fineWire d b × stringWire d (sideString b δs)) ℂ)) =>
      l.1 = l'.1 ∧ ∀ h, carryAcross (letterPn c b du) (numLetter (cutΓ c b) l.2 h) = numLetter (cutΓ c b) l'.2 h)
      (sideReadWord d (sideString b δs) b fl kk) (sideReadWord d (sideString b (du :: δs)) b fl (kk + 1))
  | [], _ => List.Forall₂.nil
  | _ :: fl, kk => List.Forall₂.cons ⟨rfl, fun h => carry_numLetter c b du δs kk h⟩
      (sideReadWord_carry du δs fl (kk + 1))

theorem numLetter_place_zero (du : Bool) (δs : List Bool) (h : CutNum c b) :
    (numLetter (cutΓ c b) (placeRead d (sideString b (du :: δs)) 0 b) h :
        Matrix (Fin c.k × (fineWire d b × stringWire d (sideString b δs)))
          (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) ℂ) =
      liftTail (letterTheta c b du h) := by
  show ∑ x, cutΓ c b h x ⊗ₖ (letterRead d (b, du) b x ⊗ₖ
      (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ)) =
    liftY (∑ x, cutΓ c b h x ⊗ₖ letterRead d (b, du) b x)
      (1 : Matrix (stringWire d (sideString b δs)) (stringWire d (sideString b δs)) ℂ)
  rw [← liftY_sum]
  exact Finset.sum_congr rfl fun x _ => (liftTail_kron _ _).symm

/-- **The numbered parts of `l X`**: the parts of `X` carried across `l`, times the parts of `l`. -/
theorem numParts_cons (du : Bool) (δs : List Bool) (γ : CutNum c b) :
    numParts c b (du :: δs) γ = ∑ h, carryAcross (letterPn c b du)
      (numParts c b δs (if du then γ + h else γ - h)) * liftTail (letterTheta c b du h) := by
  have hu := letterPn_unitary c b du
  have e := gradeSumM_cons_carry (cutΓ c b) (carryAcross (letterPn c b du)) (carryAcross_mul hu.2)
    carryAcross_add carryAcross_zero (carryAcross_one hu.1) _ _ (sideReadWord_carry c b du δs δs 0)
    (fun h => (numLetter (cutΓ c b) (placeRead d (sideString b (du :: δs)) 0 b) h :
        Matrix (Fin c.k × (fineWire d b × stringWire d (sideString b δs)))
          (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) ℂ)) du γ
  refine e.trans (Finset.sum_congr rfl fun h _ => ?_)
  exact congrArg (fun M => carryAcross (letterPn c b du) (numParts c b δs (if du then γ + h else γ - h)) * M)
    (numLetter_place_zero c b du δs h)

/-- The projection of the component beside the string. -/
abbrev cutPk (L : List FineLetter) : Matrix (Fin c.k × stringWire d L) (Fin c.k × stringWire d L) ℂ :=
  (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)

theorem cutΓ_zero_left (e : Fin (fineCount d b)) :
    c.V * c.Vᴴ * cutΓ c b 0 e = if e = d.root b then c.V * c.Vᴴ else 0 := by
  have hz := (cutU_magic c b).zero_row (cutU_zero c b) e
  have hc := cutGamma_comm c b (0 : CutNum c b) e
  have iso : c.Vᴴ * c.V = 1 := c.hV.iso
  have P2 : c.V * c.Vᴴ * (c.V * c.Vᴴ) = c.V * c.Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.Vᴴ, iso, Matrix.one_mul]
  calc c.V * c.Vᴴ * cutΓ c b 0 e = c.V * c.Vᴴ * (c.V * c.Vᴴ * cutGamma c b (0 : CutNum c b) e) := by
        rw [← Matrix.mul_assoc, P2]
    _ = c.V * (c.Vᴴ * cutGamma c b (0 : CutNum c b) e * c.V) * c.Vᴴ := by
        rw [hc]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [show c.Vᴴ * cutGamma c b (0 : CutNum c b) e * c.V = cutU c b 0 e from rfl, hz]
        by_cases he : e = d.root b <;> simp [he]

/-- **The string shifts the index by its total grade** (Lemma 15.31, "total grade zero", with the numbering
adjoined): if every letter of the side satisfies the step "a letter shifts the index" at the component,
then for every string `X` of the side and their duals,
`(1 ⊗ S^X_{0,e}) Π_γ(X) = (Γ(γ,e) ⊗ 1) Π_γ(X)` on the component. -/
theorem string_shift_cut (H : ∀ du, LetterShiftAt c b du) : ∀ (δs : List Bool) (γ : CutNum c b)
    (e : Fin (fineCount d b)),
    cutPk c (sideString b δs) * (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ stringShift d b δs (d.root b) e) *
      numParts c b δs γ) =
    cutPk c (sideString b δs) * ((cutΓ c b γ e ⊗ₖ (1 : Matrix (stringWire d (sideString b δs))
      (stringWire d (sideString b δs)) ℂ)) * numParts c b δs γ)
  | [], γ, e => by
    show cutPk c (sideString b []) * (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (if d.root b = e then
        (1 : Matrix (stringWire d (sideString b [])) (stringWire d (sideString b [])) ℂ) else 0)) *
      (if γ = 0 then (1 : Matrix (Fin c.k × stringWire d (sideString b []))
        (Fin c.k × stringWire d (sideString b [])) ℂ) else 0)) =
      cutPk c (sideString b []) * ((cutΓ c b γ e ⊗ₖ
        (1 : Matrix (stringWire d (sideString b [])) (stringWire d (sideString b [])) ℂ)) *
        (if γ = 0 then (1 : Matrix (Fin c.k × stringWire d (sideString b []))
          (Fin c.k × stringWire d (sideString b [])) ℂ) else 0))
    split_ifs with h1 h2 h2
    · subst h2
      have := cutΓ_zero_left c b e
      rw [if_pos h1.symm] at this
      rw [Matrix.mul_one, Matrix.mul_one, cutPk, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, this,
        Matrix.mul_one]
    · simp only [Matrix.mul_zero]
    · subst h2
      have := cutΓ_zero_left c b e
      rw [if_neg (fun h => h1 h.symm)] at this
      rw [Matrix.kronecker_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, cutPk,
        ← Matrix.mul_kronecker_mul, this, Matrix.zero_kronecker]
    · simp only [Matrix.mul_zero]
  | du :: δs, γ, e => by
    have hu := letterPn_unitary c b du
    have hDV : ∀ (g : CutNum c b) (x : Fin (fineCount d b)),
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          ((letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b g x) * letterPn c b du) =
        ((letterPn c b du)ᴴ * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ cutΓ c b g x) * letterPn c b du) *
          ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) := fun g x =>
      conj_comm_of_pass _ _ _ hu.2 (H du).passV (cutGamma_comm c b g x)
    have hcomm : ∀ (h γ' : CutNum c b),
        (liftTail ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) :
          Matrix (Fin c.k × (fineWire d b × stringWire d (sideString b δs)))
            (Fin c.k × (fineWire d b × stringWire d (sideString b δs))) ℂ) *
          (carryAcross (letterPn c b du) (numParts c b δs γ') * liftTail (letterTheta c b du h)) =
        liftTail ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          (liftTail (letterTheta c b du h) * carryAcross (letterPn c b du) (numParts c b δs γ')) := by
      intro h γ'
      refine RightBlocksOn.carry_comm ?_
      refine RightBlocksOn.gradeSumM (cutΓ c b) hu.2 _ ?_ _ ?_ γ'
      · intro l _ h'
        unfold numLetter
        exact RightBlocksOn.sum _ fun x _ => RightBlocksOn.kron _ ((H du).comm h h' x) (hDV h' x)
      · intro g
        split_ifs
        · exact RightBlocksOn.one hu.1
        · exact RightBlocksOn.zero
    have key := string_step (cutΓ c b) (c.V * c.Vᴴ) (letterPn c b du) (labelShift d b)
      (stringShift d b δs (d.root b)) (numParts c b δs) (letterTheta c b du) du hu (H du).passV
      (string_shift_cut H δs) (fun g x => cutGamma_comm c b g x) hcomm (H du).shift γ e
    rw [numParts_cons]
    exact key

end Cut

end SymPlGH.Paper.Section15Steps
