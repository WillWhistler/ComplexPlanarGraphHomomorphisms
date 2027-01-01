module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotUniformMerge

/-!
# The uniform families are closed under the operations of the transports (Lemma 13.19)

Lemmas 13.19 and 13.25 (the tensor rules of opened maps, the second branch moved past `F(Y)` by `χ_Y`),
Lemma 13.19 (the right action of a position on an opening).

* `slotEval_star`: the adjoint of an evaluation at the readings of the slots of `c` is an evaluation of one polynomial
  for every `c`;
* `UniformSpan.mul`, `UniformSpan.conjTranspose`, `UniformSpan.submatrix`, `UniformSpan.rtensor`: the uniform
  families are closed under products, adjoints, reindexing of the second factor and the right tensor rule;
* `passConj_slotEval_uniform`, `UniformSpan.ltensor`: **the left tensor rule keeps the uniform families**: a reading
  moved past a carrier by the passage of the reference is a sum of readings at the same slot beside the blocks of the
  passage, the same for every slot (Lemma 13.19).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {F : CodeFamily Bool} {O : OuterOpening F} {J : Type} [Fintype J] [DecidableEq J]
  {Ya Yb Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yc] [DecidableEq Yc]

variable (F O J) in
/-- **The adjoint of an evaluation at the readings of the slots is an evaluation**, of one polynomial for every `c`. -/
theorem slotEval_star (p : FreeAlgebra ℂ (SlotGen F J)) :
    ∃ p' : FreeAlgebra ℂ (SlotGen F J), ∀ c, star (slotEval F O J c p) = slotEval F O J c p' := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨algebraMap ℂ _ (star r), fun c => ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes, algebraMap_star_comm]
  | grade1 g =>
    refine ⟨FreeAlgebra.ι ℂ (g.1, !g.2), fun c => ?_⟩
    simp only [slotEval, FreeAlgebra.lift_ι_apply, slotGenReading]
    obtain ⟨g1, b⟩ := g
    cases b
    · rfl
    · simp only [Bool.not_true, Bool.cond_true, Bool.cond_false, star_star]
  | mul a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨b' * a', fun c => by rw [map_mul, star_mul, ha', hb', map_mul]⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', fun c => by rw [map_add, star_add, ha', hb', map_add]⟩

/-- Every free algebra element in the slot generators gives a member of the uniform span. -/
theorem uniform_gen_mem (p : FreeAlgebra ℂ (SlotGen F J)) (M : Matrix Yb Ya ℂ) :
    (fun c => slotEval F O J c p ⊗ₖ M) ∈ UniformSpan F O J Ya Yb :=
  Submodule.subset_span ⟨p, M, rfl⟩

/-- An induction principle for the uniform families. -/
theorem UniformSpan.induction {p : (X : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ) →
    X ∈ UniformSpan F O J Ya Yb → Prop}
    (gen : ∀ q M, p (fun c => slotEval F O J c q ⊗ₖ M) (uniform_gen_mem q M))
    (zero : p 0 (zero_mem _))
    (add : ∀ X Z hX hZ, p X hX → p Z hZ → p (X + Z) (add_mem hX hZ))
    (smul : ∀ (r : ℂ) X hX, p X hX → p (r • X) (Submodule.smul_mem _ r hX))
    {X : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ} (hX : X ∈ UniformSpan F O J Ya Yb) :
    p X hX := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, M, rfl⟩ := hx
    exact gen q M
  | zero => exact zero
  | add x z hx hz px pz => exact add x z hx hz px pz
  | smul r x hx px => exact smul r x hx px

/-- **The uniform families are closed under products.** -/
theorem UniformSpan.mul {X : (J → PositionPair F O) → Matrix (Fin O.k × Yc) (Fin O.k × Yb) ℂ}
    {Z : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ}
    (hX : X ∈ UniformSpan F O J Yb Yc) (hZ : Z ∈ UniformSpan F O J Ya Yb) :
    (fun c => X c * Z c) ∈ UniformSpan F O J Ya Yc := by
  induction hX using UniformSpan.induction with
  | gen q M =>
    induction hZ using UniformSpan.induction with
    | gen q' N =>
      have e : (fun c => (slotEval F O J c q ⊗ₖ M) * (slotEval F O J c q' ⊗ₖ N)) =
          fun c => slotEval F O J c (q * q') ⊗ₖ (M * N) := by
        funext c
        rw [← mul_kronecker_mul, map_mul]
      rw [e]
      exact uniform_gen_mem _ _
    | zero =>
      have e : (fun c => (slotEval F O J c q ⊗ₖ M) * (0 : (J → PositionPair F O) →
          Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ) c) = 0 := by
        funext c; simp
      rw [e]; exact zero_mem _
    | add Z₁ Z₂ _ _ h₁ h₂ =>
      have e : (fun c => (slotEval F O J c q ⊗ₖ M) * (Z₁ + Z₂) c) =
          (fun c => (slotEval F O J c q ⊗ₖ M) * Z₁ c) + (fun c => (slotEval F O J c q ⊗ₖ M) * Z₂ c) := by
        funext c; simp [Matrix.mul_add]
      rw [e]; exact add_mem h₁ h₂
    | smul r Z _ h =>
      have e : (fun c => (slotEval F O J c q ⊗ₖ M) * (r • Z) c) =
          r • (fun c => (slotEval F O J c q ⊗ₖ M) * Z c) := by
        funext c; simp [Matrix.mul_smul]
      rw [e]; exact Submodule.smul_mem _ r h
  | zero =>
    have e : (fun c => (0 : (J → PositionPair F O) → Matrix (Fin O.k × Yc) (Fin O.k × Yb) ℂ) c * Z c) = 0 := by
      funext c; simp
    rw [e]; exact zero_mem _
  | add X₁ X₂ _ _ h₁ h₂ =>
    have e : (fun c => (X₁ + X₂) c * Z c) = (fun c => X₁ c * Z c) + (fun c => X₂ c * Z c) := by
      funext c; simp [Matrix.add_mul]
    rw [e]; exact add_mem h₁ h₂
  | smul r X _ h =>
    have e : (fun c => (r • X) c * Z c) = r • (fun c => X c * Z c) := by
      funext c; simp [Matrix.smul_mul]
    rw [e]; exact Submodule.smul_mem _ r h

/-- **The uniform families are closed under adjoints.** -/
theorem UniformSpan.conjTranspose {X : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ}
    (hX : X ∈ UniformSpan F O J Ya Yb) : (fun c => (X c)ᴴ) ∈ UniformSpan F O J Yb Ya := by
  induction hX using UniformSpan.induction with
  | gen q M =>
    obtain ⟨q', hq'⟩ := slotEval_star F O J q
    have e : (fun c => (slotEval F O J c q ⊗ₖ M)ᴴ) = fun c => slotEval F O J c q' ⊗ₖ Mᴴ := by
      funext c
      rw [conjTranspose_kronecker, ← star_eq_conjTranspose, hq']
    rw [e]; exact uniform_gen_mem _ _
  | zero =>
    have e : (fun c => ((0 : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ) c)ᴴ) = 0 := by
      funext c; simp
    rw [e]; exact zero_mem _
  | add X₁ X₂ _ _ h₁ h₂ =>
    have e : (fun c => ((X₁ + X₂) c)ᴴ) = (fun c => (X₁ c)ᴴ) + (fun c => (X₂ c)ᴴ) := by
      funext c; simp [conjTranspose_add]
    rw [e]; exact add_mem h₁ h₂
  | smul r X _ h =>
    have e : (fun c => ((r • X) c)ᴴ) = star r • (fun c => (X c)ᴴ) := by
      funext c; simp [conjTranspose_smul]
    rw [e]; exact Submodule.smul_mem _ _ h

/-- **The uniform families are closed under reindexing of the second factor.** -/
theorem UniformSpan.submatrix {Ya' Yb' : Type} [Fintype Ya'] [DecidableEq Ya'] [Fintype Yb'] [DecidableEq Yb']
    {X : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ}
    (hX : X ∈ UniformSpan F O J Ya Yb) (eb : Yb' → Yb) (ea : Ya' → Ya) :
    (fun c => (X c).submatrix (Prod.map id eb) (Prod.map id ea)) ∈ UniformSpan F O J Ya' Yb' := by
  induction hX using UniformSpan.induction with
  | gen q M =>
    have e : (fun c => (slotEval F O J c q ⊗ₖ M).submatrix (Prod.map id eb) (Prod.map id ea)) =
        fun c => slotEval F O J c q ⊗ₖ M.submatrix eb ea := by
      funext c; ext ⟨i, y⟩ ⟨i', y'⟩; rfl
    rw [e]; exact uniform_gen_mem _ _
  | zero =>
    have e : (fun c => ((0 : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ) c).submatrix
        (Prod.map id eb) (Prod.map id ea)) = 0 := by
      funext c; rfl
    rw [e]; exact zero_mem _
  | add X₁ X₂ _ _ h₁ h₂ =>
    have e : (fun c => ((X₁ + X₂) c).submatrix (Prod.map id eb) (Prod.map id ea)) =
        (fun c => (X₁ c).submatrix (Prod.map id eb) (Prod.map id ea)) +
          (fun c => (X₂ c).submatrix (Prod.map id eb) (Prod.map id ea)) := by
      funext c; rfl
    rw [e]; exact add_mem h₁ h₂
  | smul r X _ h =>
    have e : (fun c => ((r • X) c).submatrix (Prod.map id eb) (Prod.map id ea)) =
        r • (fun c => (X c).submatrix (Prod.map id eb) (Prod.map id ea)) := by
      funext c; rfl
    rw [e]; exact Submodule.smul_mem _ r h

/-- A uniform family on `K ⊗ Z` beside a matrix on the remaining factor, reassociated. -/
theorem UniformSpan.assoc_kron {Za Zb : Type} [Fintype Za] [DecidableEq Za] [Fintype Zb] [DecidableEq Zb]
    {B : (J → PositionPair F O) → Matrix (Fin O.k × Zb) (Fin O.k × Za) ℂ} (hB : B ∈ UniformSpan F O J Za Zb)
    (M : Matrix Yb Ya ℂ) :
    (fun c => Matrix.of fun (p : Fin O.k × (Zb × Yb)) (p' : Fin O.k × (Za × Ya)) =>
      B c (p.1, p.2.1) (p'.1, p'.2.1) * M p.2.2 p'.2.2) ∈ UniformSpan F O J (Za × Ya) (Zb × Yb) := by
  induction hB using UniformSpan.induction with
  | gen q N =>
    have e : (fun c => Matrix.of fun (p : Fin O.k × (Zb × Yb)) (p' : Fin O.k × (Za × Ya)) =>
        (slotEval F O J c q ⊗ₖ N) (p.1, p.2.1) (p'.1, p'.2.1) * M p.2.2 p'.2.2) =
        fun c => slotEval F O J c q ⊗ₖ (N ⊗ₖ M) := by
      funext c; ext ⟨i, z, y⟩ ⟨i', z', y'⟩
      simp only [of_apply, kroneckerMap_apply]
      ring
    rw [e]; exact uniform_gen_mem _ _
  | zero =>
    have e : (fun c => Matrix.of fun (p : Fin O.k × (Zb × Yb)) (p' : Fin O.k × (Za × Ya)) =>
        (0 : (J → PositionPair F O) → Matrix (Fin O.k × Zb) (Fin O.k × Za) ℂ) c (p.1, p.2.1) (p'.1, p'.2.1) *
          M p.2.2 p'.2.2) = 0 := by
      funext c; ext; simp
    rw [e]; exact zero_mem _
  | add B₁ B₂ _ _ h₁ h₂ =>
    have e : (fun c => Matrix.of fun (p : Fin O.k × (Zb × Yb)) (p' : Fin O.k × (Za × Ya)) =>
        (B₁ + B₂) c (p.1, p.2.1) (p'.1, p'.2.1) * M p.2.2 p'.2.2) =
        (fun c => Matrix.of fun (p : Fin O.k × (Zb × Yb)) (p' : Fin O.k × (Za × Ya)) =>
          B₁ c (p.1, p.2.1) (p'.1, p'.2.1) * M p.2.2 p'.2.2) +
        (fun c => Matrix.of fun (p : Fin O.k × (Zb × Yb)) (p' : Fin O.k × (Za × Ya)) =>
          B₂ c (p.1, p.2.1) (p'.1, p'.2.1) * M p.2.2 p'.2.2) := by
      funext c; ext; simp only [Pi.add_apply, of_apply, Matrix.add_apply]; ring
    rw [e]; exact add_mem h₁ h₂
  | smul r B _ h =>
    have e : (fun c => Matrix.of fun (p : Fin O.k × (Zb × Yb)) (p' : Fin O.k × (Za × Ya)) =>
        (r • B) c (p.1, p.2.1) (p'.1, p'.2.1) * M p.2.2 p'.2.2) =
        r • (fun c => Matrix.of fun (p : Fin O.k × (Zb × Yb)) (p' : Fin O.k × (Za × Ya)) =>
          B c (p.1, p.2.1) (p'.1, p'.2.1) * M p.2.2 p'.2.2) := by
      funext c; ext; simp only [Pi.smul_apply, of_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ r h

/-- **The uniform families are closed under the right tensor rule.** -/
theorem UniformSpan.rtensor (Z : Type) [Fintype Z] [DecidableEq Z]
    {X : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ} (hX : X ∈ UniformSpan F O J Ya Yb) :
    (fun c => Fine.rtensorMat (X c) Z) ∈ UniformSpan F O J (Ya × Z) (Yb × Z) := by
  have e : (fun c => Fine.rtensorMat (X c) Z) = fun c => Matrix.of fun (p : Fin O.k × (Yb × Z))
      (p' : Fin O.k × (Ya × Z)) => X c (p.1, p.2.1) (p'.1, p'.2.1) * (1 : Matrix Z Z ℂ) p.2.2 p'.2.2 := rfl
  rw [e]
  exact UniformSpan.assoc_kron hX 1

section Passage

variable {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier Z)

/-- The constant uniform family. -/
theorem uniform_one : (fun _ => (1 : Matrix (Fin O.k × Ya) (Fin O.k × Ya) ℂ)) ∈ UniformSpan F O J Ya Ya := by
  have e : (fun (c : J → PositionPair F O) => (1 : Matrix (Fin O.k × Ya) (Fin O.k × Ya) ℂ)) =
      fun c => slotEval F O J c 1 ⊗ₖ (1 : Matrix Ya Ya ℂ) := by
    funext c; rw [map_one, one_kronecker_one]
  rw [e]; exact uniform_gen_mem _ _

/-- **The evaluations at the readings of the slots, moved past a carrier, are uniform** (Lemma 13.19). -/
theorem passConj_slotEval_uniform (p : FreeAlgebra ℂ (SlotGen F J)) :
    (fun c => passConj O P (slotEval F O J c p)) ∈ UniformSpan F O J Z Z := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    have e : (fun c => passConj O P (slotEval F O J c (algebraMap ℂ _ r))) =
        r • (fun _ => (1 : Matrix (Fin O.k × Z) (Fin O.k × Z) ℂ)) := by
      funext c
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, passConj_smul, passConj_one]
      rfl
    rw [e]; exact Submodule.smul_mem _ r uniform_one
  | grade1 g =>
    obtain ⟨⟨j, s, y⟩, b⟩ := g
    have base : (fun c => passConj O P (pairSlotReading F O (c j) s y)) ∈ UniformSpan F O J Z Z := by
      have e : (fun c => passConj O P (pairSlotReading F O (c j) s y)) =
          ∑ x : F.X s, fun c => slotEval F O J c (FreeAlgebra.ι ℂ ((j, ⟨s, x⟩), false)) ⊗ₖ
            (passageBlock (P.pass s) y x)ᴴ := by
        funext c
        rw [Finset.sum_apply]
        cases s
        · refine (passConj_reading P false (c j).1 y).trans (Finset.sum_congr rfl fun x _ => ?_)
          simp only [slotEval, FreeAlgebra.lift_ι_apply, slotGenReading, Bool.cond_false]
          rfl
        · refine (passConj_reading P true (c j).2 y).trans (Finset.sum_congr rfl fun x _ => ?_)
          simp only [slotEval, FreeAlgebra.lift_ι_apply, slotGenReading, Bool.cond_false]
          rfl
      rw [e]
      exact Submodule.sum_mem _ fun x _ => uniform_gen_mem _ _
    cases b
    · have e : (fun c => passConj O P (slotEval F O J c (FreeAlgebra.ι ℂ ((j, ⟨s, y⟩), false)))) =
          fun c => passConj O P (pairSlotReading F O (c j) s y) := by
        funext c
        simp only [slotEval, FreeAlgebra.lift_ι_apply, slotGenReading, Bool.cond_false]
      rw [e]; exact base
    · have e : (fun c => passConj O P (slotEval F O J c (FreeAlgebra.ι ℂ ((j, ⟨s, y⟩), true)))) =
          fun c => (passConj O P (pairSlotReading F O (c j) s y))ᴴ := by
        funext c
        simp only [slotEval, FreeAlgebra.lift_ι_apply, slotGenReading, Bool.cond_true]
        rw [passConj_star, star_eq_conjTranspose]
      rw [e]
      exact UniformSpan.conjTranspose base
  | mul a b ha hb =>
    have e : (fun c => passConj O P (slotEval F O J c (a * b))) =
        fun c => passConj O P (slotEval F O J c a) * passConj O P (slotEval F O J c b) := by
      funext c; rw [map_mul, passConj_mul]
    rw [e]; exact UniformSpan.mul ha hb
  | add a b ha hb =>
    have e : (fun c => passConj O P (slotEval F O J c (a + b))) =
        (fun c => passConj O P (slotEval F O J c a)) + (fun c => passConj O P (slotEval F O J c b)) := by
      funext c; rw [map_add, passConj_add]; rfl
    rw [e]; exact add_mem ha hb

/-- **The left tensor rule keeps the uniform families.** -/
theorem UniformSpan.ltensor {X : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ}
    (hX : X ∈ UniformSpan F O J Ya Yb) :
    (fun c => Fine.ltensorMat (O.pass P) (X c)) ∈ UniformSpan F O J (Z × Ya) (Z × Yb) := by
  induction hX using UniformSpan.induction with
  | gen q M =>
    have e : (fun c => Fine.ltensorMat (O.pass P) (slotEval F O J c q ⊗ₖ M)) =
        fun c => Matrix.of fun (p : Fin O.k × (Z × Yb)) (p' : Fin O.k × (Z × Ya)) =>
          passConj O P (slotEval F O J c q) (p.1, p.2.1) (p'.1, p'.2.1) * M p.2.2 p'.2.2 := by
      funext c; exact ltensorMat_kron P _ M
    rw [e]
    exact UniformSpan.assoc_kron (passConj_slotEval_uniform P q) M
  | zero =>
    have e : (fun c => Fine.ltensorMat (O.pass P)
        ((0 : (J → PositionPair F O) → Matrix (Fin O.k × Yb) (Fin O.k × Ya) ℂ) c)) = 0 := by
      funext c
      show Fine.ltensorMat (O.pass P) 0 = 0
      unfold Fine.ltensorMat
      rw [kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
    rw [e]; exact zero_mem _
  | add X₁ X₂ _ _ h₁ h₂ =>
    have e : (fun c => Fine.ltensorMat (O.pass P) ((X₁ + X₂) c)) =
        (fun c => Fine.ltensorMat (O.pass P) (X₁ c)) + (fun c => Fine.ltensorMat (O.pass P) (X₂ c)) := by
      funext c
      show Fine.ltensorMat (O.pass P) (X₁ c + X₂ c) = _
      unfold Fine.ltensorMat
      rw [kronecker_add, Matrix.mul_add, Matrix.add_mul]
      rfl
    rw [e]; exact add_mem h₁ h₂
  | smul r X _ h =>
    have e : (fun c => Fine.ltensorMat (O.pass P) ((r • X) c)) =
        r • (fun c => Fine.ltensorMat (O.pass P) (X c)) := by
      funext c
      show Fine.ltensorMat (O.pass P) (r • X c) = _
      unfold Fine.ltensorMat
      rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    rw [e]; exact Submodule.smul_mem _ r h

end Passage

end SymPlGH.Evaluation.Odd
