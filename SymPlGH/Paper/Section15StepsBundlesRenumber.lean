module

public import SymPlGH.Paper.Section15StepsBundlesCoarseFree

/-!
# Section 15.11, group D10: renumbering the lists

A unitary `β : 𝒩_A → 𝒩_B` between two list algebras that carries the product and the unit of the one to those of the
other (`ListIso`) carries every construction over `𝒩_A` to the same construction over `𝒩_B`. The lists of two numbers
of each kind are renumbered so by the passage of the list wires through each other (proofs of Lemmas 15.57 and 15.59:
"the two places that use the first, respectively the second numbers", "write `𝒩 = 𝒪 ⊗ ℛ` with `𝒪` the two numbers of
`c`").

* `ListIso`: `β` is unitary, multiplicative and unital.
* `ListIso.frameProd`, `ListIso.leftMulM`, `ListIso.rightMulM`, `ListIso.coUnit`: `β` carries products, left and right
  multiplications and `m^*(1)`.
* `BimoduleWire.renumber`: a bimodule wire over `𝒩_A`, read over `𝒩_B` through `β`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section ListIso

variable {F : CodeFamily Bool} {N : ℕ} {sA sB : Fin N → Bool}

/-- **A renumbering of the lists**: a unitary `β : 𝒩_A → 𝒩_B` that carries the product and the unit. -/
structure ListIso (β : Matrix (F.Tup sB) (F.Tup sA) ℂ) : Prop where
  iso : βᴴ * β = 1
  coiso : β * βᴴ = 1
  mul : β * F.frameMul sA = F.frameMul sB * (β ⊗ₖ β)
  unit : β *ᵥ F.frameUnit sA = F.frameUnit sB

variable {β : Matrix (F.Tup sB) (F.Tup sA) ℂ} (hβ : ListIso β)

include hβ

theorem ListIso.unit_symm : βᴴ *ᵥ F.frameUnit sB = F.frameUnit sA := by
  rw [← hβ.unit, Matrix.mulVec_mulVec, hβ.iso, Matrix.one_mulVec]

/-- The inverse product law: `β^* m_B = m_A (β^* ⊗ β^*)`. -/
theorem ListIso.mul_symm : βᴴ * F.frameMul sB = F.frameMul sA * (βᴴ ⊗ₖ βᴴ) := by
  have h1 : (β ⊗ₖ β) * (βᴴ ⊗ₖ βᴴ) = 1 := by rw [← mul_kronecker_mul, hβ.coiso, one_kronecker_one]
  calc βᴴ * F.frameMul sB = βᴴ * (F.frameMul sB * ((β ⊗ₖ β) * (βᴴ ⊗ₖ βᴴ))) := by rw [h1, Matrix.mul_one]
    _ = βᴴ * (β * F.frameMul sA) * (βᴴ ⊗ₖ βᴴ) := by rw [hβ.mul]; simp only [Matrix.mul_assoc]
    _ = F.frameMul sA * (βᴴ ⊗ₖ βᴴ) := by rw [← Matrix.mul_assoc, hβ.iso, Matrix.one_mul]

omit hβ in
theorem renum_frameProd_eq_mulVec (s : Fin N → Bool) (x y : F.Tup s → ℂ) :
    F.frameProd s x y = F.frameMul s *ᵥ (fun p => x p.1 * y p.2) := by
  funext z
  simp only [CodeFamily.frameProd, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit hβ in
theorem renum_kron_mulVec_prod {A B C D : Type} [Fintype B] [Fintype D] (U : Matrix A B ℂ) (V : Matrix C D ℂ)
    (x : B → ℂ) (y : D → ℂ) : (U ⊗ₖ V) *ᵥ (fun p => x p.1 * y p.2) = fun p => (U *ᵥ x) p.1 * (V *ᵥ y) p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit hβ in
theorem prodVec_eq_frameProd (s : Fin N → Bool) (x y : F.Tup s → ℂ) :
    SymPlGH.Evaluation.Odd.Codes.prodVec (F.frameMul s) x y = F.frameProd s x y := by
  funext z
  simp only [SymPlGH.Evaluation.Odd.Codes.prodVec, CodeFamily.frameProd]

/-- **`β` is multiplicative.** -/
theorem ListIso.frameProd (x y : F.Tup sA → ℂ) :
    β *ᵥ F.frameProd sA x y = F.frameProd sB (β *ᵥ x) (β *ᵥ y) := by
  rw [renum_frameProd_eq_mulVec, renum_frameProd_eq_mulVec, Matrix.mulVec_mulVec, hβ.mul, ← Matrix.mulVec_mulVec,
    renum_kron_mulVec_prod]

theorem ListIso.frameProd_symm (x y : F.Tup sB → ℂ) :
    βᴴ *ᵥ F.frameProd sB x y = F.frameProd sA (βᴴ *ᵥ x) (βᴴ *ᵥ y) := by
  rw [renum_frameProd_eq_mulVec, renum_frameProd_eq_mulVec, Matrix.mulVec_mulVec, hβ.mul_symm, ← Matrix.mulVec_mulVec,
    renum_kron_mulVec_prod]

omit hβ in
theorem leftMulM_mulVec_frame (s : Fin N → Bool) (w x : F.Tup s → ℂ) :
    leftMulM (F.frameMul s) w *ᵥ x = F.frameProd s w x := by
  funext z
  simp only [leftMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, CodeFamily.frameProd, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **`β` carries the left multiplications**: `β L_η = L_{β η} β`. -/
theorem ListIso.leftMul_conj (η : F.Tup sA → ℂ) :
    β * leftMulM (F.frameMul sA) η = leftMulM (F.frameMul sB) (β *ᵥ η) * β := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    leftMulM_mulVec_frame, leftMulM_mulVec_frame, hβ.frameProd]

theorem ListIso.leftMul_conj_symm (η : F.Tup sB → ℂ) :
    leftMulM (F.frameMul sA) (βᴴ *ᵥ η) = βᴴ * leftMulM (F.frameMul sB) η * β := by
  have h := hβ.leftMul_conj (βᴴ *ᵥ η)
  rw [Matrix.mulVec_mulVec, hβ.coiso, Matrix.one_mulVec] at h
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hβ.iso, Matrix.one_mul]

/-- **`β` carries `m^*(1)`**: `m_B^*(1) = (β ⊗ β) m_A^*(1)`. -/
theorem ListIso.coUnit_eq :
    coUnit (F.frameMul sB) (F.frameUnit sB) = (β ⊗ₖ β) *ᵥ coUnit (F.frameMul sA) (F.frameUnit sA) := by
  have hc : ∀ (s : Fin N → Bool), coUnit (F.frameMul s) (F.frameUnit s) = (F.frameMul s)ᴴ *ᵥ F.frameUnit s := by
    intro s
    funext p
    simp only [coUnit, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  have hms : (F.frameMul sB)ᴴ = (β ⊗ₖ β) * (F.frameMul sA)ᴴ * βᴴ := by
    have e := congrArg Matrix.conjTranspose hβ.mul_symm
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose] at e
    calc (F.frameMul sB)ᴴ = (F.frameMul sB)ᴴ * (β * βᴴ) := by rw [hβ.coiso, Matrix.mul_one]
      _ = ((F.frameMul sB)ᴴ * β) * βᴴ := by rw [Matrix.mul_assoc]
      _ = _ := by rw [e]
  rw [hc, hc, hms, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hβ.unit_symm]

end ListIso

section Renumber

variable {F : CodeFamily Bool} {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}
  (hβ : ListIso β) {X : Type} [Fintype X] [DecidableEq X]

/-- **A bimodule wire over `𝒩_A`, read over `𝒩_B` through `β`**: `η` acts as `β^* η`. -/
def BimoduleWire.renumber (B : BimoduleWire (F.frameMul sA) (F.frameUnit sA) X) :
    BimoduleWire (F.frameMul sB) (F.frameUnit sB) X where
  l η := B.l (βᴴ *ᵥ η)
  r η := B.r (βᴴ *ᵥ η)
  l_add η η' := by rw [Matrix.mulVec_add, B.l_add]
  r_add η η' := by rw [Matrix.mulVec_add, B.r_add]
  l_smul c η := by rw [Matrix.mulVec_smul, B.l_smul]
  r_smul c η := by rw [Matrix.mulVec_smul, B.r_smul]
  l_mul η η' := by
    rw [prodVec_eq_frameProd, hβ.frameProd_symm, ← prodVec_eq_frameProd, B.l_mul]
  r_mul η η' := by
    rw [prodVec_eq_frameProd, hβ.frameProd_symm, ← prodVec_eq_frameProd, B.r_mul]
  l_unit := by rw [hβ.unit_symm, B.l_unit]
  r_unit := by rw [hβ.unit_symm, B.r_unit]
  comm η η' := B.comm _ _
  l_adj η η' h := B.l_adj _ _ (by
    rw [hβ.leftMul_conj_symm, hβ.leftMul_conj_symm, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h,
      Matrix.mul_assoc])
  r_adj η η' h := B.r_adj _ _ (by
    rw [hβ.leftMul_conj_symm, hβ.leftMul_conj_symm, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h,
      Matrix.mul_assoc])

end Renumber

section Strings

theorem framePassage_mul_adj' {F : CodeFamily Bool} {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {N : ℕ}
    (s : Fin N → Bool) : F.framePassage P s * (F.framePassage P s)ᴴ = 1 :=
  (CodeFamily.cablePass_unitary (fun i => P.pass (s i)) fun i => P.magic _).1

theorem framePassage_adj_mul' {F : CodeFamily Bool} {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {N : ℕ}
    (s : Fin N → Bool) : (F.framePassage P s)ᴴ * F.framePassage P s = 1 :=
  (CodeFamily.cablePass_unitary (fun i => P.pass (s i)) fun i => P.magic _).2


variable {F : CodeFamily Bool} {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}
  (hβ : ListIso β)

omit hβ in
theorem rightMulM_mulVec_frame (s : Fin N → Bool) (w x : F.Tup s → ℂ) :
    rightMulM (F.frameMul s) w *ᵥ x = F.frameProd s x w := by
  funext z
  simp only [rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, CodeFamily.frameProd, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include hβ in
/-- **`β` carries the right multiplications**: `β R_η = R_{β η} β`. -/
theorem ListIso.rightMul_conj (η : F.Tup sA → ℂ) :
    β * rightMulM (F.frameMul sA) η = rightMulM (F.frameMul sB) (β *ᵥ η) * β := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    rightMulM_mulVec_frame, rightMulM_mulVec_frame, hβ.frameProd]

variable (β) in
/-- **`β ⊗ 1` on `𝒩 ⊗ Y`.** -/
abbrev renumW (Y : Type) [Fintype Y] [DecidableEq Y] : Matrix (F.Tup sB × Y) (F.Tup sA × Y) ℂ :=
  β ⊗ₖ (1 : Matrix Y Y ℂ)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

include hβ in
theorem renumW_iso : (renumW β Y)ᴴ * renumW β Y = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hβ.iso, Matrix.one_mul, one_kronecker_one]

include hβ in
theorem renumW_coiso : renumW β Y * (renumW β Y)ᴴ = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hβ.coiso, Matrix.one_mul, one_kronecker_one]

include hβ in
theorem renumW_adjLeft (η : F.Tup sA → ℂ) :
    renumW β Y * adjLeft (Y := Y) F sA η = adjLeft (Y := Y) F sB (β *ᵥ η) * renumW β Y := by
  rw [adjLeft, adjLeft, listLeft, listLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, hβ.leftMul_conj,
    Matrix.one_mul]

/-- **The list passes the carrier compatibly with `β`**: `(1 ⊗ β) c_A = c_B (β ⊗ 1)`. -/
def RenumPasses (β : Matrix (F.Tup sB) (F.Tup sA) ℂ) (P : F.Carrier Y) : Prop :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ β) * F.framePassage P sA = F.framePassage P sB * renumW β Y

include hβ in
theorem renumW_adjRight (P : F.Carrier Y) (hP : RenumPasses β P) (η : F.Tup sA → ℂ) :
    renumW β Y * adjRight F sA P η = adjRight F sB P (β *ᵥ η) * renumW β Y := by
  have hW : renumW β Y = (F.framePassage P sB)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ β) * F.framePassage P sA) := by
    rw [hP, ← Matrix.mul_assoc, framePassage_adj_mul' P sB, Matrix.one_mul]
  rw [adjRight_eq_conj, adjRight_eq_conj]
  calc renumW β Y * ((F.framePassage P sA)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (F.frameMul sA) η) *
        F.framePassage P sA)
      = (F.framePassage P sB)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ (β * rightMulM (F.frameMul sA) η)) *
          F.framePassage P sA) := by
        rw [hW]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (F.framePassage P sA) (F.framePassage P sA)ᴴ, framePassage_mul_adj' P sA,
          Matrix.one_mul, ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ β), ← mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by
        rw [hβ.rightMul_conj, show ((1 : Matrix Y Y ℂ) ⊗ₖ (rightMulM (F.frameMul sB) (β *ᵥ η) * β)) =
            ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (F.frameMul sB) (β *ᵥ η)) * ((1 : Matrix Y Y ℂ) ⊗ₖ β) by
          rw [← mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]
        rw [← hP]

end Strings

end SymPlGH.Paper.Section15Steps
