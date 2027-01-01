module

public import SymPlGH.Evaluation.Odd.Record.ComplexExpansion

/-!
# The coupons of the expanded diagram on one-letter words of dimension `q`

Lemma 15.7 (the coordinate product tree, the field coupons, the edges `q^{-1/2} H`),
Section 15 (the leg expansion `v ↦ seed ⊗ v`). The complex matrices of the coupons
of `ComplexExpansionTable.Laws` on words of letters of dimension `q`, and the isometry of the leg
expansion by a normalised seed (`legOutMat_mul_legInMat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ExpansionCoupons

open Matrix

variable (q : ℕ)

/-- The unit state, all ones. -/
def unitStateMat : Matrix (Fin q × Unit) Unit ℂ := Matrix.of fun _ _ => 1

/-- The coordinate product of a node. -/
def nodeMat : Matrix (Fin q × (Fin q × Unit)) (Fin q × Unit) ℂ :=
  Matrix.of fun yz x => if yz.1 = x.1 ∧ yz.2.1 = x.1 then 1 else 0

/-- The counit, all ones. -/
def counitMat : Matrix Unit (Fin q × Unit) ℂ := Matrix.of fun _ _ => 1

variable {q}

/-- The effect of a field `g`. -/
def fieldMat (g : Fin q → ℂ) : Matrix Unit (Fin q × Unit) ℂ := Matrix.of fun _ x => g x.1

/-- A tree edge `c · B(x, y)`, the colour of the input first. -/
def edgeMapMat (c : ℂ) (B : Fin q → Fin q → ℂ) : Matrix (Fin q × Unit) (Fin q × Unit) ℂ :=
  Matrix.of fun y x => c * B x.1 y.1

/-- An edge closed by a cap, `c · B(x, y)`. -/
def edgeCapMat (c : ℂ) (B : Fin q → Fin q → ℂ) : Matrix Unit (Fin q × (Fin q × Unit)) ℂ :=
  Matrix.of fun _ xy => c * B xy.1 xy.2.1

/-- **The leg expansion** `v ↦ seed ⊗ v` (for Lemma 15.17). -/
def legInMat (seed : Fin q → ℂ) : Matrix (Fin q × (Fin q × Unit)) (Fin q × Unit) ℂ :=
  Matrix.of fun yz x => seed yz.1 * if yz.2.1 = x.1 then 1 else 0

/-- Its adjoint. -/
def legOutMat (seed : Fin q → ℂ) : Matrix (Fin q × Unit) (Fin q × (Fin q × Unit)) ℂ :=
  (legInMat seed)ᴴ

/-- **The leg expansion by a normalised seed is an isometry.** -/
theorem legOutMat_mul_legInMat (seed : Fin q → ℂ) (norm : ∑ y, starRingEnd ℂ (seed y) * seed y = 1) :
    legOutMat seed * legInMat seed = 1 := by
  ext ⟨x, u⟩ ⟨x', u'⟩
  cases u
  cases u'
  simp only [legOutMat, legInMat, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    Fintype.sum_unique, star_mul', Matrix.one_apply, Prod.mk.injEq, and_true]
  by_cases h : x = x'
  · subst h
    simp only [↓reduceIte]
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) norm
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
    simp [mul_comm]
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z = x
    · subst hz
      simp [h]
    · simp [hz]

end SymPlGH.Evaluation.Odd.Record.ExpansionCoupons
