module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Laws

/-!
# Lemma 15.76 (T3): a passage followed by the passage through a further string

For a passage `K : Y ⊗ U → U ⊗ Y` of `Y` through `U` and a passage `S : Y ⊗ W → W ⊗ Y` of `Y` through `W`, the passage
`tailPass K S` of `Y` through `U W`: first through `U`, then through `W` (Section 15.11, (L1)).

* `thetaPassOf_tail`: the passage at a place through a juxtaposition of words is the passage through the first word,
  followed by the passage through the second;
* `tailPass_compress`: a presentation of `U` beside `W` carries the passage through `U W` to the passage through the
  presented `U`, followed by that through `W`;
* `liftStrandPass_tail`: the passage of a bundle through `𝒩 ⊗ T` is the passage through `𝒩` followed by that
  through `T`.

Paper: Section 15.11, (L1); Lemma 15.67 (the projection rule with the larger numbering).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH.Paper.Section15Steps.FrameChainRange (thetaPassOf)
open scoped Matrix Kronecker

variable {A U W W₁ Y I : Type} [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
  [Fintype W₁] [DecidableEq W₁] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]

/-- **The passage through `U`, followed by the passage through `W`.** -/
def tailPass (K : Matrix (U × Y) (Y × U) ℂ) (S : Matrix (W × Y) (Y × W) ℂ) : Matrix ((U × W) × Y) (Y × (U × W)) ℂ :=
  Matrix.of fun p p' => ∑ y₁, K (p.1.1, y₁) (p'.1, p'.2.1) * S (p.1.2, p.2) (y₁, p'.2.2)

/-- **The passage through a juxtaposition, letter by letter**: the passage `S` through `W₁ W` whose entries are those of
the passage `S₁` through `W₁` followed by `S₂` through `W`. -/
def juxtPass (S₁ : Matrix (W₁ × Y) (Y × W₁) ℂ) (S₂ : Matrix (W × Y) (Y × W) ℂ) :
    Matrix ((W₁ × W) × Y) (Y × (W₁ × W)) ℂ :=
  Matrix.of fun p p' => ∑ y₁, S₁ (p.1.1, y₁) (p'.1, p'.2.1) * S₂ (p.1.2, p.2) (y₁, p'.2.2)

/-- `tailPass` is additive in the first passage. -/
theorem tailPass_sum {κ : Type} (s : Finset κ) (K : κ → Matrix (U × Y) (Y × U) ℂ) (S : Matrix (W × Y) (Y × W) ℂ) :
    tailPass (∑ c ∈ s, K c) S = ∑ c ∈ s, tailPass (K c) S := by
  ext p p'
  simp only [tailPass, juxtPass, thetaPassOf, SymPlGH.Paper.Section15Steps.liftStrandPass, Matrix.sum_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.map_apply, id, Matrix.submatrix_apply, Prod.mk.injEq, ite_and,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.conjTranspose_apply, star_mul', star_one, star_ite,
    star_zero, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem tailPass_zero (S : Matrix (W × Y) (Y × W) ℂ) : tailPass (0 : Matrix (U × Y) (Y × U) ℂ) S = 0 := by
  ext p p'
  simp only [tailPass, juxtPass, thetaPassOf, SymPlGH.Paper.Section15Steps.liftStrandPass, Matrix.sum_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.map_apply, id, Matrix.submatrix_apply, Prod.mk.injEq, ite_and,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.conjTranspose_apply, star_mul', star_one, star_ite,
    star_zero, Finset.sum_mul, Finset.mul_sum]


/-- **The passage at a place through a juxtaposition of words** is the passage through the first word followed by the
passage through the second. -/
theorem thetaPassOf_tail (Z : Matrix (A × Y) (Y × A) ℂ) (S₁ : Matrix (W₁ × Y) (Y × W₁) ℂ) (S₂ : Matrix (W × Y) (Y × W) ℂ) :
    thetaPassOf Z (juxtPass S₁ S₂) =
      (tailPass (thetaPassOf Z S₁) S₂).submatrix (Prod.map (Equiv.prodAssoc A W₁ W).symm id)
        (Prod.map id (Equiv.prodAssoc A W₁ W).symm) := by
  ext ⟨⟨a, ⟨w₁, w⟩⟩, y⟩ ⟨y', ⟨a', ⟨v₁, v⟩⟩⟩
  simp only [tailPass, juxtPass, thetaPassOf, SymPlGH.Paper.Section15Steps.liftStrandPass, Matrix.sum_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.map_apply, id, Matrix.submatrix_apply, Prod.mk.injEq, ite_and,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.conjTranspose_apply, star_mul', star_one, star_ite,
    star_zero, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A presentation of `U` beside `W` carries the passage through `U W`** to the passage through the presented `U`,
followed by that through `W`: for `J₂ = J ⊗ 1_W`, `(J₂ᴴ ⊗ 1)(tailPass K S)(1 ⊗ J₂) = tailPass ((Jᴴ ⊗ 1) K (1 ⊗ J)) S`. -/
theorem tailPass_compress (J : Matrix U I ℂ) (K : Matrix (U × Y) (Y × U) ℂ) (S : Matrix (W × Y) (Y × W) ℂ) :
    ((J ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * tailPass K S * ((1 : Matrix Y Y ℂ) ⊗ₖ (J ⊗ₖ (1 : Matrix W W ℂ))) =
      tailPass ((Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * K * ((1 : Matrix Y Y ℂ) ⊗ₖ J)) S := by
  ext ⟨⟨i, w⟩, y⟩ ⟨y', ⟨i', w'⟩⟩
  simp only [tailPass, juxtPass, thetaPassOf, SymPlGH.Paper.Section15Steps.liftStrandPass, Matrix.sum_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.map_apply, id, Matrix.submatrix_apply, Prod.mk.injEq, ite_and,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.conjTranspose_apply, star_mul', star_one, star_ite,
    star_zero, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The passage of a bundle through `𝒩 ⊗ T`** is that through `𝒩` followed by that through `T`:
`((1 ⊗ ρ)(pᴴ ⊗ 1))` read with `Y` first is `tailPass pᴴ ρ`. -/
theorem liftStrandPass_tail {k : ℕ} (p : Matrix (Y × Fin k) (Fin k × Y) ℂ) (ρ : Matrix (W × Y) (Y × W) ℂ) :
    (SymPlGH.Paper.Section15Steps.liftStrandPass (k := k) ρ * (pᴴ ⊗ₖ (1 : Matrix W W ℂ))).submatrix id
        (Equiv.prodAssoc Y (Fin k) W).symm =
      tailPass pᴴ ρ := by
  ext ⟨⟨i, w⟩, y⟩ ⟨y', ⟨i', w'⟩⟩
  simp only [tailPass, juxtPass, thetaPassOf, SymPlGH.Paper.Section15Steps.liftStrandPass, Matrix.sum_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.map_apply, id, Matrix.submatrix_apply, Prod.mk.injEq, ite_and,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.conjTranspose_apply, star_mul', star_one, star_ite,
    star_zero, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Paper.Section15Steps
