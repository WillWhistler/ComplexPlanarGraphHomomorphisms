module

public import SymPlGH.Evaluation.Odd.Record.MergedWhisker
public import SymPlGH.Evaluation.Odd.Fine.LiftComposite

/-!
# The left tensor rule through the presentation (Section 15)

Lemma 15.17 (in its proof, `(A X^c) (x)_A F_A(T) = X^c (x)_(K') F_A(T)`, the right `K′`-action being
the inverse passage of `K′`), Lemma 13.19.

The realization along the chain through the presentation is stated with the passage `Π′` of the reference
through the first word beside the merged map, `(Π′ᴴ ⊗ 1)(1 ⊗ h)(Π′ ⊗ 1)`. This is the left tensor rule
`openWhiskerLeft Π′ h`, reassociated (`openWhiskerLeft_eq_conj`). So C3 is the statement that the presentation
carries the left tensor rule of `h` to the realization (`openWhiskerLeft_present`), also after a change `e` of the
coordinates of the first word (`openWhiskerLeft_present_reindex`), and beside the second word and the lift
(`openWhiskerLeft_presentW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

variable {K T T₀ Z Yv A : Type} [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T] [Fintype T₀]
  [DecidableEq T₀] [Fintype Z] [DecidableEq Z] [Fintype Yv] [DecidableEq Yv] [Fintype A] [DecidableEq A]

/-- **The left tensor rule is the conjugation by the passage beside the map**, reassociated. -/
theorem openWhiskerLeft_eq_conj (Pw : Matrix (T × K) (K × T) ℂ) (h : Matrix (K × Z) (K × Yv) ℂ) :
    (openWhiskerLeft Pw h).submatrix (Equiv.prodAssoc K T Z) (Equiv.prodAssoc K T Yv) =
      ((Pw ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc T K Z).symm id)ᴴ *
        ((1 : Matrix T T ℂ) ⊗ₖ h) * (Pw ⊗ₖ (1 : Matrix Yv Yv ℂ)).submatrix (Equiv.prodAssoc T K Yv).symm id := by
  have e1 : onSecondC T h = (1 : Matrix T T ℂ) ⊗ₖ h := by
    ext ⟨t, p⟩ ⟨t', q⟩
    simp only [onSecondC, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  unfold openWhiskerLeft
  rw [passFirstC_eq_kron, passFirstC_eq_kron, e1, conjTranspose_submatrix]
  ext r c
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id, Equiv.symm_apply_apply]

/-- **The presentation carries the left tensor rule to the realization** (Section 15), from C3 in the form of the
conjugation by the passage. -/
theorem openWhiskerLeft_present (Pw : Matrix (T × K) (K × T) ℂ) (h : Matrix (K × Z) (K × Yv) ℂ)
    (i : Matrix (K × T) A ℂ) (RG : Matrix (A × Z) (A × Yv) ℂ)
    (hC3 : (i ⊗ₖ (1 : Matrix Z Z ℂ)) * RG =
      ((Pw ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc T K Z).symm id)ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ h) *
        (Pw ⊗ₖ (1 : Matrix Yv Yv ℂ)).submatrix (Equiv.prodAssoc T K Yv).symm id * (i ⊗ₖ (1 : Matrix Yv Yv ℂ))) :
    (openWhiskerLeft Pw h).submatrix (Equiv.prodAssoc K T Z) (Equiv.prodAssoc K T Yv) *
        (i ⊗ₖ (1 : Matrix Yv Yv ℂ)) = (i ⊗ₖ (1 : Matrix Z Z ℂ)) * RG := by
  rw [openWhiskerLeft_eq_conj, hC3]

variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

/-- The presentation beside the second word and beside the lift is the presentation beside the pair, reassociated. -/
theorem presentW_kron_one (i : Matrix (K × T) A ℂ) :
    presentW (W := W) i ⊗ₖ (1 : Matrix X X ℂ) =
      (i ⊗ₖ (1 : Matrix (W × X) (W × X) ℂ)).submatrix (fun p => ((p.1.1, p.1.2.1), (p.1.2.2, p.2)))
        (Equiv.prodAssoc A W X) := by
  ext ⟨⟨k, t, w⟩, x⟩ ⟨⟨a, w'⟩, x'⟩
  simp only [presentW, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id, Prod.mk.injEq]
  by_cases hw : w = w' <;> by_cases hx : x = x' <;> simp [hw, hx]

/-- **The presentation carries the left tensor rule beside the lift**: C3 in the coordinates of the cable
`liftCable_present`, `Lc (i ⊗ 1) = (ι ⊗ 1) RG′`, `ι = i ⊗ 1_W`. -/
theorem openWhiskerLeft_presentW (Pw : Matrix (T × K) (K × T) ℂ) (h : Matrix (K × (W × X)) (K × (X × W)) ℂ)
    (i : Matrix (K × T) A ℂ) (RG : Matrix (A × (W × X)) (A × (X × W)) ℂ)
    (hL : (openWhiskerLeft Pw h).submatrix (Equiv.prodAssoc K T (W × X)) (Equiv.prodAssoc K T (X × W)) *
        (i ⊗ₖ (1 : Matrix (X × W) (X × W) ℂ)) = (i ⊗ₖ (1 : Matrix (W × X) (W × X) ℂ)) * RG) :
    (openWhiskerLeft Pw h).submatrix (fun p => (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))) (Equiv.prodAssoc K T (X × W)) *
        (i ⊗ₖ (1 : Matrix (X × W) (X × W) ℂ)) =
      (presentW (W := W) i ⊗ₖ (1 : Matrix X X ℂ)) * RG.submatrix (Equiv.prodAssoc A W X) id := by
  have h1 := congrArg (fun M => M.submatrix (fun p : (K × (T × W)) × X => ((p.1.1, p.1.2.1), (p.1.2.2, p.2))) id)
    hL
  simp only at h1
  rw [presentW_kron_one]
  convert h1 using 1
  · ext r c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, id]
  · ext r c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    exact Fintype.sum_equiv (Equiv.prodAssoc A W X) _ _ fun _ => rfl

end SymPlGH.Evaluation.Odd.Codes
