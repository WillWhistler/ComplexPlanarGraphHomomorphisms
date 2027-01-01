module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCableTensor

/-!
# The merged copies of composites and of tensor rules (Lemmas 15.17 and 13.19)

Lemmas 13.19 and 15.17 (the left tensor rule through the passage of the reference).

For merges `m c : X → K` (isometries with orthogonal ranges summing to the identity, `MergeFamily`), the merged copies
`mergedMap m f = Σ_c (m c ⊗ 1) f (m c ⊗ 1)ᴴ` of maps of openings:

* `mergedMap_mul`, `mergedMap_one_kron`: are multiplicative and fix the identity beside a matrix;
* `mergedMap_openWhiskerRight`: commute with the right tensor rule;
* `mergedMap_openWhiskerLeft`: carry the left tensor rule through a passage `Π` of the reference to the left tensor
  rule through a passage `Π′` of the merged reference natural for the merges, `Π′ (m c ⊗ 1) = (1 ⊗ m c) Π`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

variable {X K T Y Z W ι : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] [Fintype T]
  [DecidableEq T] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] [Fintype ι]
  [DecidableEq ι] {m : ι → Matrix K X ℂ}

/-- A merge beside an identity followed by the adjoint of another is zero unless they agree. -/
theorem merge_kron_adj_mul (hm : MergeFamily m) (c c' : ι) :
    (m c ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * (m c' ⊗ₖ (1 : Matrix Z Z ℂ)) = if c = c' then 1 else 0 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hm.orth, Matrix.one_mul]
  split_ifs <;> simp

/-- A matrix beside the identity of a pair is the matrix beside the identities, reassociated. -/
theorem kron_one_prod_eq (A : Matrix K X ℂ) :
    A ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ) = ((A ⊗ₖ (1 : Matrix Z Z ℂ)) ⊗ₖ (1 : Matrix T T ℂ)).submatrix
      (Equiv.prodAssoc K Z T).symm (Equiv.prodAssoc X Z T).symm := by
  ext ⟨k, z, t⟩ ⟨x, z', t'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases h1 : z = z' <;> by_cases h2 : t = t' <;> simp [h1, h2]

/-- The identity of a carrier beside a matrix beside an identity, reassociated. -/
theorem onSecondC_kron_one (A : Matrix K X ℂ) :
    onSecondC T (A ⊗ₖ (1 : Matrix Y Y ℂ)) = (((1 : Matrix T T ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix
      (Equiv.prodAssoc T K Y).symm (Equiv.prodAssoc T X Y).symm := by
  ext ⟨t, k, y⟩ ⟨t', x, y'⟩
  simp only [onSecondC, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, Matrix.one_apply]
  by_cases h : t = t' <;> simp [h]

/-- The conjugate transpose of a map acting on the second factor is the action of its conjugate
transpose. -/
theorem onSecondC_conjTranspose {P Q : Type} (g : Matrix P Q ℂ) : (onSecondC T g)ᴴ = onSecondC T gᴴ := by
  ext ⟨t, q⟩ ⟨t', p⟩
  simp only [onSecondC, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : t = t'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Acting on the second factor commutes with finite sums. -/
theorem onSecondC_sum {P Q : Type} (g : ι → Matrix P Q ℂ) :
    onSecondC T (∑ c, g c) = ∑ c, onSecondC T (g c) := by
  ext ⟨t, p⟩ ⟨t', q⟩
  simp only [onSecondC, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

/-- **A passage natural for the merges, beside a carrier**: `Π′ (m c ⊗ 1) = (1 ⊗ m c) Π` gives the same for the
passages through the first carrier. -/
theorem passFirstC_merge {Po : Matrix (T × X) (X × T) ℂ} {Pm : Matrix (T × K) (K × T) ℂ} (c : ι)
    (hnat : Pm * (m c ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ m c) * Po) :
    passFirstC Pm Y * (m c ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ)) = onSecondC T (m c ⊗ₖ (1 : Matrix Y Y ℂ)) *
      passFirstC Po Y := by
  rw [passFirstC_eq_kron, passFirstC_eq_kron, kron_one_prod_eq (Z := T) (T := Y) (m c), onSecondC_kron_one,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul, hnat,
    Matrix.mul_one]

/-- **The merged copies carry the left tensor rule** through a passage `Π` of the reference to the left tensor rule
through a passage `Π′` of the merged reference natural for the merges, `Π′ (m c ⊗ 1) = (1 ⊗ m c) Π`, both
unitary. -/
theorem mergedMap_openWhiskerLeft {Po : Matrix (T × X) (X × T) ℂ} {Pm : Matrix (T × K) (K × T) ℂ}
    (hnat : ∀ c, Pm * (m c ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ m c) * Po)
    (hPm : Pmᴴ * Pm = 1) (hPo : Po * Poᴴ = 1) (g : Matrix (X × Z) (X × Y) ℂ) :
    mergedMap m (openWhiskerLeft Po g) = openWhiskerLeft Pm (mergedMap m g) := by
  have iso' : ∀ (V : Type) [Fintype V] [DecidableEq V], (passFirstC Pm V)ᴴ * passFirstC Pm V = 1 :=
    fun V _ _ => passFirstC_adj_mul hPm
  have coiso : ∀ (V : Type) [Fintype V] [DecidableEq V], passFirstC Po V * (passFirstC Po V)ᴴ = 1 := by
    intro V _ _
    have h := passFirstC_adj_mul (Y' := V) (c := Poᴴ) (by rw [conjTranspose_conjTranspose]; exact hPo)
    rw [passFirstC_eq_kron] at h ⊢
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, hPo, Matrix.one_mul, one_kronecker_one, Matrix.submatrix_one_equiv]
  have N2 : ∀ (V : Type) [Fintype V] [DecidableEq V] (c : ι),
      (m c ⊗ₖ (1 : Matrix (T × V) (T × V) ℂ)) * (passFirstC Po V)ᴴ =
        (passFirstC Pm V)ᴴ * onSecondC T (m c ⊗ₖ (1 : Matrix V V ℂ)) := by
    intro V _ _ c
    have h1 := passFirstC_merge (Y := V) c (hnat c)
    calc (m c ⊗ₖ (1 : Matrix (T × V) (T × V) ℂ)) * (passFirstC Po V)ᴴ
        = (passFirstC Pm V)ᴴ * passFirstC Pm V * (m c ⊗ₖ (1 : Matrix (T × V) (T × V) ℂ)) *
            (passFirstC Po V)ᴴ := by rw [iso' V, Matrix.one_mul]
      _ = (passFirstC Pm V)ᴴ * onSecondC T (m c ⊗ₖ (1 : Matrix V V ℂ)) *
            (passFirstC Po V * (passFirstC Po V)ᴴ) := by
          rw [Matrix.mul_assoc _ (passFirstC Pm V), h1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [coiso V, Matrix.mul_one]
  have N3 : ∀ c : ι, passFirstC Po Y * (m c ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ))ᴴ =
      (onSecondC T (m c ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ * passFirstC Pm Y := by
    intro c
    have h := congrArg conjTranspose (N2 Y c)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h
    exact h
  unfold mergedMap openWhiskerLeft
  rw [onSecondC_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc (m c ⊗ₖ (1 : Matrix (T × Z) (T × Z) ℂ)) * ((passFirstC Po Z)ᴴ * onSecondC T g * passFirstC Po Y) *
        (m c ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ))ᴴ
      = ((m c ⊗ₖ (1 : Matrix (T × Z) (T × Z) ℂ)) * (passFirstC Po Z)ᴴ) * onSecondC T g *
          (passFirstC Po Y * (m c ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ))ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (passFirstC Pm Z)ᴴ * (onSecondC T (m c ⊗ₖ (1 : Matrix Z Z ℂ)) * onSecondC T g *
          (onSecondC T (m c ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ) * passFirstC Pm Y := by
        rw [N2 Z c, N3 c]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [onSecondC_conjTranspose, onSecondC_mul, onSecondC_mul]

end SymPlGH.Evaluation.Odd.Codes
