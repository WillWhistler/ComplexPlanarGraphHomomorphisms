module

public import SymPlGH.Evaluation.Odd.Selection.CentralBlocksPin

/-!
# The diagonal corner of a block on a grade that moves it vanishes (Lemma 15.17)

See Lemma 15.17.

For block units `Z` of a matching cut with their moves `σ_g`: `p_b c p_a = 0` for `c ∈ C_g` unless `b = σ_g a`
(`CentralBlocks.p_mul_mul_p_eq_zero`), from `c p_a = p_(σ_g a) c` (`CentralBlocks.mul_p`); in particular the diagonal
corner `p_a C_g p_a` vanishes when `σ_g a ≠ a` (`CentralBlocks.diagCorner_eq_zero`), and it is nonzero when
`σ_g a = a`, by the split of the unit through `C_g` (Lemma 15.17; `CentralBlocks.exists_diagCorner_ne_zero`,
`H_i = D_i`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A)

/-- **`p_b C_g p_a = 0` unless `b = σ_g a`** (Lemma 15.17). -/
theorem p_mul_mul_p_eq_zero {g : A.G} {c : Matrix A.ι A.ι ℂ} (hc : c ∈ A.part g) {a b : Fin Z.r}
    (h : b ≠ Z.move g a) : Z.p b * c * Z.p a = 0 := by
  rw [mul_assoc, Z.mul_p hc, ← mul_assoc, Z.mul]
  simp [h]

/-- **The diagonal corner of a block vanishes on a grade that moves it** (Lemma 15.17; `D_a` the stabilizer). -/
theorem diagCorner_eq_zero {g : A.G} {c : Matrix A.ι A.ι ℂ} (hc : c ∈ A.part g) {a : Fin Z.r}
    (h : Z.move g a ≠ a) : Z.p a * c * Z.p a = 0 :=
  Z.p_mul_mul_p_eq_zero hc (Ne.symm h)

/-- **A grade fixing a block has a nonzero diagonal corner at it** (Lemma 15.17; `H_i = D_i`): if
`σ_g a = a` then `p_a C_g p_a ≠ 0`. Otherwise `p_a c = p_a c p_a = 0` for every `c ∈ C_g` (`c p_a = p_a c`), and
the split of the unit through `C_g` gives `p_a = 0`. -/
theorem exists_diagCorner_ne_zero {g : A.G} {a : Fin Z.r} (h : Z.move g a = a) :
    ∃ c ∈ A.part g, Z.p a * c * Z.p a ≠ 0 := by
  by_contra hno
  push Not at hno
  apply Z.ne_zero a
  refine eq_zero_of_mul_part (g := g) fun c hc => ?_
  have e : c * Z.p a = Z.p a * c := by rw [Z.mul_p hc, h]
  have hpp : Z.p a * Z.p a = Z.p a := by rw [Z.mul]; simp
  calc Z.p a * c = Z.p a * (Z.p a * c) := by rw [← Matrix.mul_assoc, hpp]
    _ = Z.p a * c * Z.p a := by rw [Matrix.mul_assoc (Z.p a) c (Z.p a), e]
    _ = 0 := hno c hc

/-- **The grades with a nonzero diagonal corner at a block are its stabilizer** (Lemma 15.17). -/
theorem diagCorner_ne_zero_iff {g : A.G} {a : Fin Z.r} :
    (∃ c ∈ A.part g, Z.p a * c * Z.p a ≠ 0) ↔ Z.move g a = a := by
  refine ⟨fun ⟨c, hc, hne⟩ => ?_, Z.exists_diagCorner_ne_zero⟩
  by_contra h
  exact hne (Z.diagCorner_eq_zero hc h)

end CentralBlocks

end SymPlGH.Evaluation.Odd.Selection
