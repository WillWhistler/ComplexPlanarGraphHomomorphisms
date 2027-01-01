module

public import SymPlGH.Paper.Section15CutsGradeCornerPaired
public import SymPlGH.Paper.Section15LoopsProductPassage

@[expose] public section

/-!
# Lemma 15.44(ii) for juxtapositions: the passage of `X ⊗ Y` through `Z`, factor by factor

The passage of a juxtaposed string `A B` through a string `L` is made of the passages of its two parts, the second part
passing first: `c_{A B, L} = (c_{A, L} ⊗ 1)(1 ⊗ c_{B, L})` (`stringCross_append_left`), the successive passage of the
two cables.

Paper: Lemma 15.44(ii); Lemma 15.26.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The passage of a juxtaposed string is the successive passage of its two parts**, the second part passing
first: `c_{A B, L} = (c_{A, L} ⊗ 1)(1 ⊗ c_{B, L})`, read through the coordinates of the juxtaposition. -/
theorem stringCross_append_left : ∀ (A B L : List FineLetter),
    stringCross d (A ++ B) L =
      (successiveCablePassage (stringCross d A L) (stringCross d B L)).submatrix
        (Prod.map id (stringAppendEquiv d A B)) (Prod.map (stringAppendEquiv d A B) id)
  | [], B, L => by
    ext ⟨y', x⟩ ⟨x', y⟩
    rw [Matrix.submatrix_apply]
    simp only [Prod.map_apply, id]
    rw [successiveCablePassage_apply]
    change _ = ∑ w, (if y' = w then (1 : ℂ) else 0) * stringCross d B L (w, x) (x', y)
    simp
  | l :: A, B, L => by
    ext ⟨y', ⟨u, x⟩⟩ ⟨⟨u', x'⟩, y⟩
    have ih := stringCross_append_left A B L
    change stringCross d (l :: (A ++ B)) L (y', (u, x)) ((u', x'), y) = _
    rw [stringCross_cons, successiveCablePassage_apply]
    change _ = successiveCablePassage (stringCross d (l :: A) L) (stringCross d B L)
      (y', ((u, (stringAppendEquiv d A B x).1), (stringAppendEquiv d A B x).2))
      (((u', (stringAppendEquiv d A B x').1), (stringAppendEquiv d A B x').2), y)
    rw [successiveCablePassage_apply, stringCross_cons]
    rw [ih]
    simp only [Matrix.submatrix_apply, Prod.map_apply, id]
    obtain ⟨xa, xb⟩ := stringAppendEquiv d A B x
    obtain ⟨xa', xb'⟩ := stringAppendEquiv d A B x'
    simp only [successiveCablePassage_apply, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    erw [successiveCablePassage_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

end Strings

end SymPlGH.Paper.Section15Steps
