module

public import SymPlGH.Paper.Section15StepsLiftsConcatAssoc
public import SymPlGH.Paper.Section15StepsLiftsPadJoin

/-!
# Section 15.11, Lemma 15.43 (8b): the padding of a product of strings (15.padproduct)

* `returning_padConc`: the concatenation `C : M ⊗ (𝒩 ⊗ T) ⊗ H → T⁺` lands in the padded string returning to the
  place, `l(p_c) r(p_c) C = C (l(p_c) ⊗ 1 ⊗ r(p_c))`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- **The concatenation of the padding lands in the padded string returning to the place**:
`l(p_c) r(p_c) C = C (l(p_c) ⊗ 1 ⊗ r(p_c))`. -/
theorem returning_padConc (pc : G → ℂ) (T : List Bool) :
    returning K sort pc (padded T) * padConc K sort T =
      padConc K sort T * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) ⊗ₖ
        legHs K sort pc) := by
  set εA := strConcatTo K sort (true :: T) [false] (padded T) rfl with hεA
  set εB := strConcatTo K sort [true] T (true :: T) rfl with hεB
  have hlA : εA * (adjLeft (Y := strType q (true :: T)) F sort pc ⊗ₖ
      (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      adjLeft (Y := strType q (padded T)) F sort pc * εA :=
    strConcat_adjLeft (K := K) (sort := sort) (true :: T) [false] pc
  have hlB : εB * (adjLeft (Y := strType q [true]) F sort pc ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      adjLeft (Y := strType q (true :: T)) F sort pc * εB :=
    strConcat_adjLeft (K := K) (sort := sort) [true] T pc
  have hrA : εA * ((1 : Matrix (G × strType q (true :: T)) (G × strType q (true :: T)) ℂ) ⊗ₖ
      adjRight F sort (K.strCarrier [false]) pc) = adjRight F sort (K.strCarrier (padded T)) pc * εA :=
    strConcat_adjRight K sort (true :: T) [false] pc
  have e1 : padConc K sort T = εA * (εB ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := rfl
  unfold returning returnProj
  rw [e1]
  calc adjLeft F sort pc * adjRight F sort (K.strCarrier (padded T)) pc *
        (εA * (εB ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)))
      = adjLeft F sort pc * (εA * ((1 : Matrix (G × strType q (true :: T)) _ ℂ) ⊗ₖ legHs K sort pc)) *
          (εB ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (adjRight F sort (K.strCarrier (padded T)) pc) εA, ← hrA]
        simp only [Matrix.mul_assoc]
    _ = εA * (adjLeft (Y := strType q (true :: T)) F sort pc ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
          ((1 : Matrix (G × strType q (true :: T)) _ ℂ) ⊗ₖ legHs K sort pc) *
          (εB ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
        rw [hlA]; simp only [Matrix.mul_assoc]
    _ = εA * ((adjLeft (Y := strType q (true :: T)) F sort pc * εB) ⊗ₖ legHs K sort pc) := by
        simp only [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by
        rw [← hlB, Matrix.mul_assoc]
        congr 1
        rw [← mul_kronecker_mul, Matrix.one_mul]

end SymPlGH.Paper.Section15Steps
