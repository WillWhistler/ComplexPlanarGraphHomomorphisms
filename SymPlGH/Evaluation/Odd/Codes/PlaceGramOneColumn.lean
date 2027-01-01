module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramHeadMoment

/-!
# The Gram scalar from one isolated passed column (Lemma 15.17)

Lemma 15.17 (a live place gives one independent column of the cut span, and its unit
recovers it; comparison with the scalar of the Gram forces `c = b`; the unit of
a pair is `√n` times its grade-zero unit vector).

For a family `R_h` with Gram `c P` off its kernel and a head `F = Σ_h e_h R_h`, columns `f_i` closing the head traces,
`Σ_i f_(h i) v_i = k tr(R_hᴴ F)` (`k ≠ 0`), and a test `U` isolating one column `j`,
`Σ_h f_(h i) tr(U R_h) = [i = j] tr(U F) ≠ 0`, the value `v_j = k b` gives the Gram `b P`
(`gram_one_marginal_witness`): from the moment of the head against `U`, `k c tr(U F) = k v_j tr(U F)`.
`OneColumnWitness R F b` packages these data, and `OneColumnWitness.gram` concludes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {H I Y : Type} [Fintype H] [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq H] [DecidableEq Y]

/-- **The Gram from one isolated column** (Lemma 15.17): with the closure of the head traces by the columns `f`, a test
`U` isolating the column `j` with `tr(U F) ≠ 0`, and `v_j = k b`, the Gram is `b P`. -/
theorem gram_one_marginal_witness (R : H → Matrix Y Y ℂ) (e : H → ℂ) (F U : Matrix Y Y ℂ)
    {c b k : ℂ} (hg : famGram R = c • kerProj (famGramCols R))
    (hf : F = ∑ h, e h • R h) (f : Matrix H I ℂ) (v : I → ℂ) (j : I) (hk : k ≠ 0)
    (hn : (U * F).trace ≠ 0)
    (hspan : ∀ h, ∑ i, f h i * v i = k * ((R h)ᴴ * F).trace)
    (hiso : ∀ i, ∑ h, f h i * (U * R h).trace = if i = j then (U * F).trace else 0)
    (hw : v j = k * b) :
    famGram R = b • kerProj (famGramCols R) := by
  have ht := head_moment R e F U hg hf
  have aux : k * (c * (U * F).trace) = k * b * (U * F).trace := by
    rw [← ht, Finset.mul_sum]
    simp_rw [← mul_assoc, ← hspan, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, v i * (∑ h, f h i * (U * R h).trace) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by rw [mul_comm (f h i), mul_assoc]
      _ = _ := by simp [hiso, mul_ite, hw]
  rw [← mul_assoc] at aux
  rw [hg, mul_left_cancel₀ hk (mul_right_cancel₀ hn aux)]

omit [Fintype I] [DecidableEq I] in
/-- **The data of one isolated passed column** (Lemma 15.17): columns `f` over a finite index set closing the head
traces with eigenvalue `k ≠ 0`, a test `U` isolating the column `j` with `tr(U F) ≠ 0`, and `v_j = k b`. -/
structure OneColumnWitness (R : H → Matrix Y Y ℂ) (F : Matrix Y Y ℂ) (b : ℂ) : Type 1 where
  /-- The column index set. -/
  I : Type
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  /-- The columns. -/
  f : Matrix H I ℂ
  /-- The contracted columns. -/
  v : I → ℂ
  /-- The isolated column. -/
  j : I
  /-- The closure eigenvalue. -/
  k : ℂ
  /-- The isolating test. -/
  U : Matrix Y Y ℂ
  hk : k ≠ 0
  hn : (U * F).trace ≠ 0
  hspan : ∀ h, ∑ i, f h i * v i = k * ((R h)ᴴ * F).trace
  hiso : ∀ i, ∑ h, f h i * (U * R h).trace = if i = j then (U * F).trace else 0
  hw : v j = k * b

attribute [instance] OneColumnWitness.fintypeI OneColumnWitness.decEqI

omit [Fintype I] [DecidableEq I] in
/-- **The Gram from a witness column** (Lemma 15.17): a scalar Gram off the kernel and a head that is a combination of
the family, with one isolated column of value `k b`, make the Gram `b P`. -/
theorem OneColumnWitness.gram {R : H → Matrix Y Y ℂ} {F : Matrix Y Y ℂ} {b c : ℂ} (W : OneColumnWitness R F b)
    (hg : famGram R = c • kerProj (famGramCols R)) (e : H → ℂ) (hf : F = ∑ h, e h • R h) :
    famGram R = b • kerProj (famGramCols R) :=
  gram_one_marginal_witness R e F W.U hg hf W.f W.v W.j W.hk W.hn W.hspan W.hiso W.hw

end SymPlGH.Evaluation.Odd.Codes
