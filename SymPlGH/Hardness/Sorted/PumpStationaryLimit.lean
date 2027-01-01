module

public import SymPlGH.Hardness.Sorted.PumpChannel
public import SymPlGH.Problem.DoubleDiamondPinching

/-!
# The double-diamond step is the channel `Φ`

Section 28: the entries of `Φ` as a map from `ss'` to `rr'` are
`q^{-3} |∑_c K(r,c) conj K(s,c) K(s',c) conj K(r',c)|²`.
`doubleDiamondStep` (the operator of the paid double-diamond iterates of
the earlier development) has the same kernel, so on real matrices it is
`Φ`, its iterates are `Φ^n`, and a limit of its iterates is `Π`.

* `doubleDiamondStep_map`: `(step S).map ofReal = Φ (S.map ofReal)`.
* `doubleDiamondStep_iterate_map`: the same for every iterate.
* `limit_eq_piMat`: a limit of the iterates of a real matrix is `Π` of it.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset
open scoped ComplexConjugate BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

/-- The double-diamond step, viewed in `ℂ`, is the channel `Φ`. -/
theorem doubleDiamondStep_map [Nonempty ι] (K : Matrix ι ι ℂ) (S : Matrix ι ι ℝ) :
    (SymPlGH.TwoSorted.doubleDiamondStep K S).map ((↑) : ℝ → ℂ) = phi K (S.map ((↑) : ℝ → ℂ)) := by
  have pinch (x y : ι × ι) : SymPlGH.TwoSorted.doubleDiamondPinching K x y =
      ((Fintype.card ι : ℝ) ^ 3)⁻¹ *
        Complex.normSq (∑ j, K x.1 j * star (K x.2 j) * star (K y.1 j) * K y.2 j) := rfl
  ext r r'
  rw [phi_apply, Matrix.map_apply]
  simp only [SymPlGH.TwoSorted.doubleDiamondStep, Matrix.mulVec, dotProduct, pinch,
    Fintype.sum_prod_type, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Matrix.map_apply]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [annulus_eq]
  have : (∑ c, K r c * star (K r' c) * star (K s c) * K s' c) =
      ∑ c, K r c * conj (K s c) * K s' c * conj (K r' c) :=
    Finset.sum_congr rfl fun c _ => by simp only [RCLike.star_def]; ring
  rw [this]
  push_cast
  ring

/-- The iterates of the double-diamond step, viewed in `ℂ`, are the iterates of `Φ`. -/
theorem doubleDiamondStep_iterate_map [Nonempty ι] (K : Matrix ι ι ℂ) (S : Matrix ι ι ℝ) (n : ℕ) :
    ((SymPlGH.TwoSorted.doubleDiamondStep K)^[n] S).map ((↑) : ℝ → ℂ) =
      (phi K)^[n] (S.map ((↑) : ℝ → ℂ)) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, doubleDiamondStep_map]

/-- A limit of the double-diamond iterates of a real matrix is `Π` of it. -/
theorem limit_eq_piMat (hK : K.IsHadamard) [Nonempty ι] (S L : Matrix ι ι ℝ)
    (h : Filter.Tendsto (fun n => (SymPlGH.TwoSorted.doubleDiamondStep K)^[n] S)
      Filter.atTop (nhds L)) :
    L.map ((↑) : ℝ → ℂ) = piMat hK (S.map ((↑) : ℝ → ℂ)) := by
  have cont : Continuous fun M : Matrix ι ι ℝ => M.map ((↑) : ℝ → ℂ) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have lim := (cont.tendsto L).comp h
  simp only [Function.comp_def, doubleDiamondStep_iterate_map] at lim
  exact tendsto_nhds_unique lim (piMat_tendsto hK _)

end SymPlGH.Hardness.Sorted.Channel
