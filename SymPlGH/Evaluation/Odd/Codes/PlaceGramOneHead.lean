module

public import SymPlGH.Evaluation.Odd.Codes.CentreBlockSlices
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks
public import SymPlGH.Evaluation.Odd.Codes.PlaceLiveSupport


/-!
# The Gram scalar of a place action from one head (Lemma 15.17)

See Lemma 15.17.

For slices `Q_j` with scalar Gram `c P`, coisometric (`Σ_j Q_j Q_jᴴ = 1`), and a head `F` acting on them through a
matrix `L` (`F Q_j = Σ_k L_(k j) Q_k`), `tr F = c tr(P L)`; so a count `tr F = d tr(P L) ≠ 0` fixes `c = d`
(`gram_scalar_of_one_head`). For a place action and a head that is a combination `Σ_h e_h Q_h` of its slices, `L` is
the left multiplication by `e`, and the Gram is `d P` (`place_gram_of_one_head`). No faithfulness, minimality or
trace law at other points is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

/-- **The Gram scalar of coisometric slices from one head and its count** (Lemma 15.17): `tr F = c tr(P L)`, so
`tr F = d tr(P L) ≠ 0` gives `c = d`. -/
theorem gram_scalar_of_one_head {H Y : Type} [Fintype H] [DecidableEq H]
    [Fintype Y] [DecidableEq Y] (Q : H → Matrix Y Y ℂ)
    (P L : Matrix H H ℂ) (F : Matrix Y Y ℂ) {c d : ℂ}
    (hg : famGram Q = c • P) (hco : ∑ j, Q j * (Q j)ᴴ = 1)
    (hact : ∀ j, F * Q j = ∑ k, L k j • Q k)
    (hc : F.trace = d * (P * L).trace) (hn : (P * L).trace ≠ 0) :
    c = d := by
  have he : ∀ j, ((Q j)ᴴ * (F * Q j)).trace = (famGram Q * L) j j := by
    intro j
    rw [hact, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rfl
  have hs : F.trace = c * (P * L).trace := by
    calc
      F.trace = (F * ∑ j, Q j * (Q j)ᴴ).trace := by rw [hco, Matrix.mul_one]
      _ = (famGram Q * L).trace := by
        rw [Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, he]
        rfl
      _ = _ := by rw [hg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  exact mul_right_cancel₀ hn (hs.symm.trans hc)

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames

/-- **The Gram of a place action from one head that is a combination of its slices** (Lemma 15.17):
with `F = Σ_h e_h Q_h`, a scalar Gram `c P` and the count `tr F = d tr(P L_e) ≠ 0`, the Gram is `d P`. -/
theorem place_gram_of_one_head {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρ : Matrix Y (K.H × Y) ℂ} (hρ : K.PlaceAction ρ)
    (e : K.H → ℂ) (F : Matrix Y Y ℂ) (P : Matrix K.H K.H ℂ) {c d : ℂ}
    (hg : famGram (placeSlice ρ) = c • P)
    (hf : F = ∑ h, e h • placeSlice ρ h)
    (hc : F.trace = d * (P * frobeniusLeftAction K.m
      (Matrix.of fun h (_ : Unit) => e h)).trace) (hn : F.trace ≠ 0) :
    famGram (placeSlice ρ) = d • P := by
  let L := frobeniusLeftAction K.m (Matrix.of fun h (_ : Unit) => e h)
  have ha : ∀ j, F * placeSlice ρ j = ∑ k, L k j • placeSlice ρ k := by
    intro j
    rw [hf]
    refine (hρ.sliceComb_mul_placeSlice e j).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [L, frobeniusLeftAction_apply, Matrix.of_apply, mul_comm]
  have hn' : (P * L).trace ≠ 0 := fun h => hn (hc.trans (by change d * (P * L).trace = 0; rw [h, mul_zero]))
  rw [hg, gram_scalar_of_one_head _ P L F hg hρ.sum_slice_mul_conjTranspose ha hc hn']

end SymPlGH.Evaluation.Odd.Codes
