module

public import SymPlGH.Structure.Characters.Walsh
public import SymPlGH.Structure.Frame.Theorem

/-!
# From the tied frame of Theorem 21.8 to tensor binaries on words

Section 23: `Z` is a tensor product of factors in `span{I₂, J₂}`, by the trace assertion and
Lemma 21.5. The frame theorem of Theorem 21.8
(`SymPlGH.Structure.Frame.frame_of_strictClosurePoint`) returns, for a closure
binary of nonzero trace on the cube `Fin d → Bool`, a tied product diagonal
Walsh transform. `spanTable_of_tiedProductDiagonal` reads such a binary on
the words `Fin d → Fin 2` of the grid as `c · ⊗(α_j I + β_j J)`, the form
consumed by `rankOne_character`, `common_of_tensor_of_cap` and `FrameInputs`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Characters

open SymPlGH.Structure.Grid SymPlGH.IsingProbes SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

/-- Words as Boolean cube points: the bit `1` is `true`. -/
def wordToCube {d : ℕ} (s : Word d) : Cube d := fun i => decide (s i = 1)

/-- Two words agree at a coordinate exactly when their cube points do. -/
theorem wordToCube_eq_iff {d : ℕ} (s u : Word d) (i : Fin d) :
    wordToCube s i = wordToCube u i ↔ s i = u i := by
  unfold wordToCube
  generalize s i = x, u i = y
  fin_cases x <;> fin_cases y <;> decide

/-- A tied two-weight matrix is a scalar times a tensor binary in the given
coordinates. -/
theorem spanTable_of_tiedTwoWeight {K : Type} [Field K] {d : ℕ} {G : Type}
    (group : Fin d → G) (c : K) (w : G × Bool → K) (s u : Word d) :
    tiedTwoWeightMatrix group c w (wordToCube s) (wordToCube u) =
      c * spanTable (fun i => w (group i, true) - w (group i, false))
        (fun i => w (group i, false)) s u := by
  simp only [tiedTwoWeightMatrix, tiedBinaryWeight, Matrix.of_apply, spanTable]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : s i = u i
  · have h' : wordToCube s i = wordToCube u i := (wordToCube_eq_iff s u i).mpr h
    simp [h, h']
  · have h' : ¬ wordToCube s i = wordToCube u i := fun e => h ((wordToCube_eq_iff s u i).mp e)
    simp [h, h']

/-- **(for Theorem 24.2) from M7.** A binary whose Walsh transform is a tied product
diagonal is, on words, a scalar times a tensor binary. -/
theorem spanTable_of_tiedProductDiagonal {K : Type} [Field K] [CharZero K] {d : ℕ} {G : Type}
    (group : Fin d → G) (Z : CubeMatrix d K)
    (member : IsTiedProductDiagonal group (binaryFourier Z)) :
    ∃ (c : K) (α β : Fin d → K), ∀ s u,
      Z (wordToCube s) (wordToCube u) = c * spanTable α β s u := by
  obtain ⟨c, w, rfl⟩ := exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier group Z member
  exact ⟨c, _, _, spanTable_of_tiedTwoWeight group c w⟩

end SymPlGH.Structure.Characters
