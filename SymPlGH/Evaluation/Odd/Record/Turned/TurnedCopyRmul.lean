module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyKappaSum
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRightMul

/-!
# The turned action of a copy written as columns times right multiplications (Lemma 15.17)

Lemma 15.17 (the copy of the centre `√d_B (γ_i ⊗ 1)(m^* η)`: the state `y ↦ y c` with
`c = √d_B Σ_(h,h') (m^* η)(h, h') γ_i(e_h) K(col h')`; on an opened copy the matrix on the centre points is a scalar
magic matrix, hence a permutation, and the transported index is used at the far end of a passage).

A copy of the centre at the cell is a sum `∑_j a_j S_j ∘ r(g_j)` of states of the host word followed by right
multiplications `r(g) = rmulO g` of the empty word. The value of a state beside a word is the state beside the
identity, so the right multiplications stay on the reference coordinate:
`U(G ∘ (c ⊗ 1)) = ∑_j a_j U(G) (U(S_j) ⊗ 1) (R(g_j) ⊗ 1)` (`RecordDatum.unitValC_stateActO_of_rmulSum`). When each
column acts on the range of `A` as `K_j ⊗ A`, the copy acts there as `(∑_j a_j K_j R(g_j)) ⊗ A`
(`RecordDatum.unitValC_stateActO_mul_one_kron_of_rmulSum`): the premise `hUA` of the selector reading of side `true`
(`RecordDatum.RecordVacua.hUA_turnedSideR_of_rmulSum`).

The move of a multiplier on one copy of a passage in copy form whose matrix at the copy is an automorphism of the
reference, `T L_x = L_(θ x) T`, takes `L_z` to `L_(θ⁻¹ z)` at the transported point (`RecordDatum.move_of_autCopy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The value of a sum of columns followed by right multiplications**:
`U(∑_j a_j S_j ∘ r(g_j)) = ∑_j a_j U(S_j) (R(g_j) ⊗ 1)`. -/
theorem unitValC_sum_ocomp_rmulO {H : List (Fin R.letters)} {κ : Type} (s : Finset κ) (a : κ → L.K)
    (S : κ → R.OMap [] H) (g : κ → R.Reg → L.K) :
    R.unitValC laws (∑ j ∈ s, a j • ocomp laws (S j) (rmulO laws (g j))) =
      ∑ j ∈ s, L.complexEmbedding (a j) • (R.unitValC laws (S j) *
        ((R.rightMul (g j)).map L.complexEmbedding ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) ℂ))) := by
  have e : R.unitValC laws (∑ j ∈ s, a j • ocomp laws (S j) (rmulO laws (g j))) =
      ∑ j ∈ s, R.unitValC laws (a j • ocomp laws (S j) (rmulO laws (g j))) := by
    ext p q
    simp [unitValC, atUnit_sum, Matrix.sum_apply]
  rw [e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [unitValC_smul_eq laws, unitValC_ocomp_eq laws]
  congr 2
  change (atUnit (R.regAlgebra laws) (rmulO laws (g j))).map L.complexEmbedding = _
  rw [atUnit_rmulO]
  ext p q
  simp [Matrix.kroneckerMap_apply]

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
