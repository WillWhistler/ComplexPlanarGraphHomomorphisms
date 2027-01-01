module

public import SymPlGH.Evaluation.Odd.Selection.VacuumCentreBlocks
public import SymPlGH.Algebra.SuperStar.SepTrace

/-!
# The number of vacuum blocks is the trace of the separability operator (Lemma 15.17)

Lemma 15.17 (the graded-simple blocks `B_i`, `i` in a finite set `I`, of the vacuum `B = C_0` all have one
dimension `d_B`; `Z` is in `ω` the projection onto the span of the block units).

`exists_vacuumBlocksRead_count`: the vacuum blocks of `exists_vacuumBlocksRead`, with their number equal to the
trace of the separability operator of the algebra (`EvenBlocks.trace_sep`): `|I| = Tr sep`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Evaluation.Frames
open scoped Kronecker

/-- **The vacuum blocks of a special algebra, read and counted** (Lemma 15.17): as `exists_vacuumBlocksRead`, and the
number of blocks is the trace of the separability operator. -/
theorem exists_vacuumBlocksRead_count {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (hN : A.N ≠ 0)
    (hG : FinitePowerRays A.centreG) :
    ∃ W : VacuumBlocksRead,
      A.m * ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ A.sep) * A.mᴴ = ((W.dB : ℂ))⁻¹ • 1 ∧
        A.sep.trace = (W.r : ℂ) := by
  obtain ⟨Z⟩ := FinSuperStarAlgebra.nonempty_evenBlocks A
  have hr : Z.r ≠ 0 := by
    intro h0
    have hu := FinSuperStarAlgebra.u_ne_zero hN
    rw [← Z.sum] at hu
    apply hu
    have : IsEmpty (Fin Z.r) := by rw [h0]; exact Fin.isEmpty'
    exact Finset.sum_of_isEmpty _
  let l₀ : Fin Z.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have hd : ∀ l, Z.k l = Z.k l₀ := fun l => Z.k_eq_of_powers hsp hG l l₀
  refine ⟨{ r := Z.r,
            B := fun l => Z.stdBlock l,
            gradedSimple := fun l => FinSuperStarAlgebra.gradedSimple_rescale _ _ (Z.block_gradedSimple l),
            standard := fun _ => FinSuperStarAlgebra.standard_standardize,
            dB := Z.k l₀,
            dB_pos := Z.k_pos hsp l₀,
            dim := hd,
            r_pos := Nat.pos_of_ne_zero hr }, Z.column_eq hsp hd, Z.trace_sep hsp⟩

end SymPlGH.Evaluation.Odd.Selection
