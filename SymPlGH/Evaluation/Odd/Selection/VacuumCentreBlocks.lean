module

public import SymPlGH.Algebra.SuperStar.CentreColumn
public import SymPlGH.Evaluation.Odd.Selection.VacuumBlocks
public import SymPlGH.Evaluation.Odd.TypedRules

/-!
# The graded blocks of a special vacuum, read (Section 15)

See Section 15.

For a special finite `*`-superalgebra `A` (`m mᴴ = 1`) with its blocks `z_l` (`EvenBlocks`):

* the block `z_l A`, read through the isometry `V_l` (`EvenBlocks.block`, the corner `FinSuperStarAlgebra.corner`), is
  graded-simple (`EvenBlocks.block_gradedSimple`: `z_l` is minimal among the even central idempotents);
* its even loop is the even loop of `A` cut down by `V_l`, `E_l = V_lᴴ E V_l` (`EvenBlocks.block_evenLoop`):
  the projection `L_(z_l)` commutes with the parity and passes the product, `m (L ⊗ L) = L m`;
* the frame `W = (V_l)_l` of all blocks is a coisometry, `W Wᴴ = 1`, and `Wᴴ E W` is the block-diagonal of the
  `E_l` (`EvenBlocks.frame_conj_evenLoop`), since `E` commutes with every `L_(z_l)`;
* with the standard traces (`Rescale.standardize`), all blocks of one dimension `d` have one scale
  (`EvenBlocks.block_standardScale`).

`exists_vacuumBlocksRead`: a special algebra whose diagram `G` (`centreG`) has finite power rays has blocks of one
dimension `d_B` (the powers rule on `G`), its column is `d_B⁻¹ · 1`, and its standardized blocks form a
`VacuumBlocksRead` of dimension `d_B`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix SymPlGH.Evaluation.Frames
open scoped BigOperators Kronecker ComplexOrder

variable {A : FinSuperStarAlgebra}

namespace EvenBlocks

variable (Z : A.EvenBlocks)

/-- **The block `z_l A`** as a finite `*`-superalgebra, in the coordinates of `V_l`. -/
abbrev block (l : Fin Z.r) : FinSuperStarAlgebra :=
  corner (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l)

/-- A block unit is minimal among the even central idempotents. -/
theorem minimal (l : Fin Z.r) :
    ∀ e, A.EvenCentral e → A.mul e e = e → A.mul e (Z.z l) = e → e = 0 ∨ e = Z.z l := by
  intro e he hee hez
  obtain ⟨c, hc⟩ := Z.span e he
  have h1 : A.mul e (Z.z l) = c l • Z.z l := by
    rw [hc, sum_mul]
    simp only [smul_mul, Z.orth, smul_ite, smul_zero]
    simp
  rw [h1] at hez
  rw [← hez, smul_mul, mul_smul, Z.idem, smul_smul] at hee
  have hcc : c l * c l = c l := by
    have h2 : (c l * c l - c l) • Z.z l = 0 := by rw [sub_smul, hee, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (Z.ne l)
  have hc01 : c l = 0 ∨ c l = 1 := by
    have : c l * (c l - 1) = 0 := by rw [_root_.mul_sub, _root_.mul_one, hcc, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hc01 with h | h
  · left; rw [← hez, h, zero_smul]
  · right; rw [← hez, h, one_smul]

/-- **Every block is graded-simple** (Lemma 15.17). -/
theorem block_gradedSimple (l : Fin Z.r) : (Z.block l).GradedSimple :=
  corner_gradedSimple (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l) (Z.minimal l)

/-- The block with its standard trace. -/
abbrev stdBlock (l : Fin Z.r) : FinSuperStarAlgebra := (Z.block l).standardize

/-! #### The projections onto the blocks -/

/-! #### The frame of the blocks -/

/-- **The frame of all blocks**: the isometries `V_l` side by side. -/
def frame : Matrix (Fin A.N) (Σ l : Fin Z.r, Fin (Z.k l)) ℂ := fun i p => Z.V p.1 i p.2

/-- The blocks of a matrix read through the frame are its compressions by the block isometries. -/
theorem frame_entry (M : Matrix (Fin A.N) (Fin A.N) ℂ) (l l' : Fin Z.r) (j : Fin (Z.k l)) (j' : Fin (Z.k l')) :
    ((Z.frame)ᴴ * M * Z.frame) ⟨l, j⟩ ⟨l', j'⟩ = ((Z.V l)ᴴ * M * Z.V l') j j' := by
  simp only [Matrix.mul_apply, conjTranspose_apply, frame]

section Special

variable (hsp : A.m * A.mᴴ = 1)
include hsp

end Special

end EvenBlocks

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Evaluation.Frames
open scoped Kronecker

/-- **The vacuum blocks of a special algebra, read** (Section 15): when the diagram `G` of a special
finite `*`-superalgebra `A ≠ 0` has finite power rays, its blocks have one dimension `d_B`, the column
`m (1 ⊗ sep) mᴴ` is `d_B⁻¹ · 1`, and its standardized blocks form a `VacuumBlocksRead` of dimension `d_B`. -/
theorem exists_vacuumBlocksRead {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (hN : A.N ≠ 0)
    (hG : FinitePowerRays A.centreG) :
    ∃ W : VacuumBlocksRead,
      A.m * ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ A.sep) * A.mᴴ = ((W.dB : ℂ))⁻¹ • 1 := by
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
            r_pos := Nat.pos_of_ne_zero hr }, ?_⟩
  exact Z.column_eq hsp hd

end SymPlGH.Evaluation.Odd.Selection
