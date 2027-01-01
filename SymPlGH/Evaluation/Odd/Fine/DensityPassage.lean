module

public import SymPlGH.Evaluation.Odd.Fine.OpenedDensity
public import SymPlGH.Evaluation.Odd.Fine.OpenedStates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The density through a padded cable, as matrices (Lemma 15.16, Steps 2 and 3)

The proof of Lemma 15.16 for (o): for `d` in the vacuum range `P_0 D`,
`R(d ⊗ p_t) = p_t ⊗ d`, and the initial reader is `R(d ⊗ p_t) = ∑_g z_g ⊗ P_g d` with
`z_g := W_g(I_Y)`; `P^+ = (I ⊗ ρ)(f_t ⊗ I)` for a unique `f_t` in `End(C) ⊗ K_D`, `ρ`
the action of the code on `D`, and `f_t` is natural for the code passages as `P^+` is.

At a `FineCodeData`, a fine strand `i` and a padded cable `c : D ⊗ C → C ⊗ D` with the state `p`:

* `stateThrough_mulVec`, `stateLeft_mulVec`: the matrices of a state passed by a passage and of a
  state on the left, on vectors;
* `FineCodeData.vacuum_matrix`: the vacuum passage `c (1 ⊗ p) P_0 = (p ⊗ 1) P_0`, from
  `FineCodeData.vacuum_passes`;
* `FineCodeData.decomposition_matrix`: the initial reader `c (1 ⊗ p) = (1 ⊗ ρ)(w ⊗ 1)`, with `ρ` the
  code reader of the atoms and `w = r⁻¹ (1 ⊗ vec(P)^*)(c (1 ⊗ p) ⊗ 1) cup` the state of `C ⊗ K` read
  by the copied atoms (`readerStateMat`), natural when `c` and the column of `p` are
  (`hom_readerStateMat`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.TwoSorted
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Density
open SymPlGH.Evaluation.Odd.Record (kron_one_mul_apply'')
open scoped Kronecker

section Vectors

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

end Vectors

section Units

variable {V X' : Type} [Fintype X'] [DecidableEq X']

/-- The entry of a matrix `M` times the adjoint right unitor matrix at `(v, x)` is `M v (x, ())`. -/
theorem mul_rightUnitorMat_adj_apply (M : Matrix V (X' × Unit) ℂ) (v : V) (x : X') :
    (M * (CodeFamily.Carrier.rightUnitorMat X')ᴴ) v x = M v (x, ()) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp [CodeFamily.Carrier.rightUnitorMat]
  · intro x' _ hx
    simp [CodeFamily.Carrier.rightUnitorMat, hx]
  · simp

end Units

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- The state `p` of `C = End(Y)` as a column. -/
def densityCol {υ : Type} (p : Matrix υ υ ℂ) : Matrix (υ × υ) Unit ℂ := Matrix.of fun x _ => p x.1 x.2

variable (i : Bool) {υ : Type} [Fintype υ] [DecidableEq υ]

/-- The state `p` passed by the cable, `c (1 ⊗ p) : D → C ⊗ D`. -/
abbrev stateMat (c : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ)
    (p : Matrix υ υ ℂ) : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i) ℂ :=
  c * (((1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ⊗ₖ densityCol p) *
    (CodeFamily.Carrier.rightUnitorMat (FineProbeLabel S T i))ᴴ)

section Decomposition

variable {c : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ} {p : Matrix υ υ ℂ}
  {W : d.codeFamily.X i → Matrix (υ × υ) (υ × υ) ℂ}

end Decomposition

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
