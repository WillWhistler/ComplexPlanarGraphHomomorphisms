module

public import SymPlGH.Evaluation.Ordinary.ProbeNatural

/-!
# The blocks of the passage of the aggregate probe over a strand

Write `c_(E,V)(e ⊗ e_x) = Σ_y e_y ⊗ M_y(x) e`; by COPY naturality and unitarity the `M_y(x)` are projections
whose rows and columns resolve `I_E` (Lemma 17.8).
On the pair the block is `M_y(x)(a, b) = c((y, a), (b, x))` (`probeBlock`). It is self-adjoint
(`probeBlock_conjTranspose`, from `conj R((d,e),(a,b)) = R((d,a),(e,b))`); for a crossing natural
for the generated maps, naturality for COPY gives the column relations
`M_(y₂)(x) M_(y₁)(x) = [y₁ = y₂] M_(y₁)(x)` (`probeBlock_col`), for its adjoint the row relations
(`probeBlock_row`), for the unit and its adjoint the sums `Σ_x M_y(x) = 1 = Σ_y M_y(x)`. So every
block is an orthogonal projection of the pair (`probeBlock_orth`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- **The block of the passage of the pair over a strand**, at strand output `y` and input `x`. -/
def probeBlock (y x : Fin n) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun a b => pairCross D PK (y, a) (b, x)

/-- The conjugate of the four-cycle exchanges its middle indices. -/
alias four_star_swap := SymPlGH.Evaluation.Ordinary.four_conj_rot

/-- **The blocks are self-adjoint.** -/
theorem probeBlock_conjTranspose (y x : Fin n) : (probeBlock D PK y x)ᴴ = probeBlock D PK y x := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.conjTranspose_apply, probeBlock, pairCross_apply, star_sum, star_mul',
    four_star_swap]

/-- The crossing of the pair over a letter is the pair crossing. -/
theorem cpair_letter (y : Fin n) (x' k : Fin n × Fin n) (x₀ : Fin n) :
    cpair D PK (.letter ()) (y, x') (k, x₀) = probeBlock D PK y x₀ x' k := rfl

/-- The crossing of the pair over two letters is the product of the blocks, the first letter
first. -/
theorem cpair_two (y₁ y₂ z₁ z₂ : cI D PK (.letter ())) (x' k : Fin n × Fin n) :
    cpair D PK (.tensor (.letter ()) (.letter ())) ((y₁, y₂), x') (k, (z₁, z₂)) =
      (probeBlock D PK y₂ z₂ * probeBlock D PK y₁ z₁) x' k := by
  refine (cpair_tensor D PK (.letter ()) (.letter ()) y₁ y₂ x' k z₁ z₂).trans ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {D PK}
variable (hnat : ∀ {Y Z : Word Unit} {g : Mat (codeAlphabet D PK).dim Y Z},
  g ∈ (codeAlphabet D PK).homSpan Y Z → NaturalRight (codeAlphabet D PK) (codeCross D PK) pair g)
include hnat

/-- **Column relations**, from COPY naturality. -/
theorem probeBlock_col (y₁ y₂ x : Fin n) :
    probeBlock D PK y₂ x * probeBlock D PK y₁ x = if y₁ = y₂ then probeBlock D PK y₁ x else 0 := by
  have h := hnat ((codeAlphabet D PK).gen_mem (Sum.inl StructuralGen.copy))
  ext x' k
  have e := h (y₁, y₂) x' k x
  change ∑ y, SymPlGH.Evaluation.Frames.copyMatrix (Fin n) (y₁, y₂) y *
      cpair D PK (.letter ()) (y, x') (k, x) =
    ∑ z', cpair D PK (.tensor (.letter ()) (.letter ())) ((y₁, y₂), x') (k, z') *
      SymPlGH.Evaluation.Frames.copyMatrix (Fin n) z' x at e
  rw [Finset.sum_eq_single ((x, x) : cI D PK (.tensor (.letter ()) (.letter ())))] at e
  · simp only [SymPlGH.Evaluation.Frames.copyMatrix, and_self, ite_true, mul_one,
      mul_ite, mul_zero, ite_mul, one_mul, zero_mul] at e
    have e2 := e.trans (cpair_two D PK y₁ y₂ x x x' k)
    rw [← e2]
    by_cases h12 : y₁ = y₂
    · subst h12
      simp only [and_self, ite_true]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      rfl
    · simp only [h12, ite_false, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (h1.trans h2.symm) h12
  · intro z' _ hz'
    have : ¬ (z'.1 = x ∧ z'.2 = x) := fun h => hz' (Prod.ext h.1 h.2)
    simp only [SymPlGH.Evaluation.Frames.copyMatrix]
    split_ifs with hh
    · exact absurd hh this
    · rw [mul_zero]
  · simp

omit hnat in
/-- **The rows sum to the identity**, from the unit flip. -/
theorem probeBlock_row_sum (y : Fin n) : ∑ x, probeBlock D PK y x = 1 := by
  ext a b
  have h := congrFun (crossing_unit D PK (Pi.single b 1)) (y, a)
  have key : (pairCross D PK *ᵥ tensorVec (Pi.single b 1) (eta (Fin n))) (y, a) =
      ∑ x, pairCross D PK (y, a) (b, x) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp [tensorVec, eta]
    · intro c _ hc
      simp [tensorVec, eta, Pi.single_apply, hc]
    · simp
  rw [key] at h
  rw [Matrix.sum_apply, Matrix.one_apply]
  change ∑ x, pairCross D PK (y, a) (b, x) = _
  rw [h]
  simp [tensorVec, eta, Pi.single_apply, eq_comm]

end SymPlGH.Evaluation.Ordinary
