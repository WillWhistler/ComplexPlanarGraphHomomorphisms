module

public import SymPlGH.Paper.Section14StepsFiveWire
public import SymPlGH.Core.ProbeHalfBraidRestriction

/-!
# The induced passages on the matrices of a wire, and the relation (14.host)

For a passage `L` of a colour through a wire `X` the *induced passage on the matrices* of `X` is
`L̂_{zx}(Z) = ∑_{x'} L_{x'x} Z L_{x'z}` (`inducedOp`); on the wire `X × X` of the matrices (a matrix `Z`
read as the vector `vec Z`) it is the passage `inducedPass L` (`induced_mulVec`).

The lemma on five wires (Lemma 13.9), for the colour wires with the passage of `C^{∘a}` between them
(`crossing`, with the coefficients `⟨z, ŷ | y, x⟩_a`) and the induced passages `R̂`, `L̂`, is the
half-braid `ProbeHalfBraid (crossing C a) (inducedPass R) (inducedPass L)`; in entries it is the
relation (14.host) (`fiveWireHost_of_probeHalfBraid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.CopyPartition
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]

/-- **The induced passage on matrices**, `L̂_{zx}(Z) = ∑_{x'} L_{x'x} Z L_{x'z}`. -/
def inducedOp (L : ι → ι → Matrix X X ℂ) (z x : ι) (Z : Matrix X X ℂ) : Matrix X X ℂ :=
  ∑ x', L x' x * Z * L x' z

/-- The induced passage as an array of operators on the wire `X × X` of the matrices. -/
def induced (L : ι → ι → Matrix X X ℂ) (z x : ι) : Matrix (X × X) (X × X) ℂ :=
  Matrix.of fun m m' => ∑ x', L x' x m.1 m'.1 * L x' z m'.2 m.2

/-- **The induced passage** as a passage of the colour through the wire of the matrices: a matrix from
`ι ⊗ (X × X)` to `(X × X) ⊗ ι` with the entries `L̂_{zx}`. -/
def inducedPass (L : ι → ι → Matrix X X ℂ) : Matrix ((X × X) × ι) (ι × (X × X)) ℂ :=
  fun p q => induced L p.2 q.1 p.1 q.2

/-- A matrix of `X`, read as a vector of the wire `X × X`. -/
def vec (Z : Matrix X X ℂ) : X × X → ℂ := fun m => Z m.1 m.2

theorem vec_injective : Function.Injective (vec : Matrix X X ℂ → X × X → ℂ) := by
  intro Z Z' h
  ext a b
  exact congrFun h (a, b)

theorem vec_add (Z Z' : Matrix X X ℂ) : vec (Z + Z') = vec Z + vec Z' := rfl

theorem vec_smul (c : ℂ) (Z : Matrix X X ℂ) : vec (c • Z) = c • vec Z := rfl

theorem vec_sum {κ : Type} (s : Finset κ) (f : κ → Matrix X X ℂ) : vec (∑ k ∈ s, f k) = ∑ k ∈ s, vec (f k) := by
  funext m
  simp [vec, Matrix.sum_apply, Finset.sum_apply]

theorem passageBlock_inducedPass (L : ι → ι → Matrix X X ℂ) (z x : ι) :
    passageBlock (inducedPass L) z x = induced L z x := rfl

theorem induced_mulVec (L : ι → ι → Matrix X X ℂ) (z x : ι) (Z : Matrix X X ℂ) :
    induced L z x *ᵥ vec Z = vec (inducedOp L z x Z) := by
  funext m
  simp only [mulVec, dotProduct, induced, Matrix.of_apply, vec, inducedOp, Matrix.sum_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext j; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **The passage of `C^{∘a}` between the two colour wires**, `e_y ⊗ e_x ↦ ∑ ⟨z, ŷ | y, x⟩_a e_z ⊗ e_ŷ`,
as a matrix from (right, left) to (left, right). -/
def crossing (C : Matrix ι ι ℂ) (a : ℤ) : Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q => coef C a p.1 p.2 q.1 q.2

theorem composite_mulVec (L R : ι → ι → Matrix X X ℂ) (a b c d : ι) (Z : Matrix X X ℂ) :
    (induced R a b * induced L c d) *ᵥ vec Z = vec (inducedOp R a b (inducedOp L c d Z)) := by
  rw [← Matrix.mulVec_mulVec, induced_mulVec, induced_mulVec]

/-- **The lemma on five wires gives (14.host)**: the half-braid of the passage of `C^{∘a}` with the
induced passages `R̂`, `L̂` on the matrices of `X` is the relation (14.host) for `L`, `R`. -/
theorem fiveWireHost_of_probeHalfBraid {C : Matrix ι ι ℂ} {a : ℤ} {L R : ι → ι → Matrix X X ℂ}
    (h : ProbeHalfBraid (crossing C a) (inducedPass R) (inducedPass L)) : FiveWireHost C a L R := by
  intro Z z yh y x
  have e := congrArg (· *ᵥ vec Z) (h y yh x z)
  simp only [sum_mulVec, smul_mulVec, passageBlock_inducedPass, composite_mulVec, ← vec_smul,
    ← vec_sum] at e
  have e' := vec_injective e
  simp only [crossing, Fintype.sum_prod_type, inducedOp, Finset.mul_sum, Finset.sum_mul,
    Finset.smul_sum] at e'
  calc _ = ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, coef C a x₁ x₂ y x • (L x₃ x₁ * (R x₄ x₂ * Z * R x₄ yh) * L x₃ z) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        simp only [Matrix.mul_assoc]
    _ = ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, coef C a z yh x₁ x₂ • (R x₃ y * (L x₄ x * Z * L x₄ x₂) * R x₃ x₁) := e'.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        simp only [Matrix.mul_assoc]

end SymPlGH.Paper.StepsFiveWire
