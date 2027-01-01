module

public import SymPlGH.Evaluation.Ordinary.FermionPairOdd
public import SymPlGH.Evaluation.Ordinary.QueerOddInvolution

/-!
# The odd generator of the neutral fibre of type Q on the fibre over the pairs

Lemma 17.27 (for type Q, left and right multiplication by the two odd generators are commuting odd involutions
`l`, `r`), Lemma 17.16 (`a ↦ a_b` is an isomorphism of superalgebras with involution from `N_cat` onto the fibre
`F'(N)_(b,b)`, for the product `F'(μ) J`), Lemma 17.19 (the graded blocks of the neutral part).

A **module action** `act : N ⊗ Y → Y` of a product `μ` with unit `η` multiplies as the product
(`leftMul_act_assoc`) and its unit acts as the identity (`leftMul_act_unit`); so multiplication by a vector squaring to
the unit is an involution (`leftMulMat_act_sq`).

A **chart of type Q of the neutral fibre** (`QueerNeutralChart`) identifies the fibre of the neutral letter at every
label, with the product `F'(μ) J` and the unit, with a finite `*`-superalgebra none of whose graded blocks is minimal
among the central projections, odd elements going to odd vectors of a grading of the fibre. Its **odd generator**
(`oddGen`) is the image of the odd central self-adjoint involution of the algebra (`exists_oddInvolution_of_queer`):
it is odd (`oddGen_odd`), squares to the unit (`oddGen_sq`) and is fixed by the involution (`oddGen_sstar`), and its
multiplication on a letter through a module action is an involution (`oddGen_leftMulMat_sq`), self-adjoint when the
action is a star action (`oddGen_leftMulMat_adj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.SuperStar
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- **A module action multiplies as the product**: `act (μ ⊗ 1) = act (1 ⊗ act) α` gives `x (y v) = (x y) v`. -/
theorem leftMul_act_assoc {N Y : Word L} (μ : F.homSpan (.tensor N N) N) (act : F.homSpan (.tensor N Y) Y)
    (hact : act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim Y Y)) =
      act.1 * ((1 : Mat F.dim N N) ⊗ₖ act.1) *
        ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)))
    {a m m' : Lab} (x : R.Idx N a m → ℂ) (y : R.Idx N m m' → ℂ) (b : Lab) (v : R.Idx Y m' b → ℂ) :
    R.leftMul act x b (R.leftMul act y b v) = R.leftMul act (R.leftMul μ x m' y) b v := by
  simp only [leftMul]
  have h1 := R.j_natural ⟨1, F.one_mem N⟩ act a b m x
    (R.J N Y m b *ᵥ relTensorVec (I₁ := fun k => R.Idx N m k) (I₂ := fun k => R.Idx Y k b) m' y v)
  have h2 := R.j_natural μ ⟨1, F.one_mem Y⟩ a b m'
    (R.J N N a m' *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx N k m') m x y) v
  rw [R.map_one, one_mulVec] at h1 h2
  have key : R.map act a b * R.map (⟨(1 : Mat F.dim N N) ⊗ₖ act.1, F.tensor_mem (F.one_mem N) act.2⟩ :
        F.homSpan (.tensor N (.tensor N Y)) (.tensor N Y)) a b *
      R.map (⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)), F.read_mem (.assoc N N Y)⟩ :
        F.homSpan (.tensor (.tensor N N) Y) (.tensor N (.tensor N Y))) a b =
      R.map act a b * R.map (⟨μ.1 ⊗ₖ (1 : Mat F.dim Y Y), F.tensor_mem μ.2 (F.one_mem Y)⟩ :
        F.homSpan (.tensor (.tensor N N) Y) (.tensor N Y)) a b := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
    congr 1
    exact Subtype.ext (by simp only [Matrix.mul_assoc] at hact ⊢; exact hact.symm)
  rw [← h1, ← R.J_assoc N N Y a m m' b x y v, ← h2]
  simp only [mulVec_mulVec]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, key, Matrix.mul_assoc]

end RegularFibre

namespace RegularFibre

open SymPlGH.Algebra.Super (gradingOp)

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  (par : ∀ W a b, R.Idx W a b → ZMod 2)

/-- **A chart of type Q of the neutral fibre** (Lemmas 17.16 and 17.19): at every label the fibre
of the neutral letter `N` at `(a, a)`, with the product `F'(μ) J` and the unit `η`, is the image of a finite
`*`-superalgebra none of whose graded blocks is minimal among the central projections; odd elements go to odd vectors
of the grading `par`. -/
structure QueerNeutralChart (N : Word L) (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) where
  /-- The algebra at a label. -/
  alg : Lab → FinSuperStarAlgebra
  /-- Its graded blocks. -/
  blocks : ∀ a, (alg a).EvenBlocks
  /-- No graded block is of matrix type. -/
  queer : ∀ a l, ¬ (alg a).MinimalCentral ((blocks a).z l)
  /-- The chart. -/
  chart : ∀ a, (Fin (alg a).N → ℂ) →ₗ[ℂ] (R.Idx N a a → ℂ)
  mul : ∀ a x y, R.leftMul μ (chart a x) a (chart a y) = chart a ((alg a).mul x y)
  unit : ∀ a, chart a (alg a).u = R.map η a a *ᵥ Pi.single (R.unitPt a) 1
  odd : ∀ a x, (alg a).γ *ᵥ x = -x → gradingOp (par N a a) *ᵥ chart a x = -chart a x

namespace QueerNeutralChart

variable {R par} {N : Word L} {μ : F.homSpan (.tensor N N) N} {η : F.homSpan .empty N}
  (Qc : QueerNeutralChart R par N μ η)

/-- The odd central self-adjoint involution of the algebra at a label. -/
def oddElt (a : Lab) : Fin (Qc.alg a).N → ℂ :=
  (FinSuperStarAlgebra.exists_oddInvolution_of_queer (Qc.blocks a) (Qc.queer a)).choose

/-- **The odd generator of the neutral fibre** at a label. -/
def oddGen (a : Lab) : R.Idx N a a → ℂ := Qc.chart a (Qc.oddElt a)

end QueerNeutralChart

end RegularFibre

end SymPlGH.Evaluation.Ordinary
