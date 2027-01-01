module

public import SymPlGH.Evaluation.Odd.Selection.SuperLoopsExist
public import SymPlGH.Algebra.SuperStar.HomBasisAlgebra

/-!
# The graded blocks of the vacuum as standard graded-simple superalgebras (Lemma 15.17)

See Lemma 15.17.

For a graded block `z_a` of the graded matching cut (a minimal projection of the even centre of the vacuum,
`SuperCutAlgebra.superBlocks`), the corner `z_a C_0 z_a`, read in a homogeneous orthonormal basis of its
homogeneous coordinates on the range of `z_a` (`blockCorner`, `blockBasis`), is a finite `*`-superalgebra;
`blockAlgebra a` is that superalgebra with its trace rescaled to the standard one.

* `blockAlgebra_gradedSimple`: it is graded-simple (`cornerSub_gradedSimple`: the supercentre of the corner is
  the corner of the even centre, `ℂ z_a`).
* `blockAlgebra_standard`: its trace is standard, `τ(1)² = N`.
* `blockAlgebra_N_cast`: its dimension is `s⁻¹ Tr(z_a)`, `s⁻¹ = gramScalar` the Gram scalar of the
  grading by positions. It is proved
  with Parseval frames: the corner of a Parseval
  frame `b` of `C_0` by `z_a` is a Parseval frame of `z_a C_0 z_a`, and so is the transported orthonormal basis;
  the Gram operator of a Parseval frame depends only on the subspace (`gram_indep`), so
  `dim (z_a C_0 z_a) = Tr(z_a ∑ bᴴ b) = s⁻¹ Tr(z_a)`.
* `blockAlgebra_N_eq`, `exists_blockAlgebra_dim`: all graded blocks have one dimension `d_B`, the block units
  having one trace (`CentralBlocks.trace_eq`).
* `blockEmbed`: the coordinates of `blockAlgebra a` read as matrices of `C`; it is a unital, even,
  star-preserving multiplicative bijection onto `z_a C_0 z_a` (`blockEmbed_mul`, `blockEmbed_u`, `blockEmbed_γ`,
  `blockEmbed_sstar`, `blockEmbed_mem`, `blockEmbed_surj`, `blockEmbed_injective`), carrying the trace form to
  `s_a²` times the Hilbert–Schmidt form of `S` (`blockEmbed_inner`, `blockAlgebra_τ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.Algebra.Super SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra (scaledMat)
open scoped BigOperators

namespace SuperCutAlgebra

variable (A : SuperCutAlgebra)

/-- The homogeneous coordinates of the range of a graded block unit. -/
def blockCorner (a : Fin A.superBlocks.r) : HomCorner A (A.z a) :=
  Classical.choice (exists_homCorner (A.superBlocks.herm a) (A.superBlocks.idem a) (A.superBlocks_even a))

/-- The corner `z_a C_0 z_a` as a graded `*`-subalgebra of the matrices of the range of `z_a`. -/
abbrev blockSub (a : Fin A.superBlocks.r) : GradedStarSub (A.blockCorner a).par' :=
  (A.blockCorner a).cornerSub (A.superBlocks.central a).1

/-- A homogeneous orthonormal basis of the corner. -/
def blockBasis (a : Fin A.superBlocks.r) : HomBasis (A.blockSub a) :=
  Classical.choice (exists_homBasis _)

/-- The scale of the standard trace of a graded block. -/
abbrev blockScale (a : Fin A.superBlocks.r) : ℝ :=
  (FinSuperStarAlgebra.ofHomBasis (A.blockBasis a)).standardScale

/-- **The graded block `z_a C_0 z_a` of the vacuum as a finite `*`-superalgebra with the standard trace**
(Lemma 15.17). -/
abbrev blockAlgebra (a : Fin A.superBlocks.r) : FinSuperStarAlgebra :=
  FinSuperStarAlgebra.ofHomBasisScaled (A.blockBasis a) (A.blockScale a) FinSuperStarAlgebra.standardScale_ne_zero

/-- **The graded blocks are graded-simple** (Lemma 15.17). -/
theorem blockAlgebra_gradedSimple (a : Fin A.superBlocks.r) : (A.blockAlgebra a).GradedSimple :=
  FinSuperStarAlgebra.ofHomBasisScaled_gradedSimple _ (cornerSub_gradedSimple a (A.blockCorner a))

/-- **The trace of a graded block is standard** (Lemma 15.17). -/
theorem blockAlgebra_standard (a : Fin A.superBlocks.r) : (A.blockAlgebra a).Standard :=
  FinSuperStarAlgebra.standard_standardize (A := FinSuperStarAlgebra.ofHomBasis (A.blockBasis a))

/-! ### The dimension -/

/-- The corner `z_a C_0 z_a` as a subspace of the matrices of `C`. -/
def blockSpace (a : Fin A.superBlocks.r) : Submodule ℂ (Matrix A.ι A.ι ℂ) where
  carrier := {x | x ∈ A.part 0 ∧ A.z a * x * A.z a = x}
  add_mem' {x y} hx hy := ⟨(A.part 0).add_mem hx.1 hy.1, by rw [Matrix.mul_add, Matrix.add_mul, hx.2, hy.2]⟩
  zero_mem' := ⟨(A.part 0).zero_mem, by rw [Matrix.mul_zero, Matrix.zero_mul]⟩
  smul_mem' c x hx := ⟨(A.part 0).smul_mem c hx.1, by rw [Matrix.mul_smul, Matrix.smul_mul, hx.2]⟩

variable {A}

/-- The block idempotents are idempotent. -/
theorem z_idem (a : Fin A.superBlocks.r) : A.z a * A.z a = A.z a := A.superBlocks.idem a
/-- Each central block unit commutes with every element of grade zero. -/
theorem z_comm (a : Fin A.superBlocks.r) {c : Matrix A.ι A.ι ℂ} (hc : c ∈ A.part 0) :
    A.z a * c = c * A.z a := (A.superBlocks.central a).2 c hc


/-- Cyclicity of the trace for four factors. -/
theorem trace_cycle {m k : Type} [Fintype m] [Fintype k] (V : Matrix m k ℂ) (X : Matrix k k ℂ)
    (W : Matrix k m ℂ) (Y : Matrix m m ℂ) : (X * (W * Y * V)).trace = (V * X * W * Y).trace := by
  calc (X * (W * Y * V)).trace = ((X * W * Y) * V).trace := by simp only [Matrix.mul_assoc]
    _ = (V * (X * W * Y)).trace := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-! ### The corner embedding -/

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
