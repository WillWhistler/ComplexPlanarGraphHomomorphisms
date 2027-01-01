module

public import SymPlGH.Problem.CompensatedPowerPositiveDefinite
public import SymPlGH.Problem.NonnegativeTensorTriangle
public import SymPlGH.Problem.HermitianModulusSquarePublicQuery

/-!
# Interval curvature from paid compensated powers

Every placed compensated sample yields a symmetric nonnegative
squared-modulus query. At sufficiently large powers, positive
definiteness and public nonhardness impose a triangle inequality.
Its normalized interval limits determine the original phase.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open Filter Topology
open scoped Matrix Classical

/-- Paid compensated labels from a common palette imply the interval
phase law under nonhardness of the literal public oracle. The selected
label can have a positive scale coming from uniform class fibres. -/
theorem cubePhase_flat_of_paid_positivePowerSamples
    {C : Type} [Fintype C] {d b hostColours : ℕ}
    (host : SymPlGH.GHStatement.Presentation hostColours) (G : ExactFieldPresentation)
    (tables : ℕ → Fin b → Matrix C C G.K) (selected : Fin b)
    (chart : Cube d ≃ C) (width : ℕ) (nonzeroWidth : 0 < width)
    (phase : Matrix (Cube d) (Cube d) ℂ) (r : Fin d → ℝ)
    (positive : ∀ j, 0 < r j) (contract : ∀ j, r j < 1)
    (diag : ∀ x, phase x x = 1) (unit : ∀ x y, ‖phase x y‖ = 1)
    (hermitian : phase.IsHermitian)
    (read : ∀ n x y, G.complexEmbedding (tables n selected (chart x) (chart y)) =
      (width : ℂ) * compensatedCubePowerSquare phase r n x y)
    (paid : ∀ n, Nonempty (StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b 0))
      publicInputBits.toFinEncoding
      (numberFieldEncoding G.planarHomBasis).toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b 0} =>
        totalEvaluation (tables n) (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val)
      (SymPlGH.GHStatement.value host)))
    (notHard : ¬ IsTuringHard host) :
    ∀ x y z, InCubeInterval x z y → phase x y = phase x z * phase z y := by
  apply cubePhase_flat_of_eventualPowerTriangle phase r positive contract diag unit
  filter_upwards [eventually_compensatedCubePowerModulusSquare_posDef phase r
    positive contract diag hermitian] with n hdef x z y _
  let F := compensatedCubePowerSquare phase r n
  let coords := (Fintype.equivFin (Cube d)).symm
  let e := coords.trans chart
  have hHerm := compensatedCubePowerSquare_isHermitian phase r hermitian n
  have conjugate (i j : C) : G.complexEmbedding (tables n selected j i) =
      star (G.complexEmbedding (tables n selected i j)) := by
    obtain ⟨a, rfl⟩ := chart.surjective i
    obtain ⟨b, rfl⟩ := chart.surjective j
    rw [read, read, star_mul, star_natCast, hHerm.apply b a, mul_comm]
  let sample := hermitianModulusSquarePresentation G (tables n selected) e
  obtain ⟨query⟩ := paid n
  have publicQuery := hermitianModulusSquarePublicFiniteQuery host G (tables n)
    selected e conjugate query
  have sampleNotHard : ¬ IsTuringHard sample :=
    notTuringHard_of_publicFiniteQuery sample host publicQuery notHard
  let A : Matrix (Fin (Fintype.card (Cube d))) (Fin (Fintype.card (Cube d))) ℝ :=
    fun i j => ((width : ℝ) * ‖F (coords i) (coords j)‖) ^ 2
  have sampleRead (i j : Fin (Fintype.card (Cube d))) :
      sample.field.complexEmbedding (sample.interaction.table i j) = (A i j : ℂ) := by
    have h := hermitianModulusSquarePresentation_read G (tables n selected) e conjugate i j
    change G.complexEmbedding (sample.interaction.table i j) = (A i j : ℂ)
    rw [h]
    change ((‖G.complexEmbedding (tables n selected (chart (coords i))
      (chart (coords j)))‖ ^ 2 : ℝ) : ℂ) = _
    rw [read, norm_mul, Complex.norm_natCast]
  have definite : A.PosDef := by
    let H : Matrix (Cube d) (Cube d) ℝ := fun i j => ‖F i j‖ ^ 2
    have hH : H.PosDef := hdef
    have scaled : (((width : ℝ) ^ 2) • H).PosDef :=
      hH.smul (sq_pos_of_pos (Nat.cast_pos.mpr nonzeroWidth))
    have form : A = (((width : ℝ) ^ 2) • H).submatrix coords coords := by
      ext i j
      change ((width : ℝ) * ‖F (coords i) (coords j)‖) ^ 2 =
        (width : ℝ) ^ 2 * ‖F (coords i) (coords j)‖ ^ 2
      rw [mul_pow]
    rw [form]
    exact scaled.submatrix coords.injective
  have triangle := realNonnegative_triangle_of_publicNonhard sample A sampleRead
    (fun i j => sq_nonneg _) definite sampleNotHard (coords.symm x) (coords.symm z)
      (coords.symm y)
  simp only [A, Equiv.apply_symm_apply, ← mul_pow] at triangle
  have unSquare := (sq_le_sq₀ (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg width) (norm_nonneg _))
      (mul_nonneg (Nat.cast_nonneg width) (norm_nonneg _)))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg width) (norm_nonneg _))
      (mul_nonneg (Nat.cast_nonneg width) (norm_nonneg _)))).mp triangle
  apply le_of_mul_le_mul_left _ (mul_pos (Nat.cast_pos.mpr nonzeroWidth)
    (Nat.cast_pos.mpr nonzeroWidth) : 0 < (width : ℝ) * (width : ℝ))
  convert unSquare using 1 <;> ring

end SymPlGH.TwoSorted
