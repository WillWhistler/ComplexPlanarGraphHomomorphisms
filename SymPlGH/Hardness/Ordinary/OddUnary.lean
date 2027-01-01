module

public import SymPlGH.Hardness.Ordinary.ClassLevelAccess
public import SymPlGH.Hardness.Ordinary.Channel.NestedBlocks
public import SymPlGH.Hardness.Ordinary.Chart.SepClass

@[expose] public section

attribute [local simp] Function.swap

/-!
# The even unary of the odd path

Section 33 and Lemma 32.7 (the even
unary of the odd path `Hᴴ (H∘T) (H∘T)ᴴ H`) and Lemmas 31.2 and 31.3.

The even unary of the odd path is the row sum of the pendant square
`|v_z(y)|²` (`nestedUnary_eq_sum`), where `v_z = (H∘T)ᴴ h_z`
(`Channel.nestedVec`). At the top level of the chart the pendant square of
an exact adjoinable `T` is exact adjoinable (`exactAdjoinable_nestedSquare`):
it is the class matrix of the plane network made of the two paths
`z – x – y` with edges `H̄, H∘T` and `H, H̄∘T` in parallel, whose phases at the
terminals cancel. The constancy of the even unary is therefore the row-unary
test applied to the pendant square (`oddUnary_of_rowUnary`,
`oddUnary_exactAdjoinable`); symmetry, positive semidefiniteness and
nonnegativity of `T` are not used.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate Classical

section Generic

variable {ι : Type} [Fintype ι]

/-- The pendant square `|v_z(y)|²` of the odd path. -/
def nestedSquare (H : Matrix ι ι ℂ) (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun z y => Complex.normSq (Channel.nestedVec H T z y)

/-- **The odd unary from the row unary**: if a class of binaries is closed
under the pendant square and has constant positive row sums on its
nonnegative members, the positive even unary of the odd path is constant. -/
theorem oddUnary_of_rowUnary {Av : Matrix ι ι ℝ → Prop} (H : Matrix ι ι ℂ)
    (rowUnary : ∀ {A}, Av A → (∀ a b, 0 ≤ A a b) → (∀ a, 0 < ∑ b, A a b) →
      ∀ a a', ∑ b, A a b = ∑ b, A a' b)
    (square : ∀ {T}, Av T → Av (nestedSquare H T)) :
    ∀ {T}, Av T → T.IsSymm → T.PosSemidef → (∀ a b, 0 ≤ T a b) →
      (∀ z, 0 < Channel.nestedUnary H T z) →
      ∀ z z', Channel.nestedUnary H T z = Channel.nestedUnary H T z' :=
  fun hT _ _ _ pos z z' =>
    rowUnary (square hT) (fun _ _ => Complex.normSq_nonneg _) pos z z'

end Generic

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- The path `z – x – y` with edges `H̄` and `H∘R`, on physical colours. -/
def pathOutQbar (L : OrdLift P) (R : Matrix (Fin L.order) (Fin L.order) Qbar) (z y : Fin q) : Qbar :=
  ∑ x, edgeQbar P x z ^ (L.period - 1) * (edgeQbar P x y * R (L.rowClass x) (L.rowClass y))

/-- The path `z – x – y` with edges `H` and `H̄∘R`, on physical colours. -/
def pathInQbar (L : OrdLift P) (R : Matrix (Fin L.order) (Fin L.order) Qbar) (z y : Fin q) : Qbar :=
  ∑ x, edgeQbar P x z * (edgeQbar P x y ^ (L.period - 1) * R (L.rowClass x) (L.rowClass y))

/-- The class matrix of the two paths in parallel. -/
def squareClass (L : OrdLift P) (R : Matrix (Fin L.order) (Fin L.order) Qbar) :
    Matrix (Fin L.order) (Fin L.order) Qbar :=
  fun i j => pathOutQbar L R (classRep P L i) (classRep P L j) *
    pathInQbar L R (classRep P L i) (classRep P L j)

private alias phaseInv := SymPlGH.Hardness.Ordinary.Chart.phase_pow_pred

private theorem core_conj (a b : Fin L.order) : L.core a b ^ (L.period - 1) = conj (L.core a b) :=
  (star_eq_pow_pred_of_torsion L.period_pos
    (OrdinaryLift.core_torsion' (M := edge P) L a b)).symm

private theorem edge_c (x y : Fin q) : SymPlGH.Bridge.qbarComplexEmbedding (edgeQbar P x y) =
    L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) :=
  edge_entry P L x y

section Image

variable {R : Matrix (Fin L.order) (Fin L.order) Qbar} {T : Matrix (Fin L.order) (Fin L.order) ℝ}
  (hread : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = T a b)
include hread

/-- The outgoing path at `z, y` embeds as `scale ^ p · (phase z)⁻¹ · phase y · r` times the
    conjugate nested vector at the row classes of `z, y`, where `r` is the row-class size. -/
theorem pathOutQbar_image (z y : Fin q) :
    SymPlGH.Bridge.qbarComplexEmbedding (pathOutQbar L R z y) =
      L.scale ^ (L.period - 1) * L.scale * (L.rowPhase z)⁻¹ * L.rowPhase y * L.rowSize *
        conj (Channel.nestedVec L.core T (L.rowClass z) (L.rowClass y)) := by
  have term (x : Fin q) : SymPlGH.Bridge.qbarComplexEmbedding
      (edgeQbar P x z ^ (L.period - 1) * (edgeQbar P x y * R (L.rowClass x) (L.rowClass y))) =
      L.scale ^ (L.period - 1) * L.scale * (L.rowPhase z)⁻¹ * L.rowPhase y *
        (conj (L.core (L.rowClass x) (L.rowClass z)) * L.core (L.rowClass x) (L.rowClass y) *
          (T (L.rowClass x) (L.rowClass y) : ℂ)) := by
    rw [map_mul, map_pow, map_mul, edge_c, edge_c, hread, mul_pow, mul_pow, mul_pow, phaseInv,
      phaseInv, core_conj]
    have := phase_ne_zero P L x
    have := phase_ne_zero P L z
    field_simp
  simp only [pathOutQbar, map_sum, term]
  rw [← Finset.mul_sum, sum_rowClass (L := L) (fun a => conj (L.core a (L.rowClass z)) *
    L.core a (L.rowClass y) * (T a (L.rowClass y) : ℂ)), nsmul_eq_mul]
  simp only [Channel.nestedVec, Channel.nestedEdge, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, map_sum, map_mul, star_mul', Complex.star_def, Complex.conj_conj,
    Complex.conj_ofReal]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The incoming path at `z, y` embeds as `scale ^ p · phase z · (phase y)⁻¹ · r` times the nested
    vector at the row classes of `z, y`, where `r` is the row-class size. -/
theorem pathInQbar_image (z y : Fin q) :
    SymPlGH.Bridge.qbarComplexEmbedding (pathInQbar L R z y) =
      L.scale ^ (L.period - 1) * L.scale * L.rowPhase z * (L.rowPhase y)⁻¹ * L.rowSize *
        Channel.nestedVec L.core T (L.rowClass z) (L.rowClass y) := by
  have term (x : Fin q) : SymPlGH.Bridge.qbarComplexEmbedding
      (edgeQbar P x z * (edgeQbar P x y ^ (L.period - 1) * R (L.rowClass x) (L.rowClass y))) =
      L.scale ^ (L.period - 1) * L.scale * L.rowPhase z * (L.rowPhase y)⁻¹ *
        (L.core (L.rowClass x) (L.rowClass z) * conj (L.core (L.rowClass x) (L.rowClass y)) *
          (T (L.rowClass x) (L.rowClass y) : ℂ)) := by
    rw [map_mul, map_mul, map_pow, edge_c, edge_c, hread, mul_pow, mul_pow, mul_pow, phaseInv,
      phaseInv, core_conj]
    have := phase_ne_zero P L x
    have := phase_ne_zero P L y
    field_simp
  simp only [pathInQbar, map_sum, term]
  rw [← Finset.mul_sum, sum_rowClass (L := L) (fun a => L.core a (L.rowClass z) *
    conj (L.core a (L.rowClass y)) * (T a (L.rowClass y) : ℂ)), nsmul_eq_mul]
  simp only [Channel.nestedVec, Channel.nestedEdge, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The two paths in parallel read the pendant square, up to a scale. -/
theorem paths_image (z y : Fin q) :
    SymPlGH.Bridge.qbarComplexEmbedding (pathOutQbar L R z y * pathInQbar L R z y) =
      (L.scale ^ (L.period - 1) * L.scale) ^ 2 * (L.rowSize : ℂ) ^ 2 *
        (nestedSquare L.core T (L.rowClass z) (L.rowClass y) : ℂ) := by
  rw [map_mul, pathOutQbar_image hread, pathInQbar_image hread, nestedSquare,
    Complex.normSq_eq_conj_mul_self]
  have := phase_ne_zero P L z
  have := phase_ne_zero P L y
  field_simp

/-- The pullback of the square class is the product of the two paths. -/
theorem classPullback_squareClass :
    classPullback L (squareClass L R) = fun z y => pathOutQbar L R z y * pathInQbar L R z y := by
  ext z y
  apply SymPlGH.Bridge.qbarComplexEmbedding.injective
  simp only [classPullback, squareClass]
  rw [paths_image hread, paths_image hread, classRep_spec, classRep_spec]

end Image

/-- The two paths in parallel are a plane network over the edge and the
pullback of `R`. -/
theorem ClassAdjoinable.squareClass {R : Matrix (Fin L.order) (Fin L.order) Qbar}
    {T : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hread : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = T a b)
    (hR : ClassAdjoinable L R) : ClassAdjoinable L (squareClass L R) := by
  refine .physicalNetwork ![R] (fun i => by fin_cases i; exact hR) ?_
  rw [classPullback_squareClass hread]
  let S := insert (edgeQbar P) (Set.range fun i => classPullback L (![R] i))
  have e : PlanarBinaryGraphValue S (edgeQbar P) := .of_label _ _ (Set.mem_insert _ _)
  have t : PlanarBinaryGraphValue S (classPullback L R) :=
    .of_label _ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have bundle := e.pointwise_pow (L.period - 1)
    (Nat.sub_pos_of_lt L.toPeriodicLift.two_le_period)
  have out := bundle.transpose.mul (e.hadamard t)
  have inn := e.transpose.mul (bundle.hadamard t)
  have key : (fun z y => pathOutQbar L R z y * pathInQbar L R z y) =
      Matrix.of fun z y =>
        ((Matrix.of fun i j => edgeQbar P i j ^ (L.period - 1)).transpose *
          Matrix.of fun i j => edgeQbar P i j * classPullback L R i j) z y *
        ((edgeQbar P).transpose * Matrix.of fun i j =>
          Matrix.of (fun i j => edgeQbar P i j ^ (L.period - 1)) i j * classPullback L R i j) z y := by
    funext z y
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, pathOutQbar, pathInQbar,
      classPullback]
  rw [key]
  exact out.hadamard inn

/-- **The pendant square of an exact adjoinable matrix is exact adjoinable**. -/
theorem exactAdjoinable_nestedSquare {T : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hT : ExactAdjoinable L T) : ExactAdjoinable L (nestedSquare L.core T) := by
  obtain ⟨R, hR, hread⟩ := hT
  obtain ⟨γc, hγc⟩ := exists_qbar_reading (isAlgebraic_scale L)
  let γ : Qbar := (γc ^ (L.period - 1) * γc) ^ 2 * (L.rowSize : Qbar) ^ 2
  have hγ : SymPlGH.Bridge.qbarComplexEmbedding γ =
      (L.scale ^ (L.period - 1) * L.scale) ^ 2 * (L.rowSize : ℂ) ^ 2 := by
    simp only [γ, map_mul, map_pow, hγc, map_natCast]
  have hγ0 : (L.scale ^ (L.period - 1) * L.scale) ^ 2 * (L.rowSize : ℂ) ^ 2 ≠ 0 := by
    have := L.scale_ne_zero
    have : (L.rowSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
    positivity
  refine ⟨γ⁻¹ • squareClass L R, (ClassAdjoinable.squareClass hread hR).smul _, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hγ, squareClass, paths_image hread,
    classRep_spec, classRep_spec]
  exact inv_mul_cancel_left₀ hγ0 _

/-- **The odd unary at the top level of the chart** (the field `oddUnary` of a
channel level with `H = L.core` and `Av = ExactAdjoinable L`), from the row
unary of that level. -/
theorem oddUnary_exactAdjoinable
    (rowUnary : ∀ {A}, ExactAdjoinable L A → (∀ a b, 0 ≤ A a b) → (∀ a, 0 < ∑ b, A a b) →
      ∀ a a', ∑ b, A a b = ∑ b, A a' b) :
    ∀ {T}, ExactAdjoinable L T → T.IsSymm → T.PosSemidef → (∀ a b, 0 ≤ T a b) →
      (∀ z, 0 < Channel.nestedUnary L.core T z) →
      ∀ z z', Channel.nestedUnary L.core T z = Channel.nestedUnary L.core T z' :=
  oddUnary_of_rowUnary L.core rowUnary exactAdjoinable_nestedSquare

end SymPlGH.Hardness.Ordinary
