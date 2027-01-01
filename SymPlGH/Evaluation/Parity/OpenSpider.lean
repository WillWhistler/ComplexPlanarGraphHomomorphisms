module

public import SymPlGH.Evaluation.Parity.EvenField
public import SymPlGH.Evaluation.Parity.BTwoEntries
public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead
public import SymPlGH.Problem.Binary.BinaryFrameCoefficientEmbedding
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import SymPlGH.Core.ChannelReadoutProjection
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.ColoredSeriesComposition
public import PlanarHom.PlanarFaces
public import PlanarHom.TwoTerminalSeriesDegree
public import PlanarHom.TwoTerminalSeriesStrip
public import SymPlGH.Literature.NeutralReconstructionUnitary
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import SymPlGH.Problem.Projecting.ProjectingHalfScaledRegular
public import SymPlGH.Problem.Projecting.ProjectingHalfTriangleSlice
public import SymPlGH.Problem.Projecting.ProjectingMomentFiniteFrame
public import SymPlGH.FiniteType.SortedAlgebra

/-!
# The projecting data of the reverse construction

See Lemma 16.7, with the basis test
and the order test. In the reverse FRT implication the ordinary sheet is not
known to have finite raw type; the data of the open face comparison come from
the regular block instead:

* the mixed triangle matrices commute because the triangle law diagonalizes
  them in the columns of the unitary `G` (`slices_commute_of_triangleLaw`):
  `U_a = G diag(√n Ḡ(a, ·)) Gᴴ` (Section 16);
* the entries of `Λ = √n G` have torsion ratios because every entry of the
  sorted sheet `B(x, α) = μ β_x² G(i(x), α)` has the same `h`-th power at
  the period `h` of its lift (`sorted_entry_pow`); this is the order test;
* `μ` and `G` are algebraic because the columns of `G` sum to one.

`ReverseSpiderData` collects the field presentation, the projecting half and
the conjugate bundle consumed by
`exists_reverseFaceOrderedTensor_atWhiteVisits`; `exists_reverseSpiderData`
builds it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.ProjectingSpider SymPlGH.FiniteType
open scoped Matrix BigOperators

namespace TriangleData

variable {n : ℕ} (D : TriangleData n)

/-- The triangle law diagonalizes the mixed triangle matrix `U_c` in the
columns of `G`. -/
theorem slice_eq_of_triangleLaw (G : Matrix (Fin n) (Fin n) ℂ) (triangle : TriangleLaw D.H G)
    (c : Fin n) :
    triangleSlice D.H D.scale c = G * Matrix.diagonal (fun r => star (D.scale * G c r)) * Gᴴ := by
  ext a b
  have read := congrArg star (triangle a c b)
  change star (physicalTriangle D.H a c b) =
    star ((n : ℂ) * ∑ r, star (G a r) * G c r * G b r) at read
  rw [← star_triangleOperator_apply, star_star] at read
  rw [triangleOperator_eq_scale_slice D.H D.scale D.scale_ne_zero D.symmetric] at read
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul, star_natCast, star_sum, star_star] at read
  apply mul_left_cancel₀ D.scale_ne_zero
  rw [read, Matrix.mul_apply, ← D.scale_sq, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_mul, D.scale_real]
  ring

/-- **The basis test from the triangle law**: the mixed triangle matrices
commute. -/
theorem slices_commute_of_triangleLaw (G : Matrix (Fin n) (Fin n) ℂ) (unitary : Gᴴ * G = 1)
    (triangle : TriangleLaw D.H G) (a b : Fin n) :
    Commute (triangleSlice D.H D.scale a) (triangleSlice D.H D.scale b) := by
  have key (X Y : Matrix (Fin n) (Fin n) ℂ) : G * X * Gᴴ * (G * Y * Gᴴ) = G * (X * Y) * Gᴴ := by
    calc G * X * Gᴴ * (G * Y * Gᴴ) = G * X * (Gᴴ * G) * Y * Gᴴ := by
          simp only [Matrix.mul_assoc]
      _ = G * (X * Y) * Gᴴ := by rw [unitary, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold Commute SemiconjBy
  rw [D.slice_eq_of_triangleLaw G triangle a, D.slice_eq_of_triangleLaw G triangle b, key, key,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 3
  funext r
  ring

end TriangleData

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- **The projecting half of the reverse construction**: the normalized core
with scale `√n`, whose slices commute by the triangle law of `G`. -/
def reverseHalf (hdiag : ∀ a, L.core a a = 1) (order : 2 ≤ L.order)
    (G : Matrix (Fin L.order) (Fin L.order) ℂ) (unitary : Gᴴ * G = 1)
    (triangle : TriangleLaw L.core G) : ProjectingHalf L.order where
  H := (triangleDataOfLift L hdiag).H
  scale := (triangleDataOfLift L hdiag).scale
  order_ge_two := order
  scale_sq := (triangleDataOfLift L hdiag).scale_sq
  scale_real := (triangleDataOfLift L hdiag).scale_real
  symmetric := (triangleDataOfLift L hdiag).symmetric
  diagonal_one := (triangleDataOfLift L hdiag).diagonal_one
  row_hadamard := (triangleDataOfLift L hdiag).row_hadamard
  entry_unit := (triangleDataOfLift L hdiag).entry_unit
  slices_commute := (triangleDataOfLift L hdiag).slices_commute_of_triangleLaw G unitary triangle

/-- The host matrix of the reverse projecting half is the core of the lift. -/
@[simp] theorem reverseHalf_H (hdiag : ∀ a, L.core a a = 1) (order : 2 ≤ L.order)
    (G : Matrix (Fin L.order) (Fin L.order) ℂ) (unitary : Gᴴ * G = 1)
    (triangle : TriangleLaw L.core G) : (reverseHalf L hdiag order G unitary triangle).H = L.core :=
  rfl

/-- The scale of the reverse projecting half is `√order`. -/
@[simp] theorem reverseHalf_scale (hdiag : ∀ a, L.core a a = 1) (order : 2 ≤ L.order)
    (G : Matrix (Fin L.order) (Fin L.order) ℂ) (unitary : Gᴴ * G = 1)
    (triangle : TriangleLaw L.core G) :
    (reverseHalf L hdiag order G unitary triangle).scale = (Real.sqrt L.order : ℂ) :=
  rfl

/-- **The data of the open face comparison** (for Theorem 16.8): a two-sorted field
presentation whose block reads `scale • G`, a projecting half with physical
half `H₀`, the half and the conjugation in the field, and the conjugate
bundle of the block. -/
structure ReverseSpiderData (n : ℕ) (H₀ G : Matrix (Fin n) (Fin n) ℂ) where
  Q : SymPlGH.TwoSorted.Presentation n n
  P : ProjectingHalf n
  half : P.H = H₀
  conjugate : Q.field.K →+* Q.field.K
  compatible : ∀ a, Q.field.complexEmbedding (conjugate a) = star (Q.field.complexEmbedding a)
  H : Matrix (Fin n) (Fin n) Q.field.K
  read_half : H.map Q.field.complexEmbedding = P.H
  triangle : TriangleLaw P.H G
  unitary : Gᴴ * G = 1
  readBlock : Matrix.map Q.block Q.field.complexEmbedding = P.scale • G
  period : ℕ
  factor : Q.field.Kˣ
  bundle : Matrix.map Q.block conjugate = (factor : Q.field.K) •
    (PlanarHom.TwoTerminal.parallelEdges (period - 1)).signature Q.block (fun _ => 1)

/-- The external scalar of the sorted sheet is algebraic: the columns of `G`
sum to one. -/
theorem isAlgebraic_scalar (F : ExactFieldPresentation) (G : Matrix (Fin L.order) (Fin L.order) ℂ)
    (μ : ℂ) (B : Fin q → Fin L.order → F.K) (hμ : μ ≠ 0) (hcol : ∀ r, ∑ c, G c r = 1)
    (hB : ∀ x α, F.complexEmbedding (B x α) = μ * L.rowPhase x ^ 2 * G (L.rowClass x) α) :
    IsAlgebraic ℚ μ := by
  choose rep hrep using rowClass_surjective L
  let r : Fin L.order := ⟨0, L.order_pos⟩
  have hβ (x : Fin q) : L.rowPhase x ≠ 0 := by
    obtain ⟨k, hk, h⟩ := L.rowPhase_torsion x
    intro z
    rw [z, zero_pow hk.ne'] at h
    exact zero_ne_one h
  have entry (c : Fin L.order) :
      μ * G c r = F.complexEmbedding (B (rep c) r) * (L.rowPhase (rep c) ^ 2)⁻¹ := by
    rw [hB, hrep c]
    have := hβ (rep c)
    field_simp
  have sum : μ = ∑ c, F.complexEmbedding (B (rep c) r) * (L.rowPhase (rep c) ^ 2)⁻¹ := by
    rw [← Finset.sum_congr rfl fun c _ => entry c, ← Finset.mul_sum, hcol r, mul_one]
  rw [sum]
  refine (Subalgebra.mem_algebraicClosure (R := ℚ) (S := ℂ)).mp (Subalgebra.sum_mem _ fun c _ => ?_)
  exact (F.isAlgebraic_complexEmbedding _).mul
    ((isAlgebraic_of_pow_eq_one' (L.rowPhase_torsion (rep c))).pow 2).inv

/-- The regular block is algebraic. -/
theorem isAlgebraic_block (F : ExactFieldPresentation) (G : Matrix (Fin L.order) (Fin L.order) ℂ)
    (μ : ℂ) (B : Fin q → Fin L.order → F.K) (hμ : μ ≠ 0) (hcol : ∀ r, ∑ c, G c r = 1)
    (hB : ∀ x α, F.complexEmbedding (B x α) = μ * L.rowPhase x ^ 2 * G (L.rowClass x) α)
    (a α : Fin L.order) : IsAlgebraic ℚ ((Real.sqrt L.order : ℂ) * G a α) := by
  obtain ⟨x, hx⟩ := rowClass_surjective L a
  have hβ : L.rowPhase x ^ 2 ≠ 0 := by
    obtain ⟨k, hk, h⟩ := L.rowPhase_torsion x
    refine pow_ne_zero 2 fun z => ?_
    rw [z, zero_pow hk.ne'] at h
    exact zero_ne_one h
  have h1 : L.rowPhase x ≠ 0 := fun z => hβ (by rw [z]; ring)
  have e : G a α = F.complexEmbedding (B x α) * (μ * L.rowPhase x ^ 2)⁻¹ := by
    rw [hB, hx]
    field_simp
  have hsqrt : IsAlgebraic ℚ (Real.sqrt L.order : ℂ) := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact isAlgebraic_natCast _
  rw [e]
  exact hsqrt.mul ((F.isAlgebraic_complexEmbedding _).mul
    ((isAlgebraic_scalar L F G μ B hμ hcol hB).mul
      ((isAlgebraic_of_pow_eq_one' (L.rowPhase_torsion x)).pow 2)).inv)

/-- **The order test from the sorted sheet**: all entries of `√n G` have the
same `T`-th power, `T` the product of the two periods. -/
theorem block_pow_eq (F : ExactFieldPresentation) (G : Matrix (Fin L.order) (Fin L.order) ℂ)
    (μ : ℂ) (B : Fin q → Fin L.order → F.K) (hμ : μ ≠ 0)
    (hB : ∀ x α, F.complexEmbedding (B x α) = μ * L.rowPhase x ^ 2 * G (L.rowClass x) α)
    (sheet : PeriodicLift fun x y => F.complexEmbedding (B x y)) (a α : Fin L.order) :
    ((Real.sqrt L.order : ℂ) * G a α) ^ (sheet.period * L.period) =
      ((Real.sqrt L.order : ℂ) / μ) ^ (sheet.period * L.period) *
        sheet.scale ^ (sheet.period * L.period) := by
  obtain ⟨x, hx⟩ := rowClass_surjective L a
  have hβ1 : L.rowPhase x ^ L.period = 1 := L.toPeriodicLift.rowPhase_pow_period x
  have hβ : L.rowPhase x ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 fun z => ?_
    rw [z, zero_pow L.toPeriodicLift.period_pos.ne'] at hβ1
    exact zero_ne_one hβ1
  have h1 : L.rowPhase x ≠ 0 := fun z => hβ (by rw [z]; ring)
  have e : (Real.sqrt L.order : ℂ) * G a α =
      ((Real.sqrt L.order : ℂ) / μ) * F.complexEmbedding (B x α) * ((L.rowPhase x ^ 2)⁻¹) := by
    rw [hB, hx]
    field_simp
  have hβT : (L.rowPhase x ^ 2) ^ (sheet.period * L.period) = 1 := by
    rw [← pow_mul, show 2 * (sheet.period * L.period) = L.period * (2 * sheet.period) by ring,
      pow_mul, hβ1, one_pow]
  rw [e, mul_pow, mul_pow, pow_mul (F.complexEmbedding _), sorted_entry_pow F.complexEmbedding sheet,
    inv_pow, hβT, inv_one, mul_one, ← pow_mul]

/-- **The data of the open face comparison exist** (for Theorem 16.8): from the regular
block `G` of an all-even lift and a sorted sheet `B = μ β² G`. -/
theorem exists_reverseSpiderData (hdiag : ∀ a, L.core a a = 1) (order : 2 ≤ L.order)
    (G : Matrix (Fin L.order) (Fin L.order) ℂ) (μ : ℂ) (F : ExactFieldPresentation)
    (B : Fin q → Fin L.order → F.K) (hμ : μ ≠ 0) (unitary : Gᴴ * G = 1)
    (hcol : ∀ r, ∑ c, G c r = 1) (triangle : TriangleLaw L.core G)
    (hB : ∀ x α, F.complexEmbedding (B x α) = μ * L.rowPhase x ^ 2 * G (L.rowClass x) α)
    (sheet : PeriodicLift fun x y => F.complexEmbedding (B x y)) :
    ∃ X : ReverseSpiderData L.order L.core G,
      X.P = reverseHalf L hdiag order G unitary triangle := by
  classical
  let v : (Fin L.order × Fin L.order) ⊕ (Fin L.order × Fin L.order) → ℂ :=
    Sum.elim (fun p => L.core p.1 p.2) (fun p => (Real.sqrt L.order : ℂ) * G p.1 p.2)
  have hv : ∀ a, IsAlgebraic ℚ (v a) := by
    rintro (p | p)
    · exact isAlgebraic_of_pow_eq_one' (L.core_torsion p.1 p.2)
    · exact isAlgebraic_block L F G μ B hμ hcol hB p.1 p.2
  obtain ⟨E, -, -, w, conj, -, -, rw, rc⟩ := exists_commonConjugateField P.field F v hv
  let PH := reverseHalf L hdiag order G unitary triangle
  let Q : SymPlGH.TwoSorted.Presentation L.order L.order :=
    { field := E, block := fun a b => w (.inr (a, b)), leftFields := [], rightFields := [] }
  have readBlock : Matrix.map Q.block Q.field.complexEmbedding = PH.scale • G := by
    ext a b
    exact rw (.inr (a, b))
  have read_half : (Matrix.of fun a b => w (.inl (a, b)) : Matrix _ _ E.K).map E.complexEmbedding =
      PH.H := by
    ext a b
    exact rw (.inl (a, b))
  have live (a b : Fin L.order) : E.complexEmbedding (Q.block a b) ≠ 0 := by
    change E.complexEmbedding (w (.inr (a, b))) ≠ 0
    rw [rw (.inr (a, b))]
    intro z
    have := block_pow_eq L F G μ B hμ hB sheet a b
    change (Real.sqrt L.order : ℂ) * G a b = 0 at z
    rw [z, zero_pow (Nat.mul_pos sheet.period_pos L.toPeriodicLift.period_pos).ne'] at this
    refine (mul_ne_zero (pow_ne_zero _ (div_ne_zero ?_ hμ))
      (pow_ne_zero _ sheet.scale_ne_zero)) this.symm
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast L.order_pos)).ne'
  have ratios : SymPlGH.HasTorsionRatios (fun a : Fin L.order × Fin L.order => Q.block a.1 a.2) := by
    intro i j _ _
    refine isOfFinOrder_iff_pow_eq_one.mpr
      ⟨sheet.period * L.period, Nat.mul_pos sheet.period_pos L.toPeriodicLift.period_pos, ?_⟩
    apply E.complexEmbedding.injective
    have hi := block_pow_eq L F G μ B hμ hB sheet i.1 i.2
    have hj := block_pow_eq L F G μ B hμ hB sheet j.1 j.2
    have rI : E.complexEmbedding (Q.block i.1 i.2) = (Real.sqrt L.order : ℂ) * G i.1 i.2 :=
      rw (.inr (i.1, i.2))
    have rJ : E.complexEmbedding (Q.block j.1 j.2) = (Real.sqrt L.order : ℂ) * G j.1 j.2 :=
      rw (.inr (j.1, j.2))
    have hJ : ((Real.sqrt L.order : ℂ) * G j.1 j.2) ^ (sheet.period * L.period) ≠ 0 :=
      pow_ne_zero _ (rJ ▸ live j.1 j.2)
    rw [map_pow, map_div₀, rI, rJ, map_one, div_pow, hi, ← hj, div_self (hj ▸ hJ)]
  obtain ⟨period, factor, -, -, -, bundle⟩ :=
    exists_conjugateBundle_of_blockRatios Q PH G conj rc triangle unitary readBlock ratios
      ⟨0, L.order_pos⟩
  exact ⟨⟨Q, PH, rfl, conj, rc, Matrix.of fun a b => w (.inl (a, b)), read_half, triangle, unitary,
    readBlock, period, factor, bundle⟩, rfl⟩

end SymPlGH.Evaluation.Parity
