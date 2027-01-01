module

public import SymPlGH.Problem.ConjugateBridgeFrame
public import SymPlGH.Problem.Directed.DirectedConjugateBridgeNorm
public import SymPlGH.Problem.RealizedWeightedPublicClass
public import SymPlGH.Problem.ReturnSampleRowQuotient
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Problem.Source.SourceTypedSideAccessBatch
public import SymPlGH.Problem.TwoSorted.TwoSortedTypedRealPublicFiniteQuery

/-!
# Reading a conjugate bridge sample through public planar GH

The exact typed directed label, its terminal policies, and the
costed query paying that label all belong to one field presentation.
The norm-square gadget reads a positive common scalar times the
bridge polynomial evaluated at the declared real parameter.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open SymPlGH.GHStatement SymPlGH.TypedIncidence
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.Structures
open SymPlGH.Reduction.Exact
open scoped BigOperators Classical

variable {d l r dimension host : ℕ} {A K : Type} [Fintype A] [Field K] [Algebra ℚ K]

/-- One paid directed specialization in the common exact field. The
interaction is read after the phase ratio is removed at its endpoints. -/
structure PaidConjugateBridgeSample
    (P : SymPlGH.GHStatement.Presentation host) (basis : Module.Basis (Fin dimension) ℚ K)
    (left : Fin l ≃ Cube d × A) (a : Fin l → K) (n : ℕ)
    (weights : Fin d → ℕ) (ω : Fin d → ℂ) (embed : K →ₐ[ℚ] ℂ) (t : ℝ) where
  binaryCount : ℕ
  unaryCount : ℕ
  matrix : Fin binaryCount → Matrix (Fin (l + r)) (Fin (l + r)) K
  unary : Fin unaryCount → Fin (l + r) → K
  binaryPolicy : Fin binaryCount → Fin 2 → Fin 2 → Prop
  unaryPolicy : Fin unaryCount → Fin 2 → Prop
  directed : Fin binaryCount
  placed : binaryPolicy directed 0 0
  scale : K
  scaleLive : scale ≠ 0
  interaction : Cube d → Cube d → K
  entries : ∀ i j : Fin l, matrix directed (Fin.castAdd r i) (Fin.castAdd r j) =
    scale * a i ^ n / a j ^ n * interaction (left i).1 (left j).1
  parameters : ∀ x y, embed (interaction x y) =
    cubeCoordinateProduct (fun j => ω j * (t : ℂ) ^ weights j) x y
  available : DomainProductQuery basis matrix unary (fun _ => 1) (crossDomains l r)
    binaryPolicy unaryPolicy SymPlGH.GHStatement.publicInputBits.toFinEncoding
    (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)

private theorem coordinateProduct_swap (q : Fin d → ℂ) (x y : Cube d) :
    cubeCoordinateProduct q x y = cubeCoordinateProduct q y x := by
  unfold cubeCoordinateProduct
  exact Finset.prod_congr rfl fun j _ => by by_cases eq : x j = y j <;> simp [eq, eq_comm]

private theorem signedMomentBridgeKernel_boundarySwap (T : Cube d → Cube d → ℂ)
    (p q : Cube d → ℂ) (x y : Cube d) :
    signedMomentBridgeKernel T p q x y = signedMomentBridgeKernel T p q y x := by
  unfold signedMomentBridgeKernel
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem signedMomentBridgeKernel_scale (T : Cube d → Cube d → ℂ) (p : Cube d → ℂ)
    (c : ℂ) (x y : Cube d) :
    signedMomentBridgeKernel T (fun s => c * p s) (fun s => star (c * p s)) x y =
      (c * star c) * signedMomentBridgeKernel T p (fun s => star (p s)) x y := by
  unfold signedMomentBridgeKernel
  simp only [Finset.mul_sum, star_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Given a paid conjugate bridge sample with nonzero unit-modulus phases, moments normalised to
    `p`, and pairwise distinct real parts of the conjugate bridge norm polynomials at `t`, if the
    presentation is not Turing hard then the matrix of these real parts is in the nonnegative
    class. -/
theorem PaidConjugateBridgeSample.classified [Nonempty A]
    {P : SymPlGH.GHStatement.Presentation host} {basis : Module.Basis (Fin dimension) ℚ K}
    {left : Fin l ≃ Cube d × A} {a : Fin l → K} {n : ℕ}
    {weights : Fin d → ℕ} {ω : Fin d → ℂ} {embed : K →ₐ[ℚ] ℂ} {t : ℝ}
    (sample : PaidConjugateBridgeSample (r := r) P basis left a n weights ω embed t)
    (conj : K →+* K) (conjugates : ∀ k, embed (conj k) = star (embed k))
    (aLive : ∀ i, a i ≠ 0) (unitPhase : ∀ i, Complex.normSq (embed (a i)) = 1)
    (p : Cube d → ℂ) (normalizer : ℂ) (normalizerLive : normalizer ≠ 0)
    (normalizes : ∀ x, embed (signedTwinMoment left a (n : ℤ) x) = normalizer * p x)
    (distinct : Function.Injective
      (fun x y => ((conjugateBridgeNormPolynomial weights ω p x y).eval (t : ℂ)).re))
    (notHard : ¬ IsTuringHard P) :
    NonnegativeClass (fun x y => ((conjugateBridgeNormPolynomial weights ω p x y).eval (t : ℂ)).re) := by
  let Q (x y : Cube d) := ((conjugateBridgeNormPolynomial weights ω p x y).eval (t : ℂ)).re
  let M := sample.matrix
  let B := sample.binaryPolicy
  let D := crossDomains l r
  let T := sample.interaction
  let c := Complex.normSq (embed sample.scale) ^ 5 * Complex.normSq normalizer ^ 2
  let W := directedConjugateBridgeTable (M sample.directed) (D 0)
  let square := entryNormSquare conj W
  let R (i j : Fin l) := square (Fin.castAdd r i) (Fin.castAdd r j)
  let site (i : Fin l) := (left i).1
  let S (i j : Fin l) := c * Q (site i) (site j)
  have onto : Function.Surjective site := fun x => ⟨left.symm (x, Classical.choice inferInstance), by simp [site]⟩
  have cPos : 0 < c := mul_pos
    (pow_pos (Complex.normSq_pos.mpr ((map_ne_zero embed).mpr sample.scaleLive)) _)
    (pow_pos (Complex.normSq_pos.mpr normalizerLive) _)
  have interaction (x y : Cube d) : T x y = T y x := by
    apply embed.injective
    exact (sample.parameters x y).trans ((coordinateProduct_swap _ x y).trans (sample.parameters y x).symm)
  have inv (i : Fin l) : conj (a i) = (a i)⁻¹ := by
    apply embed.injective
    apply mul_left_cancel₀ ((map_ne_zero embed).mpr (aLive i))
    change embed (a i) * embed (conj (a i)) = embed (a i) * embed ((a i)⁻¹)
    rw [conjugates, Complex.star_def, Complex.mul_conj, unitPhase, Complex.ofReal_one,
      ← map_mul embed, mul_inv_cancel₀ (aLive i), map_one]
  let coeff (j : Fin d) := ω j * (t : ℂ) ^ weights j
  let kernel := signedMomentBridgeKernel (cubeCoordinateProduct coeff) p (fun s => star (p s))
  have evalRead (x y : Cube d) : Q x y = ‖kernel x y‖ ^ 2 := by
    dsimp only [Q, kernel, coeff]
    rw [conjugateBridgeNormPolynomial_eval, Complex.ofReal_re]
  have entries (i j : Fin l) : embed (R i j) = (S i j : ℂ) := by
    change embed (entryNormSquare conj
      (directedConjugateBridgeTable (M sample.directed) (crossDomains l r 0))
      (Fin.castAdd r i) (Fin.castAdd r j)) = _
    have read := directedConjugateBridgeNorm_realizes left a aLive sample.scale T interaction conj inv
      embed.toRingHom conjugates unitPhase n (M sample.directed) sample.entries i j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at read
    rw [read]
    apply congrArg Complex.ofReal
    dsimp only [S]
    rw [evalRead]
    simp only [normalizes, show ∀ x y,
      embed (T x y) = cubeCoordinateProduct coeff x y from sample.parameters]
    rw [signedMomentBridgeKernel_scale, map_mul Complex.normSq, map_mul Complex.normSq,
      Complex.star_def, Complex.normSq_conj, ← Complex.normSq_eq_norm_sq]
    change Complex.normSq (embed sample.scale) ^ 5 *
      (Complex.normSq normalizer * Complex.normSq normalizer *
        Complex.normSq (kernel (site i) (site j))) = c * Complex.normSq (kernel (site i) (site j))
    unfold c
    ring
  have symmetric (i j : Fin l) : S i j = S j i := by
    dsimp only [S]
    rw [evalRead, evalRead]
    exact congrArg (fun z : ℂ => c * ‖z‖ ^ 2) (signedMomentBridgeKernel_boundarySwap _ _ _ _ _)
  have nonnegative (i j : Fin l) : 0 ≤ S i j := by
    unfold S
    rw [evalRead]
    exact mul_nonneg cPos.le (sq_nonneg _)
  let policy (x y : Fin 2) := x = 0 ∧ y = 0
  let M₂ := appendOne (appendOne M W) square
  let B₂ := appendOne (appendOne B policy) policy
  let fresh := Fin.last (sample.binaryCount + 1)
  have placed (_ : Fin 1) : B₂ fresh 0 0 := by
    simp only [B₂, fresh, appendOne_aux, policy, and_self]
  have matrixRead : M₂ fresh = square := appendOne_aux _ _
  have side := PlanarHom.TypedSideSourceAccess.structuredFiniteQuery
    basis M₂ sample.unary B₂ sample.unaryPolicy (fun _ : Fin 1 => fresh) placed
  have domains : PlanarHom.TypedBipartiteContext.domains l r = D := typedDomains_eq_publicDomains
  rw [matrixRead, domains] at side
  have paid := directedConjugateBridgeNormAppendStructuredFiniteQuery
    basis M sample.unary D B sample.unaryPolicy sample.directed 0 sample.placed conj
  have access := sample.available.comp (paid.comp side)
  have classified := positiveVertexWeightClass_of_realizedPublicFiniteQuery P basis embed
    R (fun _ => 1) S (fun _ => 1) entries (fun _ => by simp) symmetric nonnegative
    (fun _ => zero_lt_one) access notHard
  exact nonnegativeClass_of_scaledRowPullback S Q (fun _ => 1) symmetric classified site onto distinct
    c cPos (fun _ _ => rfl)

private theorem conjugateBridgeNormPolynomial_eval_zero
    (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (ω : Fin d → ℂ) (live : ∀ j, ω j ≠ 0)
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (x y : Cube d) :
    (conjugateBridgeNormPolynomial weights ω p x y).eval 0 = if x = y then 1 else 0 := by
  by_cases eq : x = y
  · subst y
    have hc := bridgeRelativePolynomial_constant weights positive ω p unit x x
    rw [cubeInterval_card, show cubeDifferences x x = ∅ by ext j; simp,
      Finset.card_empty, pow_zero, Nat.cast_one] at hc
    rw [ite_eq_left rfl, ← Polynomial.coeff_zero_eq_eval_zero]
    simp [conjugateBridgeNormPolynomial, complexPolynomialNormSquare, conjugateBridgePolynomial,
      Polynomial.mul_coeff_zero, Polynomial.coeff_map,
      cubeCoordinateProduct, cubeWeightDistance, hc]
  · rw [ite_eq_right eq, ← Polynomial.coeff_zero_eq_eval_zero]
    apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
    rw [(conjugateBridgeNormPolynomial_first weights positive ω live p unit x y).2]
    exact Nat.mul_pos (by decide) (cubeWeightDistance_pos_of_ne weights positive eq)

private theorem conjugateBridgeNormPolynomial_badRows_finite
    (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (ω : Fin d → ℂ) (live : ∀ j, ω j ≠ 0)
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1) :
    Set.Finite {t : ℝ | ¬ Function.Injective
      (fun x y => ((conjugateBridgeNormPolynomial weights ω p x y).eval (t : ℂ)).re)} := by
  let Q := conjugateBridgeNormPolynomial weights ω p
  let bad : Set ℝ := ⋃ x : Cube d, ⋃ y : Cube d, {t : ℝ | x ≠ y ∧ (Q x x - Q y x).eval (t : ℂ) = 0}
  have finite : bad.Finite := by
    apply Set.finite_iUnion
    intro x
    apply Set.finite_iUnion
    intro y
    by_cases eq : x = y
    · simp [eq]
    · have nonzero : Q x x - Q y x ≠ 0 := by
        intro zero
        have h := congrArg (Polynomial.eval (0 : ℂ)) zero
        simp [Q, conjugateBridgeNormPolynomial_eval_zero weights positive ω live p unit,
          Ne.symm eq] at h
      exact ((Polynomial.finite_setOfPred_isRoot nonzero).preimage
        Complex.ofReal_injective.injOn).subset (fun _ ht => by exact ht.2)
  refine finite.subset ?_
  intro t h
  by_contra ok
  apply h
  intro x y rows
  by_contra ne
  apply ok
  refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, ne, ?_⟩⟩
  have col := congrFun rows x
  change ((Q x x).eval (t : ℂ)).re = ((Q y x).eval (t : ℂ)).re at col
  simp only [Q, conjugateBridgeNormPolynomial_eval, Complex.ofReal_re] at col
  simp only [Q, Polynomial.eval_sub, conjugateBridgeNormPolynomial_eval, col, sub_self]

/-- Infinitely many exact paid samples suffice. Duplicate rows can
occur at only finitely many sampling parameters. -/
theorem conjugateBridgeNormPolynomial_classifiedSamples_of_public_notHard [Nonempty A]
    (P : SymPlGH.GHStatement.Presentation host) (basis : Module.Basis (Fin dimension) ℚ K)
    (left : Fin l ≃ Cube d × A) (a : Fin l → K) (n : ℕ)
    (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (ω : Fin d → ℂ) (live : ∀ i, ω i ≠ 0) (embed : K →ₐ[ℚ] ℂ)
    (conj : K →+* K) (conjugates : ∀ k, embed (conj k) = star (embed k))
    (aLive : ∀ i, a i ≠ 0) (unitPhase : ∀ i, Complex.normSq (embed (a i)) = 1)
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (normalizer : ℂ) (normalizerLive : normalizer ≠ 0)
    (normalizes : ∀ x, embed (signedTwinMoment left a (n : ℤ) x) = normalizer * p x)
    (samples : Set ℝ) (infinite : samples.Infinite)
    (paid : ∀ t ∈ samples, Nonempty (PaidConjugateBridgeSample (r := r)
      P basis left a n weights ω embed t))
    (notHard : ¬ IsTuringHard P) :
    Set.Infinite {t : ℝ | NonnegativeClass
      (fun x y => ((conjugateBridgeNormPolynomial weights ω p x y).eval (t : ℂ)).re)} := by
  have dense := infinite.sdiff
    (conjugateBridgeNormPolynomial_badRows_finite weights positive ω live p unit)
  refine dense.mono ?_
  rintro t ⟨ht, kept⟩
  obtain ⟨sample⟩ := paid t ht
  exact sample.classified conj conjugates aLive unitPhase p normalizer normalizerLive
    normalizes (not_not.mp kept) notHard

end SymPlGH.TwoSorted
