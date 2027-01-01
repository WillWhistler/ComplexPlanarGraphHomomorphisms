module

public import SymPlGH.Problem.Directed.DirectedCubeReturnPolynomial
public import PlanarHom.Boolean

/-!
# Sign characters from a tie group's edge and square equations

The square equation makes each coordinate ratio invariant under the
other flips in the same tie group. In one class the adjacency
equation gives a constant sum of the ratios. Comparing this sum
before and after one flip forces that ratio to equal its reciprocal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube xor unitBit)
open scoped BigOperators Classical

variable {d : ℕ}

/-- Flip coordinate `j` of a cube point. -/
def cubeFlip (x : Cube d) (j : Fin d) : Cube d := xor x (unitBit j)

/-- Flipping coordinate `j` of a cube point negates its `j`-th entry. -/
@[simp] theorem cubeFlip_at (x : Cube d) (j : Fin d) : cubeFlip x j j = !x j := by
  cases h : x j <;> simp [cubeFlip, PlanarHom.Boolean.xor, unitBit, h]

/-- Flipping coordinate `j` keeps every other entry. -/
theorem cubeFlip_away (x : Cube d) (j k : Fin d) (ne : k ≠ j) :
    cubeFlip x j k = x k := by
  simp [cubeFlip, PlanarHom.Boolean.xor, unitBit, ne]

/-- Flipping a cube coordinate twice is the identity. -/
@[simp] theorem cubeFlip_twice (x : Cube d) (j : Fin d) : cubeFlip (cubeFlip x j) j = x := by
  funext k
  by_cases same : k = j
  · subst k
    simp
  · rw [cubeFlip_away _ _ _ same, cubeFlip_away _ _ _ same]

/-- Cube flips commute. -/
theorem cubeFlip_comm (x : Cube d) (i j : Fin d) : cubeFlip (cubeFlip x i) j = cubeFlip (cubeFlip x j) i := by
  by_cases same : i = j
  · subst j
    rfl
  funext k
  by_cases ki : k = i
  · subst k
    simp [cubeFlip_away, same]
  · by_cases kj : k = j
    · subst k
      simp [cubeFlip_away, Ne.symm same]
    · simp [cubeFlip_away, ki, kj]

/-- The phase ratio along a coordinate flip. For unit phases
the conjugate in the formula is the inverse. -/
def bridgeFlipRatio (p : Cube d → ℂ) (x : Cube d) (j : Fin d) : ℂ :=
  p (cubeFlip x j) * star (p x)

/-- The real part of `p x · conj(p (x with coordinate j flipped))`. -/
def bridgeEdgeReal (p : Cube d → ℂ) (x : Cube d) (j : Fin d) : ℝ :=
  (p x * star (p (cubeFlip x j))).re

/-- The sum of the real parts of `p x` times the conjugate of `p` at `x` with coordinates `i` and
    `j` flipped, and of `p` at `x` with `i` flipped times the conjugate of `p` at `x` with `j`
    flipped. -/
def bridgeSquareReal (p : Cube d → ℂ) (x : Cube d) (i j : Fin d) : ℝ :=
  (p x * star (p (cubeFlip (cubeFlip x i) j))).re +
    (p (cubeFlip x i) * star (p (cubeFlip x j))).re

/-- The real part of a bridge flip ratio is the bridge edge real value. -/
theorem bridgeFlipRatio_re (p : Cube d → ℂ) (x : Cube d) (j : Fin d) :
    (bridgeFlipRatio p x j).re = bridgeEdgeReal p x j := by
  unfold bridgeFlipRatio bridgeEdgeReal
  rw [show p (cubeFlip x j) * star (p x) = star (p x * star (p (cubeFlip x j))) by
    rw [star_mul, star_star]]
  rfl

/-- Multiplying by the bridge flip ratio moves the value to the flipped cube vertex. -/
theorem bridgeFlipRatio_mul (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1) (x : Cube d) (j : Fin d) :
    bridgeFlipRatio p x j * p x = p (cubeFlip x j) := by
  rw [bridgeFlipRatio, mul_assoc, mul_comm (star (p x)), unit, mul_one]

private theorem bridgeFlipRatio_unit (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1) (x : Cube d) (j : Fin d) :
    bridgeFlipRatio p x j * star (bridgeFlipRatio p x j) = 1 := by
  unfold bridgeFlipRatio
  rw [star_mul, star_star]
  calc
    _ = (p x * star (p x)) * (p (cubeFlip x j) * star (p (cubeFlip x j))) := by ring
    _ = 1 := by rw [unit, unit, one_mul]

/-- The flip ratios of an edge and its flipped edge are reciprocal. -/
theorem bridgeFlipRatio_reciprocal (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1) (x : Cube d) (j : Fin d) :
    bridgeFlipRatio p x j * bridgeFlipRatio p (cubeFlip x j) j = 1 := by
  simp only [bridgeFlipRatio, cubeFlip_twice]
  calc
    _ = (p x * star (p x)) * (p (cubeFlip x j) * star (p (cubeFlip x j))) := by ring
    _ = 1 := by rw [unit, unit, one_mul]

private theorem real_or_conj {a b : ℂ} (ua : a * star a = 1) (ub : b * star b = 1)
    (re : a.re = b.re) : a = b ∨ a = star b := by
  rw [Complex.star_def, Complex.mul_conj] at ua ub
  have na : Complex.normSq a = 1 := Complex.ofReal_injective (ua.trans Complex.ofReal_one.symm)
  have nb : Complex.normSq b = 1 := Complex.ofReal_injective (ub.trans Complex.ofReal_one.symm)
  have eq := na.trans nb.symm
  simp only [Complex.normSq_apply, re, add_right_inj] at eq
  have h : a.im = b.im ∨ a.im = -b.im := (mul_self_eq_mul_self_iff).mp eq
  rcases h with same | opposite
  · exact Or.inl (Complex.ext re same)
  · exact Or.inr (Complex.ext re opposite)

private theorem star_eq_self_of_im_zero {a : ℂ} (zero : a.im = 0) : star a = a := by
  apply Complex.ext
  · rfl
  · change -a.im = a.im
    rw [zero, neg_zero]

/-- The square correlation and the two globally fixed real edge
parts imply that flipping the first bit preserves the second ratio. -/
theorem bridgeFlipRatio_unchanged_of_square
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (x : Cube d) (i j : Fin d)
    (edgeI : ∀ s t, bridgeEdgeReal p s i = bridgeEdgeReal p t i)
    (edgeJ : ∀ s t, bridgeEdgeReal p s j = bridgeEdgeReal p t j)
    (square : bridgeSquareReal p x i j =
      2 * bridgeEdgeReal p x i * bridgeEdgeReal p x j) :
    bridgeFlipRatio p (cubeFlip x i) j = bridgeFlipRatio p x j := by
  let a := bridgeFlipRatio p x i
  let b := bridgeFlipRatio p x j
  let c := bridgeFlipRatio p (cubeFlip x i) j
  have aUnit : a * star a = 1 := bridgeFlipRatio_unit p unit x i
  have bUnit : b * star b = 1 := bridgeFlipRatio_unit p unit x j
  have cUnit : c * star c = 1 := bridgeFlipRatio_unit p unit (cubeFlip x i) j
  have eqRe : c.re = b.re := by
    unfold c b
    rw [bridgeFlipRatio_re, bridgeFlipRatio_re, edgeJ (cubeFlip x i) x]
  rcases real_or_conj cUnit bUnit eqRe with eq | opposite
  · exact eq
  by_contra unequal
  have meansDifferent : star b ≠ b := fun h => unequal (opposite.trans h)
  have bIm : b.im ≠ 0 := fun h => meansDifferent (star_eq_self_of_im_zero h)
  have readI : p (cubeFlip x i) = a * p x := (bridgeFlipRatio_mul p unit x i).symm
  have readJ : p (cubeFlip x j) = b * p x := (bridgeFlipRatio_mul p unit x j).symm
  have readBoth : p (cubeFlip (cubeFlip x i) j) = c * (a * p x) := by
    calc
      _ = c * p (cubeFlip x i) := (bridgeFlipRatio_mul p unit (cubeFlip x i) j).symm
      _ = _ := by rw [readI]
  have outer : p x * star (c * (a * p x)) = star (a * c) := by
    simp only [star_mul]
    calc
      _ = (p x * star (p x)) * (star c * star a) := by ring
      _ = _ := by rw [unit, one_mul]
  have across : (a * p x) * star (b * p x) = a * star b := by
    rw [star_mul]
    calc
      _ = (p x * star (p x)) * (a * star b) := by ring
      _ = _ := by rw [unit, one_mul]
  have hSq := square
  rw [← bridgeFlipRatio_re, ← bridgeFlipRatio_re] at hSq
  change bridgeSquareReal p x i j = 2 * a.re * b.re at hSq
  unfold bridgeSquareReal at hSq
  rw [readBoth, readI, readJ, outer, across] at hSq
  have realEquation : (a * c).re = (a * b).re := by
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re] at hSq ⊢
    linarith
  have aIm : a.im = 0 := by
    have h := realEquation
    rw [opposite] at h
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re] at h
    have ab : a.im * b.im = 0 := by linarith
    exact (mul_eq_zero.mp ab).resolve_right bIm
  let top := bridgeFlipRatio p (cubeFlip x j) i
  have topRe : top.re = a.re := by
    unfold top a
    rw [bridgeFlipRatio_re, bridgeFlipRatio_re, edgeI (cubeFlip x j) x]
  have topEq : top = a := by
    rcases real_or_conj (bridgeFlipRatio_unit p unit (cubeFlip x j) i) aUnit topRe with h | h
    · exact h
    · exact h.trans (star_eq_self_of_im_zero aIm)
  have compare : c * (a * p x) = a * (b * p x) := by
    rw [← readBoth, cubeFlip_comm, ← bridgeFlipRatio_mul p unit (cubeFlip x j) i, readJ]
    change top * (b * p x) = a * (b * p x)
    rw [topEq]
  have aLive : a ≠ 0 := by
    intro h
    simp [h] at aUnit
  have pLive : p x ≠ 0 := by
    intro h
    simpa [h] using unit x
  apply unequal
  apply mul_right_cancel₀ (mul_ne_zero aLive pLive)
  calc
    _ = a * (b * p x) := compare
    _ = _ := by ring

/-- For a class of a tie group, its adjacency eigenvalue law and
the edge and square correlations force one fixed sign per coordinate. -/
theorem bridgeFlipRatio_sign_of_classEquation
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (C S : Finset (Fin d)) (le : S ⊆ C)
    (edges : ∀ j ∈ C, ∀ s t, bridgeEdgeReal p s j = bridgeEdgeReal p t j)
    (squares : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ x,
      bridgeSquareReal p x i j = 2 * bridgeEdgeReal p x i * bridgeEdgeReal p x j)
    (value : ℂ) (level : ∀ x, (∑ j ∈ S, p (cubeFlip x j)) = value * p x) :
    ∀ j ∈ S, ∃ sign : ℂ, (sign = 1 ∨ sign = -1) ∧ ∀ x, p (cubeFlip x j) = sign * p x := by
  intro j hj
  let q := bridgeFlipRatio p
  have sum (x : Cube d) : (∑ i ∈ S, q x i) = value := by
    change (∑ i ∈ S, p (cubeFlip x i) * star (p x)) = _
    rw [← Finset.sum_mul, level, mul_assoc, unit, mul_one]
  have hsign (x : Cube d) : q x j = 1 ∨ q x j = -1 := by
    have other : (∑ i ∈ S.erase j, q (cubeFlip x j) i) = ∑ i ∈ S.erase j, q x i := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
      exact bridgeFlipRatio_unchanged_of_square p unit x j i
        (edges j (le hj)) (edges i (le mem)) (squares j (le hj) i (le mem) (Ne.symm ne) x)
    have law := (Finset.sum_erase_add _ (fun i => q (cubeFlip x j) i) hj).trans
      ((sum (cubeFlip x j)).trans ((sum x).symm.trans
        (Finset.sum_erase_add _ (q x) hj).symm))
    rw [other] at law
    have eq := add_left_cancel law
    have prod : q x j * q (cubeFlip x j) j = 1 := bridgeFlipRatio_reciprocal p unit x j
    rw [eq] at prod
    exact (mul_self_eq_one_iff).mp prod
  let base : Cube d := fun _ => false
  let sign := q base j
  refine ⟨sign, hsign base, fun x => ?_⟩
  have reEq : (q x j).re = sign.re := by
    unfold sign q
    rw [bridgeFlipRatio_re, bridgeFlipRatio_re, edges j (le hj) x base]
  have equal : q x j = sign := by
    rcases hsign x with h | h <;> rcases hsign base with h' | h' <;>
      simp [sign, h, h'] at reEq ⊢ <;> norm_num at reEq
  change bridgeFlipRatio p x j = sign at equal
  rw [← equal, bridgeFlipRatio_mul p unit x j]

end SymPlGH.TwoSorted
