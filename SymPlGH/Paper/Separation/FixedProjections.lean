module

public import SymPlGH.Paper.Separation.TopProjection
public import SymPlGH.Problem.Actual.ActualCrossLaurentAnchor

/-!
# The top projections along the torus are locally constant; the line

Let `B(z)` be a block deformed along a monomial family of points of its torus,
`z` a tuple of nonzero complex numbers (`dressedLaurentFamily`). A *sample* is a
tuple with coordinates in `ℚ(i)`.

* `nonempty_fixedTopProjections`: without `#P`-hardness, some connected open
  set `U` containing a sample `z₀` avoids the zeros of a given nonzero
  polynomial, each Gram entry of `B(z)` keeps its support pattern and its phase
  on `U`, and one pair of matrices `P`, `P'` is the pair of top projections of
  `B(z)B(z)*` and `B(z)*B(z)` at every sample of `U`.
* `fixedTopProjections_line`: for such data and every `z` with nonzero
  coordinates, `P` and `P'` intertwine `B(z)`, and `P B(z)` is `c(z)` times
  `P B(z₀)`, where `c` is a Laurent polynomial with `c(z₀) = 1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix

variable {T : Type} [Fintype T]

/-- A sample: a tuple with coordinates in `ℚ(i)`. -/
def IsGaussianRationalPoint (z : T → ℂ) : Prop :=
  ∃ p : T → ℚ × ℚ, z = fun t => ((p t).1 : ℂ) + Complex.I * ((p t).2 : ℂ)

/-- A function of a tuple is a Laurent polynomial: a finite sum of
coefficients times Laurent monomials. -/
def IsLaurentPolynomial (f : (T → ℂ) → ℂ) : Prop :=
  ∃ (k : ℕ) (a : Fin k → ℂ) (e : Fin k → T → ℤ), ∀ z, f z = ∑ u, a u * ∏ t, z t ^ e u t

/-- The data of the lemma on locally constant top projections for a family
`B(z)` of matrices and a polynomial `avoid` (for instance the determinant of a
quotient, after clearing denominators). -/
structure FixedTopProjections {m n : ℕ} (B : (T → ℂ) → Matrix (Fin m) (Fin n) ℂ)
    (avoid : MvPolynomial T ℂ) where
  /-- The connected open set of tuples. -/
  U : Set (T → ℂ)
  /-- The sample. -/
  z₀ : T → ℂ
  /-- The fixed top projection on the left. -/
  left : Matrix (Fin m) (Fin m) ℂ
  /-- The fixed top projection on the right. -/
  right : Matrix (Fin n) (Fin n) ℂ
  isOpen : IsOpen U
  connected : IsConnected U
  mem : z₀ ∈ U
  sample : IsGaussianRationalPoint z₀
  live : ∀ z ∈ U, ∀ t, z t ≠ 0
  generic : ∀ z ∈ U, MvPolynomial.eval z avoid ≠ 0
  leftSupport : ∀ z ∈ U, ∀ i j, (B z * (B z)ᴴ) i j ≠ 0 ↔ (B z₀ * (B z₀)ᴴ) i j ≠ 0
  rightSupport : ∀ z ∈ U, ∀ i j, ((B z)ᴴ * B z) i j ≠ 0 ↔ ((B z₀)ᴴ * B z₀) i j ≠ 0
  leftPhase : ∀ z ∈ U, ∀ i j, (B z₀ * (B z₀)ᴴ) i j ≠ 0 →
    (B z * (B z)ᴴ) i j / (‖(B z * (B z)ᴴ) i j‖ : ℂ) =
      (B z₀ * (B z₀)ᴴ) i j / (‖(B z₀ * (B z₀)ᴴ) i j‖ : ℂ)
  rightPhase : ∀ z ∈ U, ∀ i j, ((B z₀)ᴴ * B z₀) i j ≠ 0 →
    ((B z)ᴴ * B z) i j / (‖((B z)ᴴ * B z) i j‖ : ℂ) =
      ((B z₀)ᴴ * B z₀) i j / (‖((B z₀)ᴴ * B z₀) i j‖ : ℂ)
  leftTop : ∀ z ∈ U, IsGaussianRationalPoint z → IsTopEigenprojection (B z * (B z)ᴴ) left
  rightTop : ∀ z ∈ U, IsGaussianRationalPoint z → IsTopEigenprojection ((B z)ᴴ * B z) right

omit [Fintype T] in
/-- A point with rational real and imaginary parts is a sample. -/
theorem isGaussianRationalPoint_of_rational {u v : T → ℝ}
    (hu : ∀ t, u t ∈ Set.range ((↑) : ℚ → ℝ)) (hv : ∀ t, v t ∈ Set.range ((↑) : ℚ → ℝ)) :
    IsGaussianRationalPoint (fun t => (u t : ℂ) + Complex.I * (v t : ℂ)) := by
  choose a ha using hu
  choose b hb using hv
  refine ⟨fun t => (a t, b t), funext fun t => ?_⟩
  change (u t : ℂ) + Complex.I * (v t : ℂ) = ((a t : ℚ) : ℂ) + Complex.I * ((b t : ℚ) : ℂ)
  rw [← ha t, ← hb t, Complex.ofReal_ratCast, Complex.ofReal_ratCast]

omit [Fintype T] in
/-- A sample with nonzero coordinates is the image of an algebraic point. -/
theorem exists_qbarPoint_of_isGaussianRationalPoint {z : T → ℂ} (hz : IsGaussianRationalPoint z)
    (live : ∀ t, z t ≠ 0) : ∃ w : T → Qbarˣ, (fun t => qbarComplexEmbedding (w t : Qbar)) = z := by
  obtain ⟨p, rfl⟩ := hz
  obtain ⟨i, iRead⟩ := exists_qbarImaginaryUnit
  let a (t : T) : Qbar := ((p t).1 : Qbar) + i * ((p t).2 : Qbar)
  have read (t : T) : qbarComplexEmbedding (a t) = ((p t).1 : ℂ) + Complex.I * ((p t).2 : ℂ) := by
    simp only [a, map_add, map_mul, map_ratCast, iRead]
  have nonzero (t : T) : a t ≠ 0 := fun zero => live t (by
    change ((p t).1 : ℂ) + Complex.I * ((p t).2 : ℂ) = 0
    rw [← read t, zero, map_zero])
  exact ⟨fun t => Units.mk0 (a t) (nonzero t), funext read⟩

private theorem gram_mul_componentTopProjection {X I : Type} [Fintype X]
    {H : Matrix X X ℂ} (C : GramComponentPhaseChart H I) :
    H * C.componentTopProjection = (C.cap : ℂ) • C.componentTopProjection := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  exact C.componentTopProjection_range_atCap v

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- Gram phase charts of the deformed block at an algebraic point, with
root-of-unity phases, a zero-free top part, and a nonzero top part of the
undeformed block. -/
theorem exists_dressedLaurentCharts [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (w : T → Qbarˣ) :
    let Z := D.dressedLaurentFamily exponent (fun t => qbarComplexEmbedding (w t : Qbar))
    ∃ (a b : ℕ) (L : GramComponentPhaseChart (Z * Zᴴ) (Fin a))
      (_R : GramComponentPhaseChart (Zᴴ * Z) (Fin b)),
      (∀ i j, (Z * Zᴴ) i j ≠ 0 → IsOfFinOrder ((Z * Zᴴ) i j / (‖(Z * Zᴴ) i j‖ : ℂ))) ∧
      (∀ i j, (Zᴴ * Z) i j ≠ 0 → IsOfFinOrder ((Zᴴ * Z) i j / (‖(Zᴴ * Z) i j‖ : ℂ))) ∧
      (∀ i j, (L.componentTopProjection * Z) i j ≠ 0) ∧
      L.componentTopProjection * D.dressedLaurentFamily exponent 1 ≠ 0 := by
  let _ : Nonempty (Dom 0) := ⟨leftDomainEquiv l r (Classical.choice inferInstance)⟩
  let _ : Nonempty (Dom 1) := ⟨rightDomainEquiv l r (Classical.choice inferInstance)⟩
  intro Z
  have read : Z = D.numberedDressedMatrix (laurentDresser exponent w) :=
    D.dressedLaurentFamily_exact exponent w
  rw [read, D.dressedLaurentFamily_one exponent]
  exact D.exists_numberedDressedCharts (laurentDresser exponent w) (legal w) reduced zeroFree
    invertible notHard

set_option backward.isDefEq.respectTransparency false in
/-- **Locally constant top projections.** Suppose the reduced zero-free block
with invertible quotient is not `#P`-hard, deform it along a monomial family
`B(z)` of points of its torus, and fix a nonzero polynomial `avoid`. Then the
data `FixedTopProjections` exist: a connected open set of tuples with nonzero
coordinates, containing a sample `z₀`, on which `avoid` never vanishes, on which
each entry of the two Gram matrices of `B(z)` vanishes identically or nowhere
and has a phase independent of `z`, together with two matrices `P`, `P'` that
are the top projections of `B(z)B(z)*` and `B(z)*B(z)` at every sample in the
set. -/
theorem nonempty_fixedTopProjections [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (avoid : MvPolynomial T ℂ) (avoidLive : avoid ≠ 0) :
    Nonempty (FixedTopProjections (D.dressedLaurentFamily exponent) avoid) := by
  let A := D.dressedLaurentFamily exponent
  have charts := exists_dressedLaurentCharts D exponent legal reduced zeroFree invertible notHard
  obtain ⟨E, φ, conj, imaginary, fieldRead, starRead, imagRead, _⟩ :=
    F.exists_conjugateFieldWithImaginaryUnit ∅
  let base (i : Fin l) (j : Fin r) := φ (D.nativeTable (Fin.castAdd r i) (Fin.natAdd l j))
  have baseRead (i : Fin l) (j : Fin r) :
      E.complexEmbedding (base i j) = D.numberedDressedMatrix 1 i j := by
    change qbarComplexEmbedding (E.intoQbar (φ (D.nativeTable (Fin.castAdd r i) (Fin.natAdd l j)))) =
      qbarComplexEmbedding (F.intoQbar (D.nativeTable (Fin.castAdd r i) (Fin.natAdd l j)) * ↑(1 : Qbarˣ))
    rw [fieldRead, Units.val_one, mul_one]
  have family :
      (fun z => Matrix.of (finiteLaurentRowTable (fun i j => E.complexEmbedding (base i j)) exponent z)) =
        A := by
    have entries : (fun i j => E.complexEmbedding (base i j)) = D.numberedDressedMatrix 1 :=
      funext (fun i => funext (baseRead i))
    rw [entries]
    rfl
  have neighbourhood := exists_fixedFieldLaurentGramPhase_neighbourhood E E.complexEmbedding conj
    starRead imaginary imagRead base exponent avoid avoidLive
  rw [family] at neighbourhood
  obtain ⟨U, z₁, openU, connected, hz₁, _, stable⟩ := neighbourhood (by
    intro z live _
    let w (t : T) : Qbarˣ := Units.mk0 (E.intoQbar (z t)) ((map_ne_zero E.intoQbar).mpr (live t))
    obtain ⟨_, _, _, _, lt, rt, _, _⟩ := charts w
    exact ⟨fun i j h => isOfFinOrder_iff_pow_eq_one.mp (lt i j h),
      fun i j h => isOfFinOrder_iff_pow_eq_one.mp (rt i j h)⟩)
  obtain ⟨re, im, reInfinite, imInfinite, reRat, imRat, _, box⟩ :=
    exists_rationalComplexBox_of_isOpen openU hz₁
  let u (t : T) : ℝ := (reInfinite t).nonempty.some
  let v (t : T) : ℝ := (imInfinite t).nonempty.some
  have hu (t : T) : u t ∈ re t := (reInfinite t).nonempty.some_mem
  have hv (t : T) : v t ∈ im t := (imInfinite t).nonempty.some_mem
  let z₀ : T → ℂ := fun t => (u t : ℂ) + Complex.I * (v t : ℂ)
  have hz₀ : z₀ ∈ U := box u v hu hv
  have sample₀ : IsGaussianRationalPoint z₀ :=
    isGaussianRationalPoint_of_rational (fun t => reRat t (hu t)) (fun t => imRat t (hv t))
  have leftSupport (z : T → ℂ) (hz : z ∈ U) (i j : Fin l) :
      (A z * (A z)ᴴ) i j ≠ 0 ↔ (A z₀ * (A z₀)ᴴ) i j ≠ 0 :=
    ((stable z hz).2.2.1 i j).trans ((stable z₀ hz₀).2.2.1 i j).symm
  have rightSupport (z : T → ℂ) (hz : z ∈ U) (i j : Fin r) :
      ((A z)ᴴ * A z) i j ≠ 0 ↔ ((A z₀)ᴴ * A z₀) i j ≠ 0 :=
    ((stable z hz).2.2.2.1 i j).trans ((stable z₀ hz₀).2.2.2.1 i j).symm
  have leftPhase (z : T → ℂ) (hz : z ∈ U) (i j : Fin l) (h : (A z₀ * (A z₀)ᴴ) i j ≠ 0) :
      (A z * (A z)ᴴ) i j / (‖(A z * (A z)ᴴ) i j‖ : ℂ) =
        (A z₀ * (A z₀)ᴴ) i j / (‖(A z₀ * (A z₀)ᴴ) i j‖ : ℂ) := by
    have h₁ := ((stable z₀ hz₀).2.2.1 i j).mp h
    exact ((stable z hz).2.2.2.2.1 i j h₁).trans ((stable z₀ hz₀).2.2.2.2.1 i j h₁).symm
  have rightPhase (z : T → ℂ) (hz : z ∈ U) (i j : Fin r) (h : ((A z₀)ᴴ * A z₀) i j ≠ 0) :
      ((A z)ᴴ * A z) i j / (‖((A z)ᴴ * A z) i j‖ : ℂ) =
        ((A z₀)ᴴ * A z₀) i j / (‖((A z₀)ᴴ * A z₀) i j‖ : ℂ) := by
    have h₁ := ((stable z₀ hz₀).2.2.2.1 i j).mp h
    exact ((stable z hz).2.2.2.2.2 i j h₁).trans ((stable z₀ hz₀).2.2.2.2.2 i j h₁).symm
  obtain ⟨w₀, hw₀⟩ := exists_qbarPoint_of_isGaussianRationalPoint sample₀ (stable z₀ hz₀).1
  obtain ⟨a₀, b₀, L₀, R₀, _, _, _, _⟩ := charts w₀
  rw [hw₀] at L₀ R₀
  have tops (z : T → ℂ) (hz : z ∈ U) (sample : IsGaussianRationalPoint z) :
      IsTopEigenprojection (A z * (A z)ᴴ) L₀.componentTopProjection ∧
        IsTopEigenprojection ((A z)ᴴ * A z) R₀.componentTopProjection := by
    obtain ⟨w, hw⟩ := exists_qbarPoint_of_isGaussianRationalPoint sample (stable z hz).1
    obtain ⟨_, _, L, R, _, _, _, _⟩ := charts w
    rw [hw] at L R
    have sameL : L.componentTopProjection = L₀.componentTopProjection :=
      L.componentTopProjection_eq_of_support_phase L₀ (leftSupport z hz)
        (fun i j h => leftPhase z hz i j ((leftSupport z hz i j).mp h))
    have sameR : R.componentTopProjection = R₀.componentTopProjection :=
      R.componentTopProjection_eq_of_support_phase R₀ (rightSupport z hz)
        (fun i j h => rightPhase z hz i j ((rightSupport z hz i j).mp h))
    rw [← sameL, ← sameR, ← chartTopMatrix_eq, ← chartTopMatrix_eq]
    exact ⟨isTopEigenprojection_chartTopMatrix L, isTopEigenprojection_chartTopMatrix R⟩
  exact ⟨{ U := U, z₀ := z₀, left := L₀.componentTopProjection, right := R₀.componentTopProjection
           isOpen := openU, connected := ⟨⟨z₀, hz₀⟩, connected⟩, mem := hz₀, sample := sample₀
           live := fun z hz => (stable z hz).1, generic := fun z hz => (stable z hz).2.1
           leftSupport := leftSupport, rightSupport := rightSupport
           leftPhase := leftPhase, rightPhase := rightPhase
           leftTop := fun z hz s => (tops z hz s).1, rightTop := fun z hz s => (tops z hz s).2 }⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The projected block stays on a line.** Suppose the reduced zero-free
block with invertible quotient is not `#P`-hard, and take any data
`FixedTopProjections` for its deformation `B(z)` along a monomial family of
points of its torus. Then there is a Laurent polynomial `c` with `c(z₀) = 1`
such that, at every tuple `z` with nonzero coordinates, `P B(z)` equals
`B(z) P'` and equals `c(z) • P B(z₀)`. -/
theorem fixedTopProjections_line [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid) :
    ∃ c : (T → ℂ) → ℂ, IsLaurentPolynomial c ∧ c X.z₀ = 1 ∧
      ∀ z : T → ℂ, (∀ t, z t ≠ 0) →
        X.left * D.dressedLaurentFamily exponent z = D.dressedLaurentFamily exponent z * X.right ∧
        X.left * D.dressedLaurentFamily exponent z =
          c z • (X.left * D.dressedLaurentFamily exponent X.z₀) := by
  have charts := exists_dressedLaurentCharts D exponent legal reduced zeroFree invertible notHard
  have chartsAt (z : T → ℂ) (s : IsGaussianRationalPoint z) (live : ∀ t, z t ≠ 0) :
      ∃ (a b : ℕ)
        (L : GramComponentPhaseChart (D.dressedLaurentFamily exponent z *
          (D.dressedLaurentFamily exponent z)ᴴ) (Fin a))
        (_R : GramComponentPhaseChart ((D.dressedLaurentFamily exponent z)ᴴ *
          D.dressedLaurentFamily exponent z) (Fin b)),
        (∀ i j, (L.componentTopProjection * D.dressedLaurentFamily exponent z) i j ≠ 0) ∧
        L.componentTopProjection * D.dressedLaurentFamily exponent 1 ≠ 0 := by
    obtain ⟨w, rfl⟩ := exists_qbarPoint_of_isGaussianRationalPoint s live
    obtain ⟨a, b, L, R, _, _, h₁, h₂⟩ := charts w
    exact ⟨a, b, L, R, h₁, h₂⟩
  have chartTop {m : ℕ} {Y : Type} [Fintype Y] [Nonempty Y] {H : Matrix Y Y ℂ}
      (C : GramComponentPhaseChart H (Fin m)) : IsTopEigenprojection H C.componentTopProjection := by
    rw [← chartTopMatrix_eq]
    exact isTopEigenprojection_chartTopMatrix C
  obtain ⟨a, b, left, right, anchor₀, baseNonzero⟩ := chartsAt X.z₀ X.sample (X.live _ X.mem)
  have count := gramComponentCount_eq (D.dressedLaurentFamily exponent X.z₀) left right
  have equal : a = b := by simpa only [Fintype.card_fin] using count
  subst b
  have leftEq : left.componentTopProjection = X.left :=
    (chartTop left).unique (X.leftTop _ X.mem X.sample)
  have rightEq : right.componentTopProjection = X.right :=
    (chartTop right).unique (X.rightTop _ X.mem X.sample)
  let V := left.rowSumChart.componentColumns
  let W := right.rowSumChart.componentColumns
  let root : Fin a := left.component (Classical.choice inferInstance)
  have Vproj : V * Vᴴ = X.left :=
    left.rowSumChart.componentColumns_projector.trans
      (left.componentTopProjection_eq_weighted.symm.trans leftEq)
  have Wproj : W * Wᴴ = X.right :=
    right.rowSumChart.componentColumns_projector.trans
      (right.componentTopProjection_eq_weighted.symm.trans rightEq)
  have isoV : Vᴴ * V = 1 := left.rowSumChart.componentColumns_isometry
  have isoW : Wᴴ * W = 1 := right.rowSumChart.componentColumns_isometry
  have keep : X.left * V = V := by rw [← Vproj, Matrix.mul_assoc, isoV, Matrix.mul_one]
  obtain ⟨re, im, reInfinite, imInfinite, reRat, imRat, reNonzero, box⟩ :=
    exists_rationalComplexBox_of_isOpen X.isOpen X.mem
  have gluing (u v : T → ℝ) (hu : ∀ t, u t ∈ re t) (hv : ∀ t, v t ∈ im t) :
      let z (t : T) : ℂ := (u t : ℂ) + Complex.I * (v t : ℂ)
      (V * Vᴴ) * D.dressedLaurentFamily exponent z = D.dressedLaurentFamily exponent z * (W * Wᴴ) ∧
        ∃ c : ℂ, c ≠ 0 ∧ (D.dressedLaurentFamily exponent z *
          (D.dressedLaurentFamily exponent z)ᴴ) * V = c • V := by
    intro z
    have hz : z ∈ X.U := box u v hu hv
    have s : IsGaussianRationalPoint z :=
      isGaussianRationalPoint_of_rational (fun t => reRat t (hu t)) (fun t => imRat t (hv t))
    obtain ⟨_, _, L, R, _, _⟩ := chartsAt z s (X.live z hz)
    have Leq : L.componentTopProjection = X.left := (chartTop L).unique (X.leftTop z hz s)
    have Req : R.componentTopProjection = X.right := (chartTop R).unique (X.rightTop z hz s)
    have commute := gramTopProjections_intertwine (D.dressedLaurentFamily exponent z)
      L.rowSumChart R.rowSumChart (gramComponentCaps_eq (D.dressedLaurentFamily exponent z) L R)
    rw [← L.componentTopProjection_eq_weighted, ← R.componentTopProjection_eq_weighted, Leq,
      Req] at commute
    have eigen := gram_mul_componentTopProjection L
    rw [Leq] at eigen
    rw [Vproj, Wproj]
    refine ⟨commute, (L.cap : ℂ), Complex.ofReal_ne_zero.mpr L.positiveCap.ne', ?_⟩
    calc _ = (D.dressedLaurentFamily exponent z * (D.dressedLaurentFamily exponent z)ᴴ) *
          (X.left * V) := by rw [keep]
      _ = (L.cap : ℂ) • V := by rw [← Matrix.mul_assoc, eigen, Matrix.smul_mul, keep]
  have compression : IsUnit (Vᴴ * D.dressedLaurentFamily exponent X.z₀ * W) :=
    gramTopCompression_isUnit (D.dressedLaurentFamily exponent X.z₀) left.rowSumChart
      right.rowSumChart (gramComponentCaps_eq (D.dressedLaurentFamily exponent X.z₀) left right)
  have anchorX : ∀ i j, (X.left * D.dressedLaurentFamily exponent X.z₀) i j ≠ 0 := by
    rw [← leftEq]
    exact anchor₀
  have continuation := finiteLaurent_projectedAnchor_of_box (D.numberedDressedMatrix 1) exponent
    V W root isoV isoW re im reInfinite imInfinite reNonzero gluing X.z₀ (X.live _ X.mem)
    compression (by rw [Vproj]; exact anchorX) (by rw [Vproj, ← leftEq]; exact baseNonzero)
  rw [Vproj, Wproj] at continuation
  have cont : ∀ z : T → ℂ, (∀ t, z t ≠ 0) →
      X.left * D.dressedLaurentFamily exponent z = D.dressedLaurentFamily exponent z * X.right ∧
      ∃ c : ℂ, X.left * D.dressedLaurentFamily exponent z =
        c • (X.left * D.dressedLaurentFamily exponent 1) := continuation.2
  let i₀ : Fin l := Classical.choice inferInstance
  let j₀ : Fin r := Classical.choice inferInstance
  have r₀live : (X.left * D.dressedLaurentFamily exponent X.z₀) i₀ j₀ ≠ 0 := anchorX i₀ j₀
  let c (z : T → ℂ) : ℂ := (X.left * D.dressedLaurentFamily exponent z) i₀ j₀ /
    (X.left * D.dressedLaurentFamily exponent X.z₀) i₀ j₀
  refine ⟨c, ⟨l, fun u => X.left i₀ u * D.numberedDressedMatrix 1 u j₀ /
      (X.left * D.dressedLaurentFamily exponent X.z₀) i₀ j₀, fun u => exponent u j₀,
      fun z => ?_⟩, div_self r₀live, fun z live => ⟨(cont z live).1, ?_⟩⟩
  · simp only [c, Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [dressedLaurentFamily, Matrix.of_apply, finiteLaurentRowTable]
    ring
  · obtain ⟨β, hβ⟩ := (cont z live).2
    obtain ⟨β₀, hβ₀⟩ := (cont X.z₀ (X.live _ X.mem)).2
    have β₀live : β₀ ≠ 0 := by
      intro zero
      apply r₀live
      rw [hβ₀, zero, zero_smul]
      rfl
    have scaled : X.left * D.dressedLaurentFamily exponent z =
        (β / β₀) • (X.left * D.dressedLaurentFamily exponent X.z₀) := by
      rw [hβ, hβ₀, smul_smul, div_mul_cancel₀ _ β₀live]
    have cRead : c z = β / β₀ := by
      change (X.left * D.dressedLaurentFamily exponent z) i₀ j₀ /
        (X.left * D.dressedLaurentFamily exponent X.z₀) i₀ j₀ = _
      rw [scaled, Matrix.smul_apply, smul_eq_mul]
      exact mul_div_cancel_right₀ _ r₀live
    rw [cRead]
    exact scaled

end SymPlGH.Paper
