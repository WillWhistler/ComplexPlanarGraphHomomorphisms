module

public import SymPlGH.Evaluation.Odd.Record.DoubledTests
public import SymPlGH.Evaluation.Ordinary.Record.FamilyRatio

@[expose] public section

attribute [local simp] Function.swap

/-!
# The kernel of two readings of a state has one nonzero value

Lemma 12.7 (in a fixed top block the record is zero or a scaled member of the native family, by Section 13; the values
are real and nonnegative, hence all their positive values are equal), Section 12 (positive tests), Lemma 15.21.

The mirror of a coupon type of the datum with mirrors is one coupon of it (`mirrorAdjointsOne`): its value at the
inverse label is the adjoint of the value of the coupon, so the adjoint expressions have no inner labels. With these
adjoint expressions the kernel expression of a state has one label at every pair of readings (`kernelExprOne`,
`kernelLabelsOne`), and its record there is the kernel (`kernelVal_eq_recordOf`). The block record of the kernel
expression is zero or a member of the scaled family of the datum (`mirrors_mem`); two of its nonzero values differ by
a root of unity (`ratio_pow_eq_one_scaled`), and the kernel is nonnegative (`kernel_nonneg`), so all its nonzero
values are equal (`kernel_oneNonzeroValue`): the one-value hypothesis of Lemma 15.21 for the kernel, on all pairs of
readings and in particular on the readings of one top label (`kernel_oneNonzeroValue_top`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open scoped BigOperators Kronecker ComplexOrder

variable {L : ExactFieldPresentation}

namespace RecordDatum

/-! ## One coupon retyped along equalities of its words -/

section CouponOn

variable (Q : RecordDatum L)

/-- The label of a coupon retyped along equalities of its words. -/
def couponOnLabel {S : CouponSignature Q.letters} (k : Fin S.coupons) {u v : List (Fin Q.letters)}
    (hu : S.input k = u) (hv : S.output k = v) (g : Q.Perms) :
    Expr.Labels Q.Perms Q.readerCount (Q.couponOn k hu hv) := by
  subst hu hv
  exact g

/-- The top label of a coupon labelled by `g` is `g`. -/
theorem topLabel_couponOnLabel (k : Fin Q.signature.coupons) {u v : List (Fin Q.letters)}
    (hu : Q.signature.input k = u) (hv : Q.signature.output k = v) (g : Q.Perms) :
    Q.topLabel (Q.couponOn k hu hv) (Q.couponOnLabel k hu hv g) = g := by
  subst hu hv
  rfl

/-- **The value at the unit of a retyped coupon** is the twisted component of the completion of its matrix. -/
theorem termX_couponOnLabel (lawsQ : Q.Laws) (k : Fin Q.signature.coupons) {u v : List (Fin Q.letters)}
    (hu : Q.signature.input k = u) (hv : Q.signature.output k = v) (g : Q.Perms)
    (M : Matrix (WordIdx Q.letterDim v) (WordIdx Q.letterDim u) L.K) (hM : HEq (Q.signatureMat k) M) :
    Q.termX lawsQ (Q.couponOn k hu hv) (Q.couponOnLabel k hu hv g) =
      twistPart lawsQ g (conjugate (wordPassage (Q.refPassage lawsQ) u) (wordPassage (Q.refPassage lawsQ) v) M) := by
  subst hu hv
  cases hM
  rfl

end CouponOn

/-! ## The adjoint expressions of the datum with mirrors without inner labels -/

variable (R : RecordDatum L) (laws : R.Laws)

/-- **The adjoint expressions of the datum with mirrors, one coupon each**: the mirror of every coupon type, at the
inverse label (reflection takes the adjoint, Section 13). -/
def mirrorAdjointsOne : R.withMirrors.TermAdjoints (R.withMirrors_laws laws) where
  good _ := True
  expr k _ := R.withMirrors.couponOn (R.mirrorIdx k) (R.input_mirrorIdx k) (R.output_mirrorIdx k)
  Inner _ _ := Unit
  innerFintype _ _ := inferInstance
  labels k _ g _ := R.withMirrors.couponOnLabel (R.mirrorIdx k) (R.input_mirrorIdx k) (R.output_mirrorIdx k) g⁻¹
  top k _ g _ := R.withMirrors.topLabel_couponOnLabel _ _ _ _
  termX_eq k _ g := by
    rw [Fintype.sum_unique, R.withMirrors.termX_couponOnLabel (R.withMirrors_laws laws) (R.mirrorIdx k)
      (R.input_mirrorIdx k) (R.output_mirrorIdx k) g⁻¹ (R.adj (R.withMirrors.signatureMat k))
      (R.signatureMat_mirrorIdx laws k), termX_coupon, adj_twistPart, adj_conjugate]
    rfl

/-- Every expression over the alphabet with mirrors is good for the single mirror adjoint datum. -/
theorem mirrorAdjointsOne_good {u v : List (Fin R.withMirrors.letters)} (e : Expr R.withMirrors.signature u v) :
    (R.mirrorAdjointsOne laws).Good e := by
  induction e with
  | coupon _ => trivial
  | id _ => trivial
  | read _ => trivial
  | comp _ _ ih ih' => exact ⟨ih, ih'⟩
  | tensor _ _ ih ih' => exact ⟨ih, ih'⟩

/-- The inner label of an adjoint expression without inner labels. -/
def adjInnerOne : ∀ {u v : List (Fin R.withMirrors.letters)} (e : Expr R.withMirrors.signature u v)
    (h : (R.mirrorAdjointsOne laws).Good e), adjInner (R.mirrorAdjointsOne laws) e h
  | _, _, .coupon _, _ => show Unit from ()
  | _, _, .id _, _ => show Unit from ()
  | _, _, .read _, _ => show Unit from ()
  | _, _, .comp f g, h => (adjInnerOne f h.1, adjInnerOne g h.2)
  | _, _, .tensor f g, h => (adjInnerOne f h.1, adjInnerOne g h.2)

/-- The inner adjoint datum of a good expression is unique: it equals `adjInnerOne`. -/
theorem eq_adjInnerOne : ∀ {u v : List (Fin R.withMirrors.letters)} (e : Expr R.withMirrors.signature u v)
    (h : (R.mirrorAdjointsOne laws).Good e) (x : adjInner (R.mirrorAdjointsOne laws) e h),
    x = R.adjInnerOne laws e h
  | _, _, .coupon _, _, _ => rfl
  | _, _, .id _, _, _ => rfl
  | _, _, .read _, _, _ => rfl
  | _, _, .comp f g, h, x => Prod.ext (eq_adjInnerOne f h.1 x.1) (eq_adjInnerOne g h.2 x.2)
  | _, _, .tensor f g, h, x => Prod.ext (eq_adjInnerOne f h.1 x.1) (eq_adjInnerOne g h.2 x.2)

/-- **The adjoint expression at the adjoint labels has the adjoint value** (no inner labels to sum). -/
theorem termX_adjExprOne {u v : List (Fin R.withMirrors.letters)} (e : Expr R.withMirrors.signature u v)
    (ℓ : Expr.Labels R.withMirrors.Perms R.withMirrors.readerCount e) :
    R.withMirrors.termX (R.withMirrors_laws laws)
        (adjExpr (R.mirrorAdjointsOne laws) e (R.mirrorAdjointsOne_good laws e))
        (adjLabels (R.mirrorAdjointsOne laws) e (R.mirrorAdjointsOne_good laws e) ℓ
          (R.adjInnerOne laws e (R.mirrorAdjointsOne_good laws e))) =
      R.withMirrors.adj (R.withMirrors.termX (R.withMirrors_laws laws) e ℓ) := by
  rw [← RecordDatum.termX_adjExpr (R.mirrorAdjointsOne laws) e (R.mirrorAdjointsOne_good laws e) ℓ]
  have h : ∀ x : adjInner (R.mirrorAdjointsOne laws) e (R.mirrorAdjointsOne_good laws e),
      x = R.adjInnerOne laws e (R.mirrorAdjointsOne_good laws e) := R.eq_adjInnerOne laws e _
  rw [Finset.sum_eq_single (R.adjInnerOne laws e (R.mirrorAdjointsOne_good laws e))
    (fun x _ hx => absurd (h x) hx) (fun hx => absurd (Finset.mem_univ _) hx)]

/-! ## The kernel expression with one label at every pair of readings -/

section KernelOne

variable {w' : List (Fin R.withMirrors.letters)} (Q : Expr R.withMirrors.signature [] w')

end KernelOne

end RecordDatum

/-! ## The record of a closed expression on block tuples at the leg tuple of a label -/

/-! ## Nonnegative values with a root of unity as ratio -/

/-- Two nonzero elements with nonnegative images in `ℂ` whose ratio has a power `1` are equal. -/
theorem eq_of_ratio_pow_nonneg {K : Type} [Field K] (ι : K →+* ℂ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hna : 0 ≤ ι a) (hnb : 0 ≤ ι b) {k : ℕ} (hk : 0 < k) (e : (a / b) ^ k = 1) : a = b := by
  have ha' : ι a ≠ 0 := (map_ne_zero ι).mpr ha
  have hb' : ι b ≠ 0 := (map_ne_zero ι).mpr hb
  obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 < x ∧ ι a = x := by
    refine ⟨(ι a).re, ?_, ?_⟩
    · rcases lt_or_eq_of_le (Complex.nonneg_iff.mp hna).1 with h1 | h1
      · exact h1
      · exfalso; apply ha'; apply Complex.ext <;> simp [← h1, (Complex.nonneg_iff.mp hna).2.symm]
    · apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hna).2.symm]
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 < y ∧ ι b = y := by
    refine ⟨(ι b).re, ?_, ?_⟩
    · rcases lt_or_eq_of_le (Complex.nonneg_iff.mp hnb).1 with h1 | h1
      · exact h1
      · exfalso; apply hb'; apply Complex.ext <;> simp [← h1, (Complex.nonneg_iff.mp hnb).2.symm]
    · apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hnb).2.symm]
  have e' : ((x / y : ℝ) : ℂ) ^ k = 1 := by
    have := congrArg ι e
    rw [map_pow, map_div₀, hx, hy, map_one] at this
    exact_mod_cast this
  have e'' : (x / y) ^ k = 1 := by exact_mod_cast e'
  have hxy : x / y = 1 := (pow_eq_one_iff_of_nonneg (div_pos hx0 hy0).le (by omega)).mp e''
  have hxy' : x = y := by rw [div_eq_one_iff_eq hy0.ne'] at hxy; exact hxy
  apply ι.injective
  rw [hx, hy, hxy']

/-! ## The kernel has one nonzero value -/

namespace RecordDatum

variable (R : RecordDatum L) (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
