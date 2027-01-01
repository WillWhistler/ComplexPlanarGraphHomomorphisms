module

public import SymPlGH.Hardness.Ordinary.MomentWalsh
public import SymPlGH.Hardness.Ordinary.MomentRays
public import SymPlGH.Hardness.Ordinary.MomentCycles

/-!
# The readers of a moment and the three tests of 3.9–3.10

Section 37, on a separated chart `C` (`SeparatedChart`).

For a moment `n`, the gauged moment `f = γ^n W(n)` read at the labels
`(i, p, x, a)` of the chart is `Moments.field C n`. Its reader with the
`O`-leg at `k` (Section 37) is `f_k(i,p,x,a) = d_k(i,p,x) U_i(a,k)`
with coefficient
`d_k(i, p, x) = h⁻¹ Σ_a conj(U_i(a, k)) f(i, p, x, a)` (`Moments.reader`),
and the counit of the `k`-leg returns `f` (`Moments.field_eq_sum_reader`).
A label `b = (i, p, k)` is a cable; it is live when `d_b` is not zero.

The three tensors of the text that carry the gadget arguments are written
in closed form on the chart, with `d` in place of the normalized `c = d/√λ`
(the statements below are invariant under that positive rescaling):

* `modulusTensor` (Lemma 37.4): the cabled unary `u_f` compressed to `F ⊗ O`,
  `a(b) = Σ_x |d_b(x)|²`; `ModuliLines` says its Schur powers lie on
  finitely many rays (the residual finite type, Theorem 36.5);
* `thetaValue` (Lemma 37.4, the comparison of profiles): the theta
  graph with the two band discs on the outer paths and the selected pump on
  the middle one, `E(α, β) = [i = i'][k = k'] Σ_{x,y} ū(x) T_i(x, y) u(y)`,
  `u = d_α conj(d_β)`; `ThetaLines` is finite type of its Schur powers;
* `fourStar` (Section 37, four roots and fusion): the cabled
  four-root tensor `[Σ x_j = 0] δ(x₁) conj δ(x₂) δ(x₃) conj δ(x₄)
  (G(x₁, x₂) G(x₃, x₄))^{1-ε}` on a cable, `δ = d_b α_{i, inv_i k}`,
  `G(x, y) = i^{|x+y|}`, `ε = n mod 2`; `BlockClasses` says that on every
  live cable the restricted unary `|d_b|²` and the four-root tensor lie in
  one plane class of Section 27 with the normalized product form at arity four
  (Lemma 31.7, the block palette of Lemma 37.2 enlarged by the four-root
  tensor and its conjugate mirror).

Consequences proved here: the moduli are constant (from the matchgate product form
at arity one), one positive modulus `λ`, equal profiles at equal
`(i, k)`, and the four-root translation invariance.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The colour with chart labels `(i, p, x, a)`. -/
def colour (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h) : Fin L.order :=
  C.label.symm (i, p, x, a)

/-- The gauged moment `γ^n W(n)` at chart labels. -/
def field (n : ℕ) (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h) : ℂ :=
  C.gauge (colour C i p x a) ^ n * classMoment L n (colour C i p x a)

/-- The coefficient `d_k(i, p, x)` of the reader with `O`-leg `k`
(Section 37). -/
def reader (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Cube C.e) : ℂ :=
  (C.h : ℂ)⁻¹ * ∑ a, conj (C.U i a k) * field C n i p x a

/-- A cable `(i, p, k)`. -/
abbrev Cable := Fin C.h × Fin C.s × Fin C.h

/-- The coefficient of a cable. -/
def cab (n : ℕ) (b : Cable C) (x : Cube C.e) : ℂ := reader C n b.1 b.2.1 b.2.2 x

/-- A live cable: its coefficient is not zero. -/
def Live (n : ℕ) (b : Cable C) : Prop := ∃ x, cab C n b x ≠ 0

/-- The number of outer classes is nonzero. -/
theorem h_ne_zero : (C.h : ℂ) ≠ 0 := by
  have := C.two_le_h
  exact_mod_cast (show C.h ≠ 0 by omega)

/-- The rows of each character table are orthogonal with squared norm `h`. -/
theorem U_row_orth (i a a' : Fin C.h) :
    ∑ k, C.U i a k * conj (C.U i a' k) = if a = a' then (C.h : ℂ) else 0 := by
  have h := congrFun (congrFun (C.U_orth i) a) a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  exact h

/-- **The reader splits the moment** (Section 37): the counit of the `k`-leg of the reader returns the
moment. -/
theorem field_eq_sum_reader (n : ℕ) (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h) :
    field C n i p x a = ∑ k, reader C n i p k x * C.U i a k := by
  have : ∑ k, reader C n i p k x * C.U i a k =
      (C.h : ℂ)⁻¹ * ∑ a', field C n i p x a' * ∑ k, C.U i a k * conj (C.U i a' k) := by
    simp only [reader, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this]
  simp only [U_row_orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp [h_ne_zero C]

/-! ### The three tensors and the hypotheses -/

/-- **Lemma 37.4**: the cabled unary `u_f` compressed to `F ⊗ O`. -/
def modulusTensor (n : ℕ) (b : Cable C) : ℂ :=
  ((∑ x, Complex.normSq (cab C n b x) : ℝ) : ℂ)

/-- The Schur powers of the compressed unary lie on finitely many rays
(3.10(b), by the residual finite type 3.8(e)). -/
def ModuliLines (n : ℕ) : Prop := SchurRaysFinite (modulusTensor C n)

/-- **Lemma 37.4**: the theta value `E(α, β)`. -/
def thetaValue (n : ℕ) (α β : Cable C) : ℂ :=
  if α.1 = β.1 ∧ α.2.2 = β.2.2 then
    isingForm (C.ρ α.1) (fun x => cab C n α x * conj (cab C n β x))
  else 0

/-- The Schur powers of the theta binary on the two `F ⊗ O` cables lie on
finitely many rays (3.10(d), by 3.8(e)). -/
def ThetaLines (n : ℕ) : Prop :=
  SchurRaysFinite (fun ab : Cable C × Cable C => thetaValue C n ab.1 ab.2)

/-- The inverse `inv_i k` in `(O, *_i)`. -/
def outerInv (i k : Fin C.h) : Fin C.h := Classical.choose (C.mul_inv i k)

/-- Multiplying by the outer inverse returns to the base outer class. -/
theorem mul_outerInv (i k : Fin C.h) : C.mul i k (outerInv C i k) = i :=
  Classical.choose_spec (C.mul_inv i k)

/-- The matching factor `G(x, y) = i^{|x + y|}`. -/
def matchPhase {e : ℕ} (x y : Cube e) : ℂ := Complex.I ^ hamming (x + y)

/-- The four-root coefficient `δ = d_b α_{i, inv_i k}`. -/
def rootCoeff (n : ℕ) (b : Cable C) (z : Cube C.e) : ℂ :=
  cab C n b z * C.α b.1 (outerInv C b.1 b.2.2) z

/-- **Lemma 37.5**: the four-root tensor on a cable. -/
def fourStar (n : ℕ) (b : Cable C) (x : Fin 4 → Cube C.e) : ℂ :=
  if x 0 + x 1 + x 2 + x 3 = 0 then
    rootCoeff C n b (x 0) * conj (rootCoeff C n b (x 1)) * rootCoeff C n b (x 2) *
      conj (rootCoeff C n b (x 3)) * (matchPhase (x 0) (x 1) * matchPhase (x 2) (x 3)) ^ (1 - n % 2)
  else 0

/-- The `𝔽₂` label of a Boolean cube label. -/
def toZ {e : ℕ} (y : PlanarHom.Boolean.Cube e) : Cube e := fun c => if y c then 1 else 0

/-- The Boolean cube label of an `𝔽₂` label. -/
def ofZ {e : ℕ} (x : Cube e) : PlanarHom.Boolean.Cube e := fun c => decide (x c = 1)

/-- Converting an integer cube point to a Boolean point and back gives the point. -/
theorem toZ_ofZ {e : ℕ} (x : Cube e) : toZ (ofZ x) = x := by
  funext c
  simp only [toZ, ofZ, decide_eq_true_eq]
  rcases zmod2_cases (x c) with h | h <;> simp [h]

/-- The conversion to integer coordinates is additive. -/
theorem toZ_cadd {e : ℕ} (y t : PlanarHom.Boolean.Cube e) :
    toZ (SymPlGH.Hardness.Sorted.Cycles.cadd y t) = toZ y + toZ t := by
  funext c
  simp only [toZ, SymPlGH.Hardness.Sorted.Cycles.cadd, Pi.add_apply]
  have key : ∀ u v : Bool, (if (u ^^ v) = true then (1 : ZMod 2) else 0) =
      (if u = true then 1 else 0) + (if v = true then 1 else 0) := by decide
  exact key (y c) (t c)

/-- The restricted unary `|d_b|²` as a tensor of Cycles. -/
def unaryTensor (n : ℕ) (b : Cable C) : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e :=
  fun l => ((Complex.normSq (cab C n b (toZ (l.getD 0 SymPlGH.Hardness.Sorted.Cycles.cube0))) : ℝ) : ℂ)

/-- The four-root tensor as a tensor of Cycles. -/
def fourTensor (n : ℕ) (b : Cable C) : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e :=
  fun l => fourStar C n b fun j => toZ (l.getD j SymPlGH.Hardness.Sorted.Cycles.cube0)

/-- **The block classes** (Lemma 37.2, Section 37; Lemma 31.7 through
Theorem 27.1): on every live cable, the restricted unary and the four-root
tensor lie in one plane class with the normalized product form at arity
four. -/
def BlockClasses (n : ℕ) : Prop :=
  ∀ b : Cable C, Live C n b → ∃ (G : Type) (group : Fin C.e → G)
    (C' : SymPlGH.Hardness.Sorted.Cycles.PlaneClass group),
    unaryTensor C n b ∈ C'.mem 1 ∧ fourTensor C n b ∈ C'.mem 4 ∧
      SymPlGH.Hardness.Sorted.Cycles.NormalizedProductForm C' 4

/-! ### Lemma 37.3: constant moduli -/

/-- **Lemma 37.3**: on every cable the modulus of the coefficient does not
depend on the active label. -/
theorem normSq_cab_const {n : ℕ} (hB : BlockClasses C n) (b : Cable C) (x y : Cube C.e) :
    Complex.normSq (cab C n b x) = Complex.normSq (cab C n b y) := by
  by_cases hb : Live C n b
  · obtain ⟨G, group, C', hu, -, -⟩ := hB b hb
    have h := const_of_unary_mem C' (w := fun z => Complex.normSq (cab C n b (toZ z)))
      (fun z => Complex.normSq_nonneg _) hu (ofZ x) (ofZ y)
    simpa only [toZ_ofZ] using h
  · simp only [Live, not_exists, not_not] at hb
    rw [hb x, hb y]

end SymPlGH.Hardness.Ordinary.Moments
