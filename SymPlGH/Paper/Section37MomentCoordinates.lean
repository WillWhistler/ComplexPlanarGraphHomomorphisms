module

public import SymPlGH.Hardness.Ordinary.MomentFormClosed
public import SymPlGH.Hardness.Ordinary.MomentSteps
public import SymPlGH.Hardness.Ordinary.MomentFormAssembly
public import SymPlGH.Hardness.Ordinary.ResidualTorsionProof
public import SymPlGH.Hardness.Ordinary.ResidualNoPumpExact
public import SymPlGH.Paper.Section32CrossingTestPrintedExact

/-!
# The moments in the coordinates (Lemmas 37.3(b), 37.4 and 37.5)

Lemmas 37.3(b), 37.4 and 37.5 of the paper, at a host whose problem is not `#P`-hard, for an
extremal pump with the coordinates of Theorem 35.1 (a `SeparatedChart`), with the standing unit
diagonal of the core. The coefficient `δ_d(g, p, j, s)` is `cab C d (g, p, j) s`; a triple is live
when its coefficient is not identically zero.

* `blockClasses`: at every degree, the restricted unary and the four-root tensor of every live
  cable lie in one plane class (Lemma 37.3(a) applied to the cables, as in the paper's proof).
* `moduliLines`, `thetaLines`: the moduli and theta values at every degree lie on finitely many
  rays.
* `normSq_const`: Lemma 37.3(b).
* `one_modulus`, `profile_eq`, `proportional`: Lemma 37.4.
* `isQuadPhase`, `bitsQuadratic`: Lemma 37.5, in the normalization of the cables and as printed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MomentCoordinates

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.Cycles SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement
open scoped ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- A separated chart has order at least two. -/
theorem two_le_order (C : SeparatedChart P L X) : 2 ≤ L.order := by
  have h0 : 0 < C.h := by have := C.two_le_h; omega
  have h1 : 1 ≤ C.h * C.s * 2 ^ C.e := Nat.mul_pos (Nat.mul_pos h0 C.s_pos) (by positivity)
  calc 2 ≤ C.h := C.two_le_h
    _ = C.h * 1 := by ring
    _ ≤ C.h * (C.h * C.s * 2 ^ C.e) := Nat.mul_le_mul_left _ h1
    _ = L.order := by rw [C.order_eq]; ring

/-- At a degree with no moment, no cable is live. -/
theorem not_live_of_moment_eq_zero (C : SeparatedChart P L X) {n : ℕ}
    (hn : ¬ ∃ c, classMoment L n c ≠ 0) (b : Cable C) : ¬ Live C n b := by
  rintro ⟨x, hx⟩
  apply hx
  push Not at hn
  simp [cab, reader, field, hn]

/-- **The block classes** at every degree: on every live cable the restricted unary `|δ_d|²` and
the four-root tensor lie in one plane class with the normalized product form at arity four. -/
theorem blockClasses (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) (n : ℕ) : BlockClasses C n := by
  by_cases hn : ∃ c, classMoment L n c ≠ 0
  · have hw : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
    exact blockClasses_of_access C hw (blockAccess_of_atoms C Extract.matchgateExtraction
      (holantPointPayment_of HolantLadder.holantProductInterpolation openGraphWriter)
      (holantTiedPayment_of HolantLadder.holantProductInterpolation)
      (fun F _ _ cube => Writer.graphHolantWriter F cube) nh
      (cableAtomStatement_of_lift SymPlGH.MixedRootedPair.pair_cable_cofacial
        SymPlGH.MixedRootedPair.pair_glue_cofacial cableLiftStatement_holds P L hdiag
        (two_le_order C) nh X hX C n hn))
  · intro b hb
    exact absurd hb (not_live_of_moment_eq_zero C hn b)

/-- The moduli lines and the theta lines at every degree. -/
theorem lines (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) (n : ℕ) : ModuliLines C n ∧ ThetaLines C n :=
  lines_of C nh hX hdiag
    (fun ι => residualNoPump_of_exact Chart.actual_nonnegative_class_theorem hdiag nh hX C ι
      (exactOCrossedTest_printed nh hX C))
    (fun ι => residualTorsion nh hX C ι) n

/-- **Lemma 37.3(b)** (the modulus does not depend on the bits): for every degree `d` and every
triple `(g, p, j)` the function `s ↦ |δ_d(g, p, j, s)|²` is constant. -/
theorem normSq_const (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) (d : ℕ) (b : Cable C)
    (s s' : Cube C.e) : Complex.normSq (cab C d b s) = Complex.normSq (cab C d b s') :=
  normSq_cab_const C (blockClasses hdiag nh hX C d) b s s'

/-- **Lemma 37.4(i)** (one modulus): at every degree `d` there is `c_d > 0` with
`|δ_d(g, p, j, s)|² = c_d` for all live triples `(g, p, j)` and all `s`. -/
theorem one_modulus (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : Cable C, Live C d b → ∀ s, Complex.normSq (cab C d b s) = c := by
  have hB := blockClasses hdiag nh hX C d
  have hA := (lines hdiag nh hX C d).1
  by_cases h : ∃ b₀ : Cable C, Live C d b₀
  · obtain ⟨b₀, hb₀⟩ := h
    refine ⟨Complex.normSq (cab C d b₀ 0), normSq_pos_of_live C hB hb₀ 0, fun b hb s => ?_⟩
    rw [normSq_cab_const C hB b s 0]
    exact normSq_eq_of_live C hB hA hb hb₀
  · push Not at h
    exact ⟨1, one_pos, fun b hb => absurd hb (h b)⟩

/-- **Lemma 37.4(ii)**, as an identity: for live triples `(g, p, j)` and `(g, p', j)`,
`δ_d(g, p, j, s) δ_d(g, p', j, 0) = δ_d(g, p, j, 0) δ_d(g, p', j, s)`. -/
theorem profile_eq (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) (d : ℕ) {α β : Cable C}
    (hα : Live C d α) (hβ : Live C d β) (hi : α.1 = β.1) (hk : α.2.2 = β.2.2) (s : Cube C.e) :
    cab C d α s * cab C d β 0 = cab C d α 0 * cab C d β s :=
  Moments.profile_eq C (blockClasses hdiag nh hX C d) (lines hdiag nh hX C d).1
    (lines hdiag nh hX C d).2 hα hβ hi hk s

/-- **Lemma 37.4(ii)** (the residual label enters by a constant): for live triples `(g, p, j)` and
`(g, p', j)` the functions `δ_d(g, p, j, ·)` and `δ_d(g, p', j, ·)` are proportional. -/
theorem proportional (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) (d : ℕ) {α β : Cable C}
    (hα : Live C d α) (hβ : Live C d β) (hi : α.1 = β.1) (hk : α.2.2 = β.2.2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, cab C d α s = c * cab C d β s := by
  have hB := blockClasses hdiag nh hX C d
  have hα0 : cab C d α 0 ≠ 0 := Complex.normSq_pos.mp (normSq_pos_of_live C hB hα 0)
  have hβ0 : cab C d β 0 ≠ 0 := Complex.normSq_pos.mp (normSq_pos_of_live C hB hβ 0)
  refine ⟨cab C d α 0 / cab C d β 0, div_ne_zero hα0 hβ0, fun s => ?_⟩
  have h := profile_eq hdiag nh hX C d hα hβ hi hk s
  field_simp
  linear_combination h

/-- **Lemma 37.5** (the bits enter by a quadratic phase): for every degree `d` and every live
triple `(g, p, j)`, the normalized coefficient `s ↦ δ_d(g, p, j, s) α(s) / (δ_d(g, p, j, 0) α(0))`,
with `α` the endpoint phase of `g` at the inverse of `j`, is a quadratic phase. -/
theorem isQuadPhase (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) (d : ℕ) {b : Cable C}
    (hb : Live C d b) : IsQuadPhase fun s => rootCoeff C d b s / rootCoeff C d b 0 :=
  isQuadPhase_rootCoeff C (blockClasses hdiag nh hX C d) hb

/-- **Lemma 37.5** (the bits enter by a quadratic phase), as printed: for every degree `d` and
every live triple `(g, p, j)`, the function `s ↦ δ_d(g, p, j, s) conj (α_gj(s)) / δ_d(g, p, j, 0)`
is a quadratic phase. -/
theorem bitsQuadratic (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) (d : ℕ) {b : Cable C}
    (hb : Live C d b) :
    IsQuadPhase fun s => cab C d b s * conj (C.α b.1 b.2.2 s) / cab C d b 0 := by
  have h1 := isQuadPhase hdiag nh hX C d hb
  have h2 := (C.fusion b.1 b.2.2 (outerInv C b.1 b.2.2)).inv
  have h3 := (isQuadPhase_ipowHamming (e := C.e)).inv
  have hB := blockClasses hdiag nh hX C d
  have hc0 : cab C d b 0 ≠ 0 := Complex.normSq_pos.mp (normSq_pos_of_live C hB hb 0)
  convert (h1.mul h2).mul h3 using 1
  funext s
  have hα : ∀ i j, C.α i j s ≠ 0 := fun i j h => by
    have := C.α_unimodular i j s
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have hconj : conj (C.α b.1 b.2.2 s) = (C.α b.1 b.2.2 s)⁻¹ :=
    eq_inv_of_mul_eq_one_left (C.α_unimodular b.1 b.2.2 s)
  have hI : Complex.I ^ hamming s ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  simp only [rootCoeff, C.α_zero, mul_one, mul_outerInv, C.α_diag, hconj]
  have := hα b.1 b.2.2
  have := hα b.1 (outerInv C b.1 b.2.2)
  field_simp

end SymPlGH.Paper.MomentCoordinates
