module

public import SymPlGH.Decision.RealTest.FixedTables
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Complex.Basic

/-!
# The corollary for fixed tables: complex arrays

Lemma 17.29, for fixed tables: for finitely many complex arrays there
are arrays of the same shapes, all over one number field, satisfying each polynomial identity with algebraic
coefficients in the entries and their conjugates that the original arrays satisfy. Any finite list of strict
polynomial inequalities in the real coordinates that holds for the original arrays can be kept as
well. Used in Section 15.

* `exists_algebraic_realization_fintype`: the real form on any finite set of coordinates.
* `exists_algebraic_complex_realization`: the complex form. Entries `z : σ → ℂ` become
  algebraic entries `w`; every identity `P(z, z̄) = 0` with algebraic coefficients gives
  `P(w, w̄) = 0`, and finitely many strict inequalities in the real and imaginary parts
  persist. The proof applies the real form to the real and imaginary parts: `P(a + ib, a - ib)`
  is a complex polynomial in `a, b` with algebraic coefficients, and its real and imaginary
  parts are real polynomials in `a, b` with real algebraic coefficients.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open MvPolynomial

/-- Coefficients in `AlgR`. -/
def AlgCoeffs {σ : Type} (P : MvPolynomial σ ℝ) : Prop := ∀ m, P.coeff m ∈ AlgR

/-- A real polynomial has algebraic coefficients exactly when it is the image of a polynomial over
    the real algebraic numbers. -/
theorem algCoeffs_iff_mem_range {σ : Type} (P : MvPolynomial σ ℝ) :
    AlgCoeffs P ↔ P ∈ Set.range (MvPolynomial.map (algebraMap AlgR ℝ)) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h c hc
    obtain ⟨m, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, h m⟩, rfl⟩
  · intro h m
    by_cases hm : P.coeff m = 0
    · rw [hm]; exact AlgR.zero_mem
    · obtain ⟨c, hc⟩ := h (MvPolynomial.mem_coeffs_iff.mpr ⟨m, by simpa using hm, rfl⟩)
      rw [← hc]
      exact c.2

/-- Renaming the variables keeps algebraic coefficients. -/
theorem AlgCoeffs.rename {σ τ : Type} {P : MvPolynomial σ ℝ} (h : AlgCoeffs P) (f : σ → τ) :
    AlgCoeffs (rename f P) := by
  rw [algCoeffs_iff_mem_range] at h ⊢
  obtain ⟨PA, rfl⟩ := h
  exact ⟨MvPolynomial.rename f PA, MvPolynomial.map_rename _ _ _⟩

/-- **The real form on any finite set of coordinates.** -/
theorem exists_algebraic_realization_fintype {σ : Type} [Fintype σ] (x : σ → ℝ)
    (ineqs : List (MvPolynomial σ ℝ)) (algI : ∀ Q ∈ ineqs, AlgCoeffs Q)
    (pos : ∀ Q ∈ ineqs, 0 < MvPolynomial.eval x Q) :
    ∃ y : σ → ℝ, (∀ i, y i ∈ AlgR) ∧ (∀ Q ∈ ineqs, 0 < MvPolynomial.eval y Q) ∧
      ∀ P : MvPolynomial σ ℝ, AlgCoeffs P → MvPolynomial.eval x P = 0 → MvPolynomial.eval y P = 0 := by
  let e := Fintype.equivFin σ
  have evalR : ∀ (v : Fin (Fintype.card σ) → ℝ) (P : MvPolynomial σ ℝ),
      MvPolynomial.eval v (rename e P) = MvPolynomial.eval (v ∘ e) P := fun v P => MvPolynomial.eval_rename _ _ _
  obtain ⟨y, yalg, ypos, yzero⟩ := exists_algebraic_realization (x ∘ e.symm)
    (ineqs.map (rename e))
    (by
      intro Q hQ m
      obtain ⟨Q', hQ', rfl⟩ := List.mem_map.mp hQ
      exact (algI Q' hQ').rename e m)
    (by
      intro Q hQ
      obtain ⟨Q', hQ', rfl⟩ := List.mem_map.mp hQ
      rw [evalR]
      simpa [Function.comp_def] using pos Q' hQ')
  refine ⟨y ∘ e, fun i => yalg _, fun Q hQ => ?_, fun P hP hx => ?_⟩
  · have := ypos _ (List.mem_map_of_mem hQ)
    rwa [evalR] at this
  · have := yzero (rename e P) (hP.rename e) (by rw [evalR]; simpa [Function.comp_def] using hx)
    rwa [evalR] at this

/-! ## Complex arrays -/

/-- The complex algebraic numbers. -/
noncomputable abbrev AlgC : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- A complex number is algebraic exactly when it is algebraic over `ℚ`. -/
theorem mem_algC {c : ℂ} : c ∈ AlgC ↔ IsAlgebraic ℚ c := mem_algebraicClosure_iff

/-- A real number whose complex image is algebraic is algebraic. -/
theorem mem_algR_of_ofReal {x : ℝ} (h : (x : ℂ) ∈ AlgC) : x ∈ AlgR := by
  rw [mem_algR]
  have h' : IsAlgebraic ℚ (algebraMap ℝ ℂ x) := mem_algC.mp h
  exact (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp h'

/-- A real algebraic number is a complex algebraic number. -/
theorem ofReal_mem_algC {x : ℝ} (h : x ∈ AlgR) : (x : ℂ) ∈ AlgC := by
  rw [mem_algC]
  have : IsAlgebraic ℚ x := mem_algR.mp h
  simpa using this.algHom ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)

/-- The conjugate of an algebraic complex number is algebraic. -/
theorem conj_mem_algC {c : ℂ} (h : c ∈ AlgC) : (starRingEnd ℂ) c ∈ AlgC := by
  rw [mem_algC] at h ⊢
  simpa using h.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)

/-- The imaginary unit is algebraic. -/
theorem I_mem_algC : Complex.I ∈ AlgC := by
  rw [mem_algC]
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  · simp

/-- One half is algebraic. -/
theorem two_inv_mem_algC : (2 : ℂ)⁻¹ ∈ AlgC := by
  rw [mem_algC]
  have h := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) ((2 : ℚ)⁻¹)
  convert h using 1
  simp

/-- The real part of an algebraic complex number is an algebraic real. -/
theorem re_mem_algR {c : ℂ} (h : c ∈ AlgC) : c.re ∈ AlgR := by
  apply mem_algR_of_ofReal
  have e : (c.re : ℂ) = (c + (starRingEnd ℂ) c) * (2 : ℂ)⁻¹ := by
    apply Complex.ext
    all_goals first | (simp; done) | (simp; ring)
  rw [e]
  exact AlgC.mul_mem (AlgC.add_mem h (conj_mem_algC h)) two_inv_mem_algC

/-- The imaginary part of an algebraic complex number is an algebraic real. -/
theorem im_mem_algR {c : ℂ} (h : c ∈ AlgC) : c.im ∈ AlgR := by
  apply mem_algR_of_ofReal
  have e : (c.im : ℂ) = (c - (starRingEnd ℂ) c) * (2 : ℂ)⁻¹ * (-Complex.I) := by
    apply Complex.ext
    all_goals first | (simp; done) | (simp; ring)
  rw [e]
  exact AlgC.mul_mem (AlgC.mul_mem (AlgC.sub_mem h (conj_mem_algC h)) two_inv_mem_algC)
    (AlgC.neg_mem I_mem_algC)

variable {σ : Type} [Fintype σ]

/-- The substitution `z ↦ a + i b`, `z̄ ↦ a - i b` (`inl` the real parts, `inr` the imaginary
parts). -/
noncomputable def complexSubst : σ ⊕ σ → MvPolynomial (σ ⊕ σ) ℂ :=
  Sum.elim (fun i => X (Sum.inl i) + C Complex.I * X (Sum.inr i))
    (fun i => X (Sum.inl i) - C Complex.I * X (Sum.inr i))

omit [Fintype σ] in
/-- Substituting real and imaginary parts evaluates the polynomial at `u + iv` and `u - iv`. -/
theorem eval_bind_complexSubst (P : MvPolynomial (σ ⊕ σ) ℂ) (v : σ ⊕ σ → ℝ) :
    MvPolynomial.eval (fun j => (v j : ℂ)) (bind₁ complexSubst P) =
      MvPolynomial.eval (Sum.elim (fun i => (v (Sum.inl i) : ℂ) + Complex.I * v (Sum.inr i))
        (fun i => (v (Sum.inl i) : ℂ) - Complex.I * v (Sum.inr i))) P := by
  rw [MvPolynomial.eval, eval₂Hom_bind₁]
  show (eval₂Hom (RingHom.id ℂ) _) P = (eval₂Hom (RingHom.id ℂ) _) P
  congr 2
  funext j
  cases j <;> simp [complexSubst]

/-- The real part of the coefficients. -/
noncomputable def rePart (Q : MvPolynomial (σ ⊕ σ) ℂ) : MvPolynomial (σ ⊕ σ) ℝ :=
  ∑ d ∈ Q.support, monomial d (Q.coeff d).re

/-- The imaginary part of the coefficients. -/
noncomputable def imPart (Q : MvPolynomial (σ ⊕ σ) ℂ) : MvPolynomial (σ ⊕ σ) ℝ :=
  ∑ d ∈ Q.support, monomial d (Q.coeff d).im

omit [Fintype σ] in
/-- The coefficients of the real part are the real parts of the coefficients. -/
theorem coeff_rePart (Q : MvPolynomial (σ ⊕ σ) ℂ) (m) : (rePart Q).coeff m = (Q.coeff m).re := by
  classical
  rw [rePart, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  first | rw [Finset.sum_ite_eq'] | rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, Complex.zero_re]

omit [Fintype σ] in
/-- The coefficients of the imaginary part are the imaginary parts of the coefficients. -/
theorem coeff_imPart (Q : MvPolynomial (σ ⊕ σ) ℂ) (m) : (imPart Q).coeff m = (Q.coeff m).im := by
  classical
  rw [imPart, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  first | rw [Finset.sum_ite_eq'] | rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, Complex.zero_im]

/-- A complex polynomial at real arguments is the sum of its coefficients times the real monomials. -/
theorem eval_ofReal (Q : MvPolynomial (σ ⊕ σ) ℂ) (v : σ ⊕ σ → ℝ) :
    MvPolynomial.eval (fun j => (v j : ℂ)) Q =
      ∑ d ∈ Q.support, Q.coeff d * ((∏ i, v i ^ d i : ℝ) : ℂ) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  push_cast
  rfl

/-- A real monomial evaluates to its coefficient times the product of powers. -/
theorem eval_monomial_real (d : σ ⊕ σ →₀ ℕ) (r : ℝ) (v : σ ⊕ σ → ℝ) :
    MvPolynomial.eval v (monomial d r) = r * ∏ i, v i ^ d i := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

/-- The real part polynomial evaluates to the real part of the value. -/
theorem eval_rePart (Q : MvPolynomial (σ ⊕ σ) ℂ) (v : σ ⊕ σ → ℝ) :
    MvPolynomial.eval v (rePart Q) = (MvPolynomial.eval (fun j => (v j : ℂ)) Q).re := by
  rw [eval_ofReal, Complex.re_sum, rePart, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial_real, Complex.re_mul_ofReal]

/-- The imaginary part polynomial evaluates to the imaginary part of the value. -/
theorem eval_imPart (Q : MvPolynomial (σ ⊕ σ) ℂ) (v : σ ⊕ σ → ℝ) :
    MvPolynomial.eval v (imPart Q) = (MvPolynomial.eval (fun j => (v j : ℂ)) Q).im := by
  rw [eval_ofReal, Complex.im_sum, imPart, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial_real, Complex.im_mul_ofReal]

omit [Fintype σ] in
/-- The substitution keeps algebraic coefficients. -/
theorem coeff_bind_complexSubst_mem {P : MvPolynomial (σ ⊕ σ) ℂ} (hP : ∀ m, P.coeff m ∈ AlgC) (m) :
    (bind₁ complexSubst P).coeff m ∈ AlgC := by
  let ι : AlgC →+* ℂ := algebraMap AlgC ℂ
  have range : ∀ Q : MvPolynomial (σ ⊕ σ) ℂ, (∀ m, Q.coeff m ∈ AlgC) →
      Q ∈ Set.range (MvPolynomial.map ι) := by
    intro Q hQ
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨Q.coeff m, hQ m⟩, rfl⟩
  obtain ⟨PA, rfl⟩ := range P hP
  let iA : AlgC := ⟨Complex.I, I_mem_algC⟩
  let gA : σ ⊕ σ → MvPolynomial (σ ⊕ σ) AlgC :=
    Sum.elim (fun i => X (Sum.inl i) + C iA * X (Sum.inr i))
      (fun i => X (Sum.inl i) - C iA * X (Sum.inr i))
  have hg : (fun j => MvPolynomial.map ι (gA j)) = complexSubst := by
    funext j
    cases j <;> simp [gA, complexSubst, ι, iA]
  have : bind₁ complexSubst (MvPolynomial.map ι PA) = MvPolynomial.map ι (bind₁ gA PA) := by
    rw [map_bind₁, hg]
  rw [this, MvPolynomial.coeff_map]
  exact ((bind₁ gA PA).coeff m).2

/-- **(Lemma 17.29), corollary for fixed tables (complex form).** -/
theorem exists_algebraic_complex_realization (z : σ → ℂ) (ineqs : List (MvPolynomial (σ ⊕ σ) ℝ))
    (algI : ∀ Q ∈ ineqs, AlgCoeffs Q)
    (pos : ∀ Q ∈ ineqs, 0 < MvPolynomial.eval (Sum.elim (fun i => (z i).re) (fun i => (z i).im)) Q) :
    ∃ w : σ → ℂ, (∀ i, IsAlgebraic ℚ (w i)) ∧
      (∀ Q ∈ ineqs, 0 < MvPolynomial.eval (Sum.elim (fun i => (w i).re) (fun i => (w i).im)) Q) ∧
      ∀ P : MvPolynomial (σ ⊕ σ) ℂ, (∀ m, IsAlgebraic ℚ (P.coeff m)) →
        MvPolynomial.eval (Sum.elim z fun i => (starRingEnd ℂ) (z i)) P = 0 →
        MvPolynomial.eval (Sum.elim w fun i => (starRingEnd ℂ) (w i)) P = 0 := by
  let x : σ ⊕ σ → ℝ := Sum.elim (fun i => (z i).re) (fun i => (z i).im)
  obtain ⟨y, yalg, ypos, yzero⟩ := exists_algebraic_realization_fintype x ineqs algI pos
  let w : σ → ℂ := fun i => ⟨y (Sum.inl i), y (Sum.inr i)⟩
  have wsplit : ∀ i, w i = (y (Sum.inl i) : ℂ) + Complex.I * y (Sum.inr i) := by
    intro i; apply Complex.ext <;> simp [w]
  have zsplit : ∀ i, z i = (x (Sum.inl i) : ℂ) + Complex.I * x (Sum.inr i) := by
    intro i; apply Complex.ext <;> simp [x]
  -- evaluation of `P` at a point and its conjugate through the substitution
  have atPoint : ∀ (u : σ → ℂ) (v : σ ⊕ σ → ℝ),
      (∀ i, u i = (v (Sum.inl i) : ℂ) + Complex.I * v (Sum.inr i)) →
      ∀ P : MvPolynomial (σ ⊕ σ) ℂ, MvPolynomial.eval (Sum.elim u fun i => (starRingEnd ℂ) (u i)) P =
        MvPolynomial.eval (fun j => (v j : ℂ)) (bind₁ complexSubst P) := by
    intro u v hu P
    rw [eval_bind_complexSubst]
    have hfun : (Sum.elim u fun i => (starRingEnd ℂ) (u i)) =
        Sum.elim (fun i => (v (Sum.inl i) : ℂ) + Complex.I * v (Sum.inr i))
          (fun i => (v (Sum.inl i) : ℂ) - Complex.I * v (Sum.inr i)) := by
      funext j
      cases j with
      | inl i => simp [hu i]
      | inr i =>
        simp only [Sum.elim_inr, hu i, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
    rw [hfun]
  refine ⟨w, fun i => ?_, ?_, fun P hP hz => ?_⟩
  · rw [← mem_algC, wsplit]
    exact AlgC.add_mem (ofReal_mem_algC (yalg _))
      (AlgC.mul_mem I_mem_algC (ofReal_mem_algC (yalg _)))
  · intro Q hQ
    have hfun : (Sum.elim (fun i => (w i).re) fun i => (w i).im) = y := by
      funext j
      cases j <;> rfl
    rw [hfun]
    exact ypos Q hQ
  · have hPA : ∀ m, P.coeff m ∈ AlgC := fun m => mem_algC.mpr (hP m)
    have hS := coeff_bind_complexSubst_mem hPA
    rw [atPoint z x zsplit] at hz
    rw [atPoint w y wsplit]
    have re0 : MvPolynomial.eval y (rePart (bind₁ complexSubst P)) = 0 := by
      refine yzero _ (fun m => ?_) ?_
      · rw [coeff_rePart]; exact re_mem_algR (hS m)
      · rw [eval_rePart, hz, Complex.zero_re]
    have im0 : MvPolynomial.eval y (imPart (bind₁ complexSubst P)) = 0 := by
      refine yzero _ (fun m => ?_) ?_
      · rw [coeff_imPart]; exact im_mem_algR (hS m)
      · rw [eval_imPart, hz, Complex.zero_im]
    rw [eval_rePart] at re0
    rw [eval_imPart] at im0
    exact Complex.ext re0 im0

end SymPlGH.Decision.RealTest
