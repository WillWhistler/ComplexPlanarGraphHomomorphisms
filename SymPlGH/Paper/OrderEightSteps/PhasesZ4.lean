module

public import SymPlGH.Paper.OrderEightSteps.Base

/-!
# The core `Z₄` (Lemma 50.29)

For the core `Z₄ = i ^ (a a')` on the labels `a = x₀ + 2 x₁ ∈ ℤ/4` (the colour `σ x` has the label
`x mod 4`), a twin class has one colour (order four) or two (order eight). With the phases
`θ x = M(σ x, o)` and the moments `μ⁽ᵏ⁾(a) = ∑_{x mod 4 = a} θ(x)^k`:

**Lemma 50.29.** If the values of `F₁`, `F₂` and `F₃` are torsion, then `μ⁽¹⁾` is of one of the
kinds (a) zero outside one of the cosets `{0, 2}`, `{1, 3}`, with nonzero values of one absolute
value; (b) nowhere zero, `μ⁽¹⁾(2) = ε μ⁽¹⁾(0)`, `μ⁽¹⁾(3) = ε' μ⁽¹⁾(1)` with signs `ε, ε'`, and
`|μ⁽¹⁾(0)| = |μ⁽¹⁾(1)|`; (c) the order is eight and for some `a` the class `a` is equal, the class
`a + 2` opposite, the classes `a ± 1` skew with `μ⁽¹⁾(a + 1) = ± i μ⁽¹⁾(a - 1)`; and `μ⁽²⁾`, whose
values are real, is zero outside a coset `{a, a + 2}` or vanishes nowhere. The matrix is of group
type unless `μ⁽¹⁾` is of the kind (c), or of the kind (b) with `ε' = -ε`, or `μ⁽²⁾` vanishes
nowhere and the product of its four values is negative.

The proof is the finite check over the phases at the orders four and eight, computed over `ℤ[i]`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEight SymPlGH

/-! ### The statements over `ℂ` -/

section Statements

variable {n : ℕ}

/-- The colour `x` lies in the twin class `a` of `Z₄`: `x mod 4 = a`. -/
def InClassZ4 (a : ZMod 4) (x : Fin n) : Prop := ((x.val % 4 : ℕ) : ZMod 4) = a

instance (a : ZMod 4) (x : Fin n) : Decidable (InClassZ4 a x) := by
  unfold InClassZ4; infer_instance

open scoped Classical in
/-- The moment `μ⁽ᵏ⁾(a) = ∑_{x mod 4 = a} θ(x)^k`. -/
noncomputable def momentZ4 (θ : Fin n → ℂ) (k : ℕ) (a : ZMod 4) : ℂ :=
  ∑ x ∈ Finset.univ.filter (InClassZ4 a), θ x ^ k

/-- The kind (a): zero outside one of the cosets `{r, r + 2}`, nonzero values of one absolute
value. -/
def KindA (μ : ZMod 4 → ℂ) : Prop :=
  (∃ r : ZMod 4, ∀ a, a ≠ r → a ≠ r + 2 → μ a = 0) ∧
    ∀ a a', μ a ≠ 0 → μ a' ≠ 0 → ‖μ a‖ = ‖μ a'‖

/-- The kind (b) with the signs `ε, ε'`. -/
def KindB (μ : ZMod 4 → ℂ) (ε ε' : ℂ) : Prop :=
  (∀ a, μ a ≠ 0) ∧ (ε = 1 ∨ ε = -1) ∧ (ε' = 1 ∨ ε' = -1) ∧ μ 2 = ε * μ 0 ∧ μ 3 = ε' * μ 1 ∧
    ‖μ 0‖ = ‖μ 1‖

/-- The class `a` is equal: its phases are equal. -/
def ClassEqual (θ : Fin n → ℂ) (a : ZMod 4) : Prop :=
  ∀ x y, InClassZ4 a x → InClassZ4 a y → θ y = θ x

/-- The class `a` is opposite: its two phases are opposite. -/
def ClassOpposite (θ : Fin n → ℂ) (a : ZMod 4) : Prop :=
  ∀ x y, InClassZ4 a x → InClassZ4 a y → x ≠ y → θ y = -θ x

/-- The class `a` is skew: its two phases differ by `± i`. -/
def ClassSkew (θ : Fin n → ℂ) (a : ZMod 4) : Prop :=
  ∀ x y, InClassZ4 a x → InClassZ4 a y → x ≠ y → θ y = Complex.I * θ x ∨ θ y = -(Complex.I * θ x)

/-- The kind (c). -/
def KindC (θ : Fin n → ℂ) (μ : ZMod 4 → ℂ) : Prop :=
  n = 8 ∧ ∃ a, ClassEqual θ a ∧ ClassOpposite θ (a + 2) ∧ ClassSkew θ (a + 1) ∧
    ClassSkew θ (a - 1) ∧ (μ (a + 1) = Complex.I * μ (a - 1) ∨ μ (a + 1) = -(Complex.I * μ (a - 1)))

/-- The shape of `μ⁽²⁾`: real values, zero outside a coset `{r, r + 2}` or nowhere zero. -/
def MuTwoShape (μ : ZMod 4 → ℂ) : Prop :=
  (∀ a, (μ a).im = 0) ∧ ((∃ r : ZMod 4, ∀ a, a ≠ r → a ≠ r + 2 → μ a = 0) ∨ ∀ a, μ a ≠ 0)

/-- The three exceptions of the lemma. -/
def ExceptionZ4 (θ : Fin n → ℂ) (μ₁ μ₂ : ZMod 4 → ℂ) : Prop :=
  KindC θ μ₁ ∨ (∃ ε, KindB μ₁ ε (-ε)) ∨ ((∀ a, μ₂ a ≠ 0) ∧ (μ₂ 0 * μ₂ 1 * μ₂ 2 * μ₂ 3).re < 0)

end Statements

/-! ### The statements over `ℤ[i]` -/

section Gauss

variable {n : ℕ}

def iG : GaussianInt := ⟨0, 1⟩

/-- The moment over `ℤ[i]`. -/
def momentG (θ : Fin n → GaussianInt) (k : ℕ) (a : ZMod 4) : GaussianInt :=
  ∑ x, if InClassZ4 a x then θ x ^ k else 0

def KindAG (μ : ZMod 4 → GaussianInt) : Prop :=
  (∃ r : ZMod 4, ∀ a, a ≠ r → a ≠ r + 2 → μ a = 0) ∧
    ∀ a a', μ a ≠ 0 → μ a' ≠ 0 → (μ a).norm = (μ a').norm

instance (μ : ZMod 4 → GaussianInt) : Decidable (KindAG μ) := by
  unfold KindAG; infer_instance

def KindBG (μ : ZMod 4 → GaussianInt) (ε ε' : GaussianInt) : Prop :=
  (∀ a, μ a ≠ 0) ∧ (ε = 1 ∨ ε = -1) ∧ (ε' = 1 ∨ ε' = -1) ∧ μ 2 = ε * μ 0 ∧ μ 3 = ε' * μ 1 ∧
    (μ 0).norm = (μ 1).norm

instance (μ : ZMod 4 → GaussianInt) (ε ε' : GaussianInt) : Decidable (KindBG μ ε ε') := by
  unfold KindBG; infer_instance

def ClassEqualG (θ : Fin n → GaussianInt) (a : ZMod 4) : Prop :=
  ∀ x y, InClassZ4 a x → InClassZ4 a y → θ y = θ x

def ClassOppositeG (θ : Fin n → GaussianInt) (a : ZMod 4) : Prop :=
  ∀ x y, InClassZ4 a x → InClassZ4 a y → x ≠ y → θ y = -θ x

def ClassSkewG (θ : Fin n → GaussianInt) (a : ZMod 4) : Prop :=
  ∀ x y, InClassZ4 a x → InClassZ4 a y → x ≠ y → θ y = iG * θ x ∨ θ y = -(iG * θ x)

def KindCG (θ : Fin n → GaussianInt) (μ : ZMod 4 → GaussianInt) : Prop :=
  n = 8 ∧ ∃ a, ClassEqualG θ a ∧ ClassOppositeG θ (a + 2) ∧ ClassSkewG θ (a + 1) ∧
    ClassSkewG θ (a - 1) ∧ (μ (a + 1) = iG * μ (a - 1) ∨ μ (a + 1) = -(iG * μ (a - 1)))

instance (θ : Fin n → GaussianInt) (μ : ZMod 4 → GaussianInt) : Decidable (KindCG θ μ) := by
  unfold KindCG ClassEqualG ClassOppositeG ClassSkewG; infer_instance

def MuTwoShapeG (μ : ZMod 4 → GaussianInt) : Prop :=
  (∀ a, (μ a).im = 0) ∧ ((∃ r : ZMod 4, ∀ a, a ≠ r → a ≠ r + 2 → μ a = 0) ∨ ∀ a, μ a ≠ 0)

instance (μ : ZMod 4 → GaussianInt) : Decidable (MuTwoShapeG μ) := by
  unfold MuTwoShapeG; infer_instance

def ExceptionZ4G (θ : Fin n → GaussianInt) (μ₁ μ₂ : ZMod 4 → GaussianInt) : Prop :=
  KindCG θ μ₁ ∨ (∃ ε ∈ [(1 : GaussianInt), -1], KindBG μ₁ ε (-ε)) ∨
    ((∀ a, μ₂ a ≠ 0) ∧ (μ₂ 0 * μ₂ 1 * μ₂ 2 * μ₂ 3).re < 0)

instance (θ : Fin n → GaussianInt) (μ₁ μ₂ : ZMod 4 → GaussianInt) : Decidable (ExceptionZ4G θ μ₁ μ₂) := by
  unfold ExceptionZ4G; infer_instance

/-- The conclusion over `ℤ[i]` for the phases `i ^ δ`, with a group test `g`. -/
def ConclusionZ4G (θ : Fin n → GaussianInt) (g : Bool) : Prop :=
  (KindAG (momentG θ 1) ∨
    (∃ ε ∈ [(1 : GaussianInt), -1], ∃ ε' ∈ [(1 : GaussianInt), -1], KindBG (momentG θ 1) ε ε') ∨
    KindCG θ (momentG θ 1)) ∧
  MuTwoShapeG (momentG θ 2) ∧ (ExceptionZ4G θ (momentG θ 1) (momentG θ 2) ∨ g = true)

instance (θ : Fin n → GaussianInt) (g : Bool) : Decidable (ConclusionZ4G θ g) := by
  unfold ConclusionZ4G; infer_instance

end Gauss

/-! ### From `ℤ[i]` to `ℂ` -/

section Bridge

variable {n : ℕ}

theorem coe_iG : ((iG : GaussianInt) : ℂ) = Complex.I := by simp [iG, GaussianInt.toComplex_def']

theorem coe_ne_zero {x : GaussianInt} : (x : ℂ) ≠ 0 ↔ x ≠ 0 := by
  rw [Ne, GaussianInt.toComplex_eq_zero]

theorem coe_eq {x y : GaussianInt} : (x : ℂ) = y ↔ x = y := GaussianInt.toComplex_inj

theorem momentZ4_coe (θ : Fin n → GaussianInt) (k : ℕ) (a : ZMod 4) :
    momentZ4 (fun x => (θ x : ℂ)) k a = (momentG θ k a : ℂ) := by
  classical
  simp only [momentZ4, momentG, Finset.sum_filter, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem kindA_of {μ : ZMod 4 → GaussianInt} (h : KindAG μ) : KindA fun a => (μ a : ℂ) := by
  obtain ⟨⟨r, hr⟩, hn⟩ := h
  refine ⟨⟨r, fun a h1 h2 => by simp [hr a h1 h2]⟩, fun a a' ha ha' => ?_⟩
  exact gauss_norm_eq_iff.1 (hn a a' (coe_ne_zero.1 ha) (coe_ne_zero.1 ha'))

theorem sign_of {ε : GaussianInt} (h : ε = 1 ∨ ε = -1) : (ε : ℂ) = 1 ∨ (ε : ℂ) = -1 := by
  rcases h with rfl | rfl <;> simp

theorem kindB_of {μ : ZMod 4 → GaussianInt} {ε ε' : GaussianInt} (h : KindBG μ ε ε') :
    KindB (fun a => (μ a : ℂ)) ε ε' := by
  obtain ⟨h0, he, he', h2, h3, hn⟩ := h
  exact ⟨fun a => coe_ne_zero.2 (h0 a), sign_of he, sign_of he', by simp [h2], by simp [h3],
    gauss_norm_eq_iff.1 hn⟩

theorem kindC_of {θ : Fin n → GaussianInt} {μ : ZMod 4 → GaussianInt} (h : KindCG θ μ) :
    KindC (fun x => (θ x : ℂ)) fun a => (μ a : ℂ) := by
  obtain ⟨h8, a, he, ho, hs1, hs2, hm⟩ := h
  refine ⟨h8, a, fun x y hx hy => by simp [he x y hx hy], fun x y hx hy hxy => by
    simp [ho x y hx hy hxy], fun x y hx hy hxy => ?_, fun x y hx hy hxy => ?_, ?_⟩
  · rcases hs1 x y hx hy hxy with e | e <;> simp [e, coe_iG]
  · rcases hs2 x y hx hy hxy with e | e <;> simp [e, coe_iG]
  · rcases hm with e | e <;> simp [e, coe_iG]

theorem muTwoShape_of {μ : ZMod 4 → GaussianInt} (h : MuTwoShapeG μ) :
    MuTwoShape fun a => (μ a : ℂ) := by
  obtain ⟨him, ⟨r, hr⟩ | h0⟩ := h
  · exact ⟨fun a => by rw [← GaussianInt.intCast_im, him a]; simp,
      Or.inl ⟨r, fun a h1 h2 => by simp [hr a h1 h2]⟩⟩
  · exact ⟨fun a => by rw [← GaussianInt.intCast_im, him a]; simp,
      Or.inr fun a => coe_ne_zero.2 (h0 a)⟩

theorem exception_of {θ : Fin n → GaussianInt} {μ₁ μ₂ : ZMod 4 → GaussianInt}
    (h : ExceptionZ4G θ μ₁ μ₂) :
    ExceptionZ4 (fun x => (θ x : ℂ)) (fun a => (μ₁ a : ℂ)) fun a => (μ₂ a : ℂ) := by
  rcases h with h | ⟨ε, -, h⟩ | ⟨h0, hneg⟩
  · exact Or.inl (kindC_of h)
  · exact Or.inr (Or.inl ⟨ε, by simpa using kindB_of h⟩)
  · refine Or.inr (Or.inr ⟨fun a => coe_ne_zero.2 (h0 a), ?_⟩)
    simp only [← map_mul]
    rw [← GaussianInt.intCast_re]
    exact_mod_cast hneg

end Bridge

/-! ### The checks -/

/-- The property checked at `δ = s + 2 t` over the core `Z₄` at order `n`. -/
def propZ4 (n : ℕ) [NeZero n] (s t : Fin n → ZMod 2) : Bool :=
  decide (ConclusionZ4G (fun x => gpow (deltaOf s t x))
    (gtST (n := n) (· + ·) (- ·) (classCode 4 n) s t))


/-- The check over the core Z₄ at order 4, with the tests F₃, F₁ and F₂. -/
theorem checkZ4_4 : phaseCheck (n := 4) (coreN 1 2 0 0 0 0 4) true (propZ4 4) = true := by
  decide +kernel

theorem checkZ4_8_00 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_01 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_02 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_03 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_04 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_05 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_06 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_07 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_08 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_09 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_10 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_11 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_12 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_13 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_14 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_15 : (allVec 3 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (v))))))) = true := by
  decide +kernel

theorem checkZ4_8_half : (allVec 7 fun v => phaseBody (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) (Fin.cons 1 v)) = true := by
  decide +kernel

/-- The check over the core Z₄ at order 8, with the tests F₃, F₁ and F₂. -/
theorem checkZ4_8 : phaseCheck (n := 8) (coreN 1 2 0 0 0 0 4) true (propZ4 8) = true :=
  allVec_cons (allVec_cons (allVec_cons (allVec_cons (allVec_cons checkZ4_8_00 checkZ4_8_01) (allVec_cons checkZ4_8_02 checkZ4_8_03)) (allVec_cons (allVec_cons checkZ4_8_04 checkZ4_8_05) (allVec_cons checkZ4_8_06 checkZ4_8_07))) (allVec_cons (allVec_cons (allVec_cons checkZ4_8_08 checkZ4_8_09) (allVec_cons checkZ4_8_10 checkZ4_8_11)) (allVec_cons (allVec_cons checkZ4_8_12 checkZ4_8_13) (allVec_cons checkZ4_8_14 checkZ4_8_15)))) checkZ4_8_half


/-! ### The lemma -/

section Lemma

variable {C : Type} [Fintype C]

theorem phasesZ4_of {M : Matrix C C ℂ} {o : C} (hM : IsQuaternaryTwinnedHadamard M)
    (h00 : M o o = 1) {n : ℕ} [NeZero n] (σ : Fin n ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [1, 2, 0, 0, 0, 0] 4 n))
    (hKn : coreKx [1, 2, 0, 0, 0, 0] 4 n = castK (coreN 1 2 0 0 0 0 4))
    (hc : phaseCheck (coreN 1 2 0 0 0 0 4) true (propZ4 n) = true)
    (hgt : ∀ s t, gtST (n := n) (· + ·) (- ·) (classCode 4 n) s t = true →
      IsOfGroupType (ofExponents (dkdExponent (coreKx [1, 2, 0, 0, 0, 0] 4 n) (deltaOf s t))))
    (h1 : HasTorsionRatios (pendantValue M)) (h2 : HasTorsionRatios (pendantLoopValue M))
    (h3 : HasTorsionRatios (pathValue M)) :
    (KindA (momentZ4 (fun x => M (σ x) o) 1) ∨
      (∃ ε ε', KindB (momentZ4 (fun x => M (σ x) o) 1) ε ε') ∨
      KindC (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)) ∧
    MuTwoShape (momentZ4 (fun x => M (σ x) o) 2) ∧
    (¬ ExceptionZ4 (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)
      (momentZ4 (fun x => M (σ x) o) 2) → IsOfGroupType M) := by
  obtain ⟨s, t, hθ, hsub, hP⟩ := labelled_check (Kx := coreKx [1, 2, 0, 0, 0, 0] 4 n) hM h00 hσ hKn
    hK hc h3 h1 (fun _ => h2)
  have hθ' : (fun x => M (σ x) o) = fun x => ((gpow (deltaOf s t x) : GaussianInt) : ℂ) := by
    funext x; rw [hθ x, cpow_eq_gpow]
  simp only [propZ4, decide_eq_true_eq] at hP
  obtain ⟨hkind, hmu, hexc⟩ := hP
  rw [hθ']
  simp only [fun k => funext (momentZ4_coe (fun x => gpow (deltaOf s t x)) k)]
  refine ⟨?_, muTwoShape_of hmu, fun hne => ?_⟩
  · rcases hkind with h | ⟨ε, -, ε', -, h⟩ | h
    · exact Or.inl (kindA_of h)
    · exact Or.inr (Or.inl ⟨ε, ε', kindB_of h⟩)
    · exact Or.inr (Or.inr (kindC_of h))
  · rcases hexc with h | h
    · exact absurd (exception_of h) hne
    · have := (equivalentHere_submatrix M σ).isOfGroupType
      rw [hsub] at this
      exact this (hgt s t h)

end Lemma

theorem phasesZ4_4 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 4 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [1, 2, 0, 0, 0, 0] 4 4))
    (h1 : HasTorsionRatios (pendantValue M)) (h2 : HasTorsionRatios (pendantLoopValue M))
    (h3 : HasTorsionRatios (pathValue M)) :
    (KindA (momentZ4 (fun x => M (σ x) o) 1) ∨
      (∃ ε ε', KindB (momentZ4 (fun x => M (σ x) o) 1) ε ε') ∨
      KindC (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)) ∧
    MuTwoShape (momentZ4 (fun x => M (σ x) o) 2) ∧
    (¬ ExceptionZ4 (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)
      (momentZ4 (fun x => M (σ x) o) 2) → IsOfGroupType M) :=
  phasesZ4_of hM h00 σ hσ hK (by funext x y; revert x y; decide +kernel) checkZ4_4
    (gtST_sound eZ4 (by decide +kernel) (by decide +kernel) (classCode 4 4) (by decide +kernel) formZ4
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨1, 0⟩)
      (by decide) (by decide +kernel)) h1 h2 h3

theorem phasesZ4_8 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 8 ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [1, 2, 0, 0, 0, 0] 4 8))
    (h1 : HasTorsionRatios (pendantValue M)) (h2 : HasTorsionRatios (pendantLoopValue M))
    (h3 : HasTorsionRatios (pathValue M)) :
    (KindA (momentZ4 (fun x => M (σ x) o) 1) ∨
      (∃ ε ε', KindB (momentZ4 (fun x => M (σ x) o) 1) ε ε') ∨
      KindC (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)) ∧
    MuTwoShape (momentZ4 (fun x => M (σ x) o) 2) ∧
    (¬ ExceptionZ4 (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)
      (momentZ4 (fun x => M (σ x) o) 2) → IsOfGroupType M) :=
  phasesZ4_of hM h00 σ hσ hK (by funext x y; revert x y; decide +kernel) checkZ4_8
    (gtST_sound eZ4 (by decide +kernel) (by decide +kernel) (classCode 4 8) (by decide +kernel) formZ4
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (c := ⟨2, 0⟩)
      (by decide) (by decide +kernel)) h1 h2 h3

/-- **The core `Z₄`** (Lemma 50.29). Let `M` be a matrix of the lemma (`M(o, o) = 1`, order
`n ≤ 8`) with the core `Z₄`, its colours labelled by `σ` as in Theorem 50.23, with the phases
`θ x = M(σ x, o)` and the moments `μ⁽ᵏ⁾ = momentZ4 θ k`. If its values of `F₁`, `F₂` and `F₃` are
torsion, then `μ⁽¹⁾` is of the kind (a), (b) or (c), `μ⁽²⁾` has real values and is zero outside a
coset `{a, a + 2}` or vanishes nowhere, and `M` is of group type unless `μ⁽¹⁾` is of the kind (c),
or of the kind (b) with `ε' = -ε`, or `μ⁽²⁾` vanishes nowhere with a negative product of its four
values. -/
theorem phases_Z4 {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) {n : ℕ} [NeZero n] (hn : n ≤ 8)
    (hmn : 4 ∣ n) (σ : Fin n ≃ C) (hσ : σ 0 = o)
    (hK : IsLabelledCore M o σ (canonicalCore [1, 2, 0, 0, 0, 0] 4 n))
    (h1 : HasTorsionRatios (pendantValue M)) (h2 : HasTorsionRatios (pendantLoopValue M))
    (h3 : HasTorsionRatios (pathValue M)) :
    (KindA (momentZ4 (fun x => M (σ x) o) 1) ∨
      (∃ ε ε', KindB (momentZ4 (fun x => M (σ x) o) 1) ε ε') ∨
      KindC (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)) ∧
    MuTwoShape (momentZ4 (fun x => M (σ x) o) 2) ∧
    (¬ ExceptionZ4 (fun x => M (σ x) o) (momentZ4 (fun x => M (σ x) o) 1)
      (momentZ4 (fun x => M (σ x) o) 2) → IsOfGroupType M) := by
  have hn0 : 0 < n := NeZero.pos n
  interval_cases n
  all_goals first
    | exact absurd hmn (by decide)
    | exact phasesZ4_4 hM h00 σ hσ hK h1 h2 h3
    | exact phasesZ4_8 hM h00 σ hσ hK h1 h2 h3

end SymPlGH.Paper.OrderEightSteps
