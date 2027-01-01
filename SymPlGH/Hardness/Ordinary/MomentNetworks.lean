module

public import SymPlGH.Hardness.Ordinary.MomentAlgebraic
public import SymPlGH.Hardness.Ordinary.MomentSteps

/-!
# The networks of 3.10 evaluated in chart labels

See Section 37. The tensors `fourStar` and `thetaValue` of
`MomentChart` are the values of the plane networks of the text, written as
finite sums over chart labels with the gauged core `γ_u γ_v S(u, v)` on the
edges:

* `Moments.fourNetwork_eq` (Lemma 37.5, the four roots and fusion): four roots
  carrying the reader `f_k` and its conjugate alternately, each joined to a
  common centre `z` by the edge and its conjugate, the matching edges
  `12, 34` when the moment is even, the common copied tag `k`, the roots
  compressed by `J_E^*` (normalization `h^{-1/2}` each) and the centre summed
  over all its labels with weight one (a neutral junction). Its value is
  `h³ s 2^e` times `fourStar`. The hidden sums at the roots force the outer
  label of the centre to be `inv_i k`, the centre's residual and hidden
  phases cancel in conjugate pairs and its active sum gives
  `2^e [x₁ + x₂ + x₃ + x₄ = 0]`.
* `Moments.thetaNetwork_eq` (Lemma 37.4, the theta graph): the two band discs
  `D_b = s^{-1/2} I_s ⊗ m^{-1} d_b d_b^* ⊗ P_k` (`P_k = v_k v_k^*`,
  `v_k = U_i(·, k)/√h`) on the outer paths and the selected pump on the
  middle path give `Tr[X (D_α ∘ conj D_β)] = scale · m^{-2} · thetaValue`.
* `Moments.unaryNetwork_eq` (Lemma 37.3): the reader and its conjugate at one
  vertex with equated tags, compressed by `J_E^*`, give `√h |d_b|²`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The gauged core `γ_u γ_v S(u, v)`, the value of one edge. -/
def gcore (u v : Fin L.order) : ℂ := C.gauge u * C.gauge v * L.core u v

/-- The label of a chart colour is its tuple of coordinates. -/
theorem label_colour (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h) :
    C.label (colour C i p x a) = (i, p, x, a) := by
  simp [colour]

/-- The separated chart at chart labels. -/
theorem gcore_colour (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h)
    (l : Fin C.h) (r : Fin C.s) (y : Cube C.e) (b : Fin C.h) :
    gcore C (colour C i p x a) (colour C l r y b) =
      C.A i l p r * C.α i l x * C.α l i y * sgn (permPairing (C.perm i l) x y) *
        C.U i a l * C.U l b i := by
  have h := C.separated (colour C i p x a) (colour C l r y b)
  simp only [label_colour] at h
  exact h

/-! ### Character sums of the outer groups -/

/-- The columns of each character table are orthogonal with squared norm `h`. -/
theorem U_col_orth (i k g : Fin C.h) :
    ∑ a, conj (C.U i a k) * C.U i a g = if k = g then (C.h : ℂ) else 0 := by
  have hU := C.U_orth i
  have hh := h_ne_zero C
  have h1 : ((C.h : ℂ)⁻¹ • C.U i) * (C.U i).conjTranspose = 1 := by
    rw [Matrix.smul_mul, hU, smul_smul, inv_mul_cancel₀ hh, one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.mul_smul] at h2
  have h3 : (C.U i).conjTranspose * C.U i = (C.h : ℂ) • (1 : Matrix (Fin C.h) (Fin C.h) ℂ) := by
    have := congrArg (fun M => (C.h : ℂ) • M) h2
    simp only [smul_smul, mul_inv_cancel₀ hh, one_smul] at this
    exact this
  have h4 := congrFun (congrFun h3 k) g
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at h4
  simpa only [Complex.star_def] using h4

/-- A column sum of the character table is `h` at the base column and zero elsewhere. -/
theorem sum_U (i g : Fin C.h) : ∑ a, C.U i a g = if g = i then (C.h : ℂ) else 0 := by
  have h := U_col_orth C i i g
  simp only [C.U_one, map_one, one_mul] at h
  rw [h]
  by_cases hg : g = i
  · simp [hg]
  · simp [hg, Ne.symm hg]

/-- The sum over rows of a product of two character entries is `h` when the product of the columns
    is the base and zero otherwise. -/
theorem sum_U_mul (i k l : Fin C.h) :
    ∑ a, C.U i a k * C.U i a l = if C.mul i k l = i then (C.h : ℂ) else 0 := by
  simp_rw [← C.U_mul]
  exact sum_U C i _

/-- A product of outer classes is the base exactly when the second is the outer inverse of the
    first. -/
theorem mul_eq_iff_outerInv (i k l : Fin C.h) : C.mul i k l = i ↔ l = outerInv C i k := by
  constructor
  · intro h
    have hl' := mul_outerInv C i k
    calc l = C.mul i l i := (C.mul_one i l).symm
      _ = C.mul i l (C.mul i k (outerInv C i k)) := by rw [hl']
      _ = C.mul i (C.mul i l k) (outerInv C i k) := (C.mul_assoc i l k _).symm
      _ = C.mul i (C.mul i k l) (outerInv C i k) := by rw [C.mul_comm i l k]
      _ = C.mul i i (outerInv C i k) := by rw [h]
      _ = C.mul i (outerInv C i k) i := C.mul_comm i i _
      _ = outerInv C i k := C.mul_one i _
  · rintro rfl
    exact mul_outerInv C i k

/-- Every entry of a character table has unit modulus. -/
theorem U_normSq (i a k : Fin C.h) : conj (C.U i a k) * C.U i a k = 1 := by
  obtain ⟨m, hm, hz⟩ := u_torsion C i a k
  have hn := Complex.norm_eq_one_of_pow_eq_one hz hm.ne'
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
  simp

/-- Every entry of the residual factor has unit modulus. -/
theorem a_normSq (i j : Fin C.h) (p r : Fin C.s) : conj (C.A i j p r) * C.A i j p r = 1 :=
  C.A_unimodular i j p r

/-! ### Signs -/

/-- The sign of a sum of bits is the product of the signs. -/
theorem sgn_sum' {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sgn_add, ih]

/-- Bit signs are real. -/
theorem conj_sgn (b : ZMod 2) : conj (sgn b) = sgn b := by
  rcases zmod2_cases b with rfl | rfl
  · simp [sgn_zero]
  · simp [sgn_one]

/-- The two sign maps on bits agree. -/
theorem sgn_eq_bitSign (b : ZMod 2) : sgn b = bitSign b := by
  rcases zmod2_cases b with rfl | rfl
  · rw [sgn_zero, bitSign_zero]
  · rw [sgn_one, bitSign_one]

/-- The permuted pairing is additive in its first argument. -/
theorem permPairing_add_left {e : ℕ} (π : Equiv.Perm (Fin e)) (w w' y : Cube e) :
    permPairing π (w + w') y = permPairing π w y + permPairing π w' y := by
  simp only [permPairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Summing the signs of the permuted pairing with `w` gives `2 ^ e` at `w = 0` and zero otherwise. -/
theorem sum_sgn_permPairing {e : ℕ} (π : Equiv.Perm (Fin e)) (w : Cube e) :
    ∑ y, sgn (permPairing π w y) = if w = 0 then (2 : ℂ) ^ e else 0 := by
  have h : ∀ y, sgn (permPairing π w y) = walsh (fun d => w (π.symm d)) y := by
    intro y
    rw [sgn_eq_bitSign]
    unfold walsh permPairing
    congr 1
    rw [← Equiv.sum_comp π (fun d => w (π.symm d) * y d)]
    simp
  simp only [h, sum_walsh]
  have : (fun d => w (π.symm d)) = 0 ↔ w = 0 := by
    constructor
    · intro hw; funext c; have := congrFun hw (π c); simpa using this
    · rintro rfl; rfl
  simp only [this]

/-- `i^{|x|} i^{|y|} (-1)^{x·y} = i^{|x + y|}`: the edge between two colours
on one base. -/
theorem ipow_hamming_pair {e : ℕ} (x y : Cube e) :
    Complex.I ^ hamming x * Complex.I ^ hamming y * sgn (permPairing 1 x y) = matchPhase x y := by
  have hI : ∀ z : Cube e, Complex.I ^ hamming z = ∏ c, (if z c ≠ 0 then Complex.I else 1) := by
    intro z
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hamming]
  have hs : sgn (permPairing 1 x y) = ∏ c, sgn (x c * y c) := by
    rw [← sgn_sum']; rfl
  rw [matchPhase, hI, hI, hI, hs, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  simp only [Pi.add_apply]
  rcases zmod2_cases (x c) with h1 | h1 <;> rcases zmod2_cases (y c) with h2 | h2 <;>
    simp [h1, h2, sgn_zero, sgn_one, show (1 + 1 : ZMod 2) = 0 from rfl, Complex.I_mul_I]

/-- An edge between two colours on one base `(i, p)` is the matching factor. -/
theorem gcore_same (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h) (y : Cube C.e)
    (b : Fin C.h) : gcore C (colour C i p x a) (colour C i p y b) = matchPhase x y := by
  rw [gcore_colour, C.A_diag, C.α_diag, C.α_diag, C.perm_diag, C.U_one, C.U_one, one_mul,
    mul_one, mul_one]
  exact ipow_hamming_pair x y

/-! ### The four-root network -/

/-- A root of the four-star: the reader `f_k` at a colour of base `(i, p)`
times its edge to the centre `z`. -/
def rootTerm (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Cube C.e) (a : Fin C.h)
    (z : Fin L.order) : ℂ :=
  reader C n i p k x * C.U i a k * gcore C (colour C i p x a) z

/-- **The four-root network** of Lemma 37.5 in chart labels. -/
def fourNetwork (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Fin 4 → Cube C.e) : ℂ :=
  ((C.h : ℂ) ^ 2)⁻¹ * ∑ z, ∑ a₀, ∑ a₁, ∑ a₂, ∑ a₃,
    rootTerm C n i p k (x 0) a₀ z * conj (rootTerm C n i p k (x 1) a₁ z) *
      rootTerm C n i p k (x 2) a₂ z * conj (rootTerm C n i p k (x 3) a₃ z) *
      (gcore C (colour C i p (x 0) a₀) (colour C i p (x 1) a₁) *
        gcore C (colour C i p (x 2) a₂) (colour C i p (x 3) a₃)) ^ (1 - n % 2)

/-- The root summed over its hidden label. -/
def rootSum (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Cube C.e) (z : Fin L.order) : ℂ :=
  ∑ a, rootTerm C n i p k x a z

/-- The root sum at a chart colour with outer class `l` is `h` times the indicator that `l` is the
    outer inverse of `k` at `i`, times the reader, times the product of the residual factor, the
    two endpoint phases, the pairing sign and a character-table entry. -/
theorem rootSum_colour (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Cube C.e)
    (l : Fin C.h) (r : Fin C.s) (y : Cube C.e) (b : Fin C.h) :
    rootSum C n i p k x (colour C l r y b) =
      (if l = outerInv C i k then (C.h : ℂ) else 0) * reader C n i p k x *
        (C.A i l p r * C.α i l x * C.α l i y * sgn (permPairing (C.perm i l) x y) * C.U l b i) := by
  have e : ∀ a, rootTerm C n i p k x a (colour C l r y b) =
      (C.U i a k * C.U i a l) * (reader C n i p k x *
        (C.A i l p r * C.α i l x * C.α l i y * sgn (permPairing (C.perm i l) x y) * C.U l b i)) := by
    intro a; rw [rootTerm, gcore_colour]; ring
  have hif : (if C.mul i k l = i then (C.h : ℂ) else 0) =
      if l = outerInv C i k then (C.h : ℂ) else 0 := by
    simp only [mul_eq_iff_outerInv]
  rw [rootSum, Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_mul, sum_U_mul, hif]
  ring

/-- A fourfold sum of a product of four functions is the product of their sums. -/
theorem four_sum {ι : Type} [Fintype ι] (f₀ f₁ f₂ f₃ : ι → ℂ) :
    ∑ a₀, ∑ a₁, ∑ a₂, ∑ a₃, f₀ a₀ * f₁ a₁ * f₂ a₂ * f₃ a₃ =
      (∑ a, f₀ a) * (∑ a, f₁ a) * (∑ a, f₂ a) * (∑ a, f₃ a) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- A sum over colours splits as a sum over the four chart coordinates. -/
theorem sum_label (F : Fin L.order → ℂ) :
    ∑ z, F z = ∑ l : Fin C.h, ∑ r : Fin C.s, ∑ y : Cube C.e, ∑ b : Fin C.h, F (colour C l r y b) := by
  rw [← Equiv.sum_comp C.label.symm F]
  simp only [Fintype.sum_prod_type]
  rfl

/-- **Lemma 37.5**: the four-root network is `h³ s 2^e` times the four-root
tensor. -/
theorem fourNetwork_eq (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Fin 4 → Cube C.e) :
    fourNetwork C n i p k x =
      ((C.h : ℂ) ^ 3 * C.s * 2 ^ C.e) * fourStar C n (i, p, k) x := by
  set M := (matchPhase (x 0) (x 1) * matchPhase (x 2) (x 3)) ^ (1 - n % 2) with hM
  have h1 : fourNetwork C n i p k x = ((C.h : ℂ) ^ 2)⁻¹ * M * ∑ z,
      rootSum C n i p k (x 0) z * conj (rootSum C n i p k (x 1) z) *
        rootSum C n i p k (x 2) z * conj (rootSum C n i p k (x 3) z) := by
    have key : ∀ z, (∑ a₀, ∑ a₁, ∑ a₂, ∑ a₃,
        rootTerm C n i p k (x 0) a₀ z * conj (rootTerm C n i p k (x 1) a₁ z) *
          rootTerm C n i p k (x 2) a₂ z * conj (rootTerm C n i p k (x 3) a₃ z) * M) =
        M * (rootSum C n i p k (x 0) z * conj (rootSum C n i p k (x 1) z) *
          rootSum C n i p k (x 2) z * conj (rootSum C n i p k (x 3) z)) := by
      intro z
      simp only [rootSum, map_sum]
      rw [← four_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₃ _ => ?_
      ring
    unfold fourNetwork
    simp only [gcore_same]
    rw [Finset.sum_congr rfl fun z _ => key z, ← Finset.mul_sum]
    ring
  set δ := rootCoeff C n (i, p, k)
  have hδ : ∀ z, δ z = reader C n i p k z * C.α i (outerInv C i k) z := fun z => rfl
  -- the summand at a centre label
  have h2 : ∀ (l : Fin C.h) (r : Fin C.s) (y : Cube C.e) (b : Fin C.h),
      rootSum C n i p k (x 0) (colour C l r y b) * conj (rootSum C n i p k (x 1) (colour C l r y b)) *
        rootSum C n i p k (x 2) (colour C l r y b) *
          conj (rootSum C n i p k (x 3) (colour C l r y b)) =
      if l = (outerInv C i k) then (C.h : ℂ) ^ 4 * (δ (x 0) * conj (δ (x 1)) * δ (x 2) * conj (δ (x 3))) *
        sgn (permPairing (C.perm i (outerInv C i k)) (x 0 + x 1 + x 2 + x 3) y) else 0 := by
    intro l r y b
    simp only [rootSum_colour]
    by_cases hl : l = (outerInv C i k)
    · rw [hl]
      simp only [↓reduceIte, map_mul, map_natCast, conj_sgn, hδ, permPairing_add_left, sgn_add]
      have hA := a_normSq C i (outerInv C i k) p r
      have hα : conj (C.α (outerInv C i k) i y) * C.α (outerInv C i k) i y = 1 := C.α_unimodular (outerInv C i k) i y
      have hU := U_normSq C (outerInv C i k) b i
      linear_combination (C.h : ℂ) ^ 4 * (reader C n i p k (x 0) * C.α i (outerInv C i k) (x 0)) *
          (conj (reader C n i p k (x 1)) * conj (C.α i (outerInv C i k) (x 1))) *
          (reader C n i p k (x 2) * C.α i (outerInv C i k) (x 2)) *
          (conj (reader C n i p k (x 3)) * conj (C.α i (outerInv C i k) (x 3))) *
          sgn (permPairing (C.perm i (outerInv C i k)) (x 0) y) * sgn (permPairing (C.perm i (outerInv C i k)) (x 1) y) *
          sgn (permPairing (C.perm i (outerInv C i k)) (x 2) y) * sgn (permPairing (C.perm i (outerInv C i k)) (x 3) y) *
          ((conj (C.A i (outerInv C i k) p r) * C.A i (outerInv C i k) p r + 1) * (conj (C.α (outerInv C i k) i y) * C.α (outerInv C i k) i y) ^ 2 *
              (conj (C.U (outerInv C i k) b i) * C.U (outerInv C i k) b i) ^ 2 * hA +
            (conj (C.α (outerInv C i k) i y) * C.α (outerInv C i k) i y + 1) * (conj (C.U (outerInv C i k) b i) * C.U (outerInv C i k) b i) ^ 2 * hα +
            (conj (C.U (outerInv C i k) b i) * C.U (outerInv C i k) b i + 1) * hU)
    · simp [hl]
  rw [h1, sum_label C]
  simp only [h2]
  rw [Finset.sum_eq_single (outerInv C i k) (fun l _ hl => by simp [hl]) (by simp)]
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, sum_sgn_permPairing]
  unfold fourStar
  rw [← hM]
  split_ifs with hw
  · have hh := h_ne_zero C
    simp only [δ]
    unfold rootCoeff cab
    field_simp
  · simp

/-! ### The theta graph -/

/-- The selected pump at chart labels. -/
theorem pump_colour (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (y : Cube C.e) (b : Fin C.h) :
    (X (colour C i p x a) (colour C i' p' y b) : ℂ) =
      (C.scale : ℂ) * if i = i' ∧ p = p' then (ising (C.ρ i) x y : ℂ) else 0 := by
  rw [C.pump_form, label_colour, label_colour]
  simp only
  split_ifs <;> simp [ising]

/-- **The band disc** of a cable `b = (i, p, k)` (Lemma 37.4):
`s^{-1/2} I_s ⊗ m^{-1} d_b d_b^* ⊗ P_k` in the sector of `i`, with
`P_k = v_k v_k^*`, `v_k = U_i(·, k)/√h`. -/
def bandDisc (n : ℕ) (β : Cable C) (u v : Fin L.order) : ℂ :=
  if (C.label u).1 = β.1 ∧ (C.label v).1 = β.1 ∧ (C.label u).2.1 = (C.label v).2.1 then
    ((Real.sqrt C.s : ℂ))⁻¹ * ((2 : ℂ) ^ C.e)⁻¹ *
      (cab C n β (C.label u).2.2.1 * conj (cab C n β (C.label v).2.2.1)) *
      (C.U β.1 (C.label u).2.2.2 β.2.2 * conj (C.U β.1 (C.label v).2.2.2 β.2.2) / C.h)
  else 0

/-- **The theta graph** (Lemma 37.4): `Tr[X (D_α ∘ conj D_β)]`. -/
def thetaNetwork (n : ℕ) (α β : Cable C) : ℂ :=
  ∑ u, ∑ v, (X u v : ℂ) * (bandDisc C n α v u * conj (bandDisc C n β v u))

/-- `(√s)⁻¹ (√s)⁻¹ s = 1`. -/
theorem sqrt_s_sq : ((Real.sqrt C.s : ℂ))⁻¹ * ((Real.sqrt C.s : ℂ))⁻¹ * C.s = 1 := by
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  have h1 : ((Real.sqrt C.s : ℝ) : ℂ) * (Real.sqrt C.s : ℂ) = C.s := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]; simp
  have h2 : ((Real.sqrt C.s : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
  rw [← h1]; field_simp

/-- A fourfold sum of a binary times two unaries factors. -/
theorem sum4_factor {ι κ : Type} [Fintype ι] [Fintype κ] (G : ι → ι → ℂ) (H K : κ → ℂ) :
    ∑ x, ∑ a, ∑ y, ∑ b, G x y * (H a * K b) =
      (∑ x, ∑ y, G x y) * ((∑ a, H a) * (∑ b, K b)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

/-- A fourfold sum of a constant times a binary times two unaries factors. -/
theorem sum4_factor' {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℂ) (G : ι → ι → ℂ) (H K : κ → ℂ) :
    ∑ x, ∑ a, ∑ y, ∑ b, c * G x y * (H a * K b) =
      c * ((∑ x, ∑ y, G x y) * ((∑ a, H a) * (∑ b, K b))) := by
  rw [← sum4_factor G H K, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Lemma 37.4**: the theta graph is `scale · m^{-2}` times the theta value. -/
theorem thetaNetwork_eq (n : ℕ) (α β : Cable C) :
    thetaNetwork C n α β = (C.scale : ℂ) * (((2 : ℂ) ^ C.e)⁻¹) ^ 2 * thetaValue C n α β := by
  obtain ⟨iα, pα, kα⟩ := α
  obtain ⟨iβ, pβ, kβ⟩ := β
  unfold thetaNetwork
  simp only [sum_label C, pump_colour, bandDisc, label_colour]
  by_cases hab : iα = iβ
  swap
  · have hz : ∀ (i i' : Fin C.h) (p p' : Fin C.s) (A B : ℂ),
        (if i' = iα ∧ i = iα ∧ p' = p then A else 0) *
          conj (if i' = iβ ∧ i = iβ ∧ p' = p then B else 0) = 0 := by
      intro i i' p p' A B
      split_ifs with h1 h2
      · exact absurd (h1.2.1.symm.trans h2.2.1) hab
      · simp
      · simp
      · simp
    simp only [hz, mul_zero, Finset.sum_const_zero, thetaValue, hab, false_and, ite_false]
  subst hab
  rw [Finset.sum_eq_single iα (fun i _ hi => by simp [hi]) (by simp)]
  have inner : ∀ (p : Fin C.s) (x : Cube C.e) (a : Fin C.h),
      (∑ i', ∑ p', ∑ y, ∑ b,
        ((C.scale : ℂ) * if iα = i' ∧ p = p' then (ising (C.ρ iα) x y : ℂ) else 0) *
          ((if i' = iα ∧ iα = iα ∧ p' = p then
              ((Real.sqrt C.s : ℂ))⁻¹ * ((2 : ℂ) ^ C.e)⁻¹ * (cab C n (iα, pα, kα) y *
                conj (cab C n (iα, pα, kα) x)) *
                (C.U iα b kα * conj (C.U iα a kα) / C.h) else 0) *
            conj (if i' = iα ∧ iα = iα ∧ p' = p then
              ((Real.sqrt C.s : ℂ))⁻¹ * ((2 : ℂ) ^ C.e)⁻¹ * (cab C n (iα, pβ, kβ) y *
                conj (cab C n (iα, pβ, kβ) x)) *
                (C.U iα b kβ * conj (C.U iα a kβ) / C.h) else 0))) =
      ∑ y, ∑ b, (C.scale : ℂ) * (ising (C.ρ iα) x y : ℂ) *
        ((((Real.sqrt C.s : ℂ))⁻¹ * ((2 : ℂ) ^ C.e)⁻¹ * (cab C n (iα, pα, kα) y *
                conj (cab C n (iα, pα, kα) x)) *
                (C.U iα b kα * conj (C.U iα a kα) / C.h)) *
          conj (((Real.sqrt C.s : ℂ))⁻¹ * ((2 : ℂ) ^ C.e)⁻¹ * (cab C n (iα, pβ, kβ) y *
                conj (cab C n (iα, pβ, kβ) x)) *
                (C.U iα b kβ * conj (C.U iα a kβ) / C.h))) := by
    intro p x a
    rw [Finset.sum_eq_single iα (fun i _ hi => by simp [Ne.symm hi, hi]) (by simp)]
    rw [Finset.sum_eq_single p (fun p' _ hp => by simp [Ne.symm hp, hp]) (by simp)]
    simp
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => inner p x a]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set c : ℂ := ((Real.sqrt C.s : ℂ))⁻¹ * ((2 : ℂ) ^ C.e)⁻¹ with hc
  have hcc : conj c = c := by
    simp only [hc, map_mul, map_inv₀, Complex.conj_ofReal, map_pow, map_ofNat]
  set u : Cube C.e → ℂ := fun z => cab C n (iα, pα, kα) z * conj (cab C n (iα, pβ, kβ) z)
  have hF : ∀ x a y b, (C.scale : ℂ) * (ising (C.ρ iα) x y : ℂ) *
        ((c * (cab C n (iα, pα, kα) y * conj (cab C n (iα, pα, kα) x)) *
            (C.U iα b kα * conj (C.U iα a kα) / C.h)) *
          conj (c * (cab C n (iα, pβ, kβ) y * conj (cab C n (iα, pβ, kβ) x)) *
            (C.U iα b kβ * conj (C.U iα a kβ) / C.h))) =
      ((C.scale : ℂ) * c ^ 2 / (C.h : ℂ) ^ 2) * (conj (u x) * (ising (C.ρ iα) x y : ℂ) * u y) *
        ((conj (C.U iα a kα) * C.U iα a kβ) * (C.U iα b kα * conj (C.U iα b kβ))) := by
    intro x a y b
    simp only [u, map_mul, map_div₀, map_natCast, Complex.conj_conj, hcc]
    ring
  simp only [hF]
  have key := sum4_factor' ((C.scale : ℂ) * c ^ 2 / (C.h : ℂ) ^ 2)
    (fun x y => conj (u x) * (ising (C.ρ iα) x y : ℂ) * u y)
    (fun a => conj (C.U iα a kα) * C.U iα a kβ) (fun b => C.U iα b kα * conj (C.U iα b kβ))
  rw [key, U_col_orth]
  have hb : ∑ b, C.U iα b kα * conj (C.U iα b kβ) = if kα = kβ then (C.h : ℂ) else 0 := by
    rw [Finset.sum_congr rfl fun b _ => mul_comm _ _, U_col_orth]
    by_cases hk : kα = kβ
    · simp [hk]
    · simp [hk, Ne.symm hk]
  rw [hb]
  unfold thetaValue
  simp only [true_and]
  have hs := sqrt_s_sq C
  have hh := h_ne_zero C
  have hI : isingForm (C.ρ iα) (fun x => cab C n (iα, pα, kα) x * conj (cab C n (iα, pβ, kβ) x)) =
      ∑ x, ∑ y, conj (u x) * (ising (C.ρ iα) x y : ℂ) * u y := rfl
  rw [hI]
  set S := ∑ x, ∑ y, conj (u x) * (ising (C.ρ iα) x y : ℂ) * u y
  have hc2 : (C.s : ℂ) * c ^ 2 = ((2 : ℂ) ^ C.e)⁻¹ ^ 2 := by
    rw [hc]; linear_combination ((2 : ℂ) ^ C.e)⁻¹ ^ 2 * hs
  have hh2 : (C.h : ℂ) ^ 2 * ((C.h : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hh)
  split_ifs with hk
  · rw [div_eq_mul_inv]
    linear_combination ((C.scale : ℂ) * S * C.s * c ^ 2) * hh2 + ((C.scale : ℂ) * S) * hc2
  · simp


/-! ### The cabled unary -/

end SymPlGH.Hardness.Ordinary.Moments
