module

public import SymPlGH.Hardness.Ordinary.CableFourRead
public import SymPlGH.Hardness.Ordinary.CableUnary
public import SymPlGH.Hardness.Ordinary.MomentCableLabels

/-!
# The four-root gadget on the pairs of a cable

See Lemma 37.5. On the coloured pairs of a
cable `(i, p, k)` the reading of the four-root gadget (`fourDrawing_read`)
is `w^{-4}` times the four-root tensor `fourStar`:

* the reader square summed over the tag (outer label `k`) and its tied corner
  (outer label `i`) is the shift of Lemma 35.11 (`readerSquare_sum`, `sum_modCycle`),
  which forces the field vertex `u` onto the base of `r₀` and reads
  `h⁻¹ U_i(a₀, k) conj U_i(a_u, k)` (`readerCycle_eq`);
* each matching path is `h γ γ' G(x, x')` (`matchPath_block`), the centre and the
  field pairs are written with the gauged core (`centreSum_gauge`,
  `phiClass_gauge`); the gauges cancel since every class vertex meets an even
  number of gauge factors;
* the root carrying the reader gives `rootSum` of `MomentNetworks`; a bare field
  root gives the same value at every centre of outer label `inv_i k`
  (`fieldSum_eq_rootSum`), the only centres at which the reader root is not
  zero (`rootSum_colour`);
* the remaining matching factors `(G(x₀, x₁) G(x₂, x₃))^{2 (n mod 2)}` are one
  on the support of the four-root tensor (`fourNetwork_rootSum`,
  `fourNetwork_eq`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart PlanarCounting.Statement
open scoped ComplexConjugate

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

/-- Summing over an `E`-class. -/
theorem sum_eCode_class (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a₀ : Fin C.h) (F : Fin L.order → ℂ) :
    ∑ r, eCode C (colour C i p x a₀) r * F r = ∑ a, F (colour C i p x a) := by
  rw [sum_label C, Finset.sum_eq_single i, Finset.sum_eq_single p, Finset.sum_eq_single x]
  · simp [eCode, SameE, SameF, label_colour]
  · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [eCode, SameE, SameF, label_colour, Ne.symm hy]
  · simp
  · intro p' _ hp
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
    simp [eCode, SameE, SameF, label_colour, Ne.symm hp]
  · simp
  · intro i' _ hi
    refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
    simp [eCode, SameE, SameF, label_colour, Ne.symm hi]
  · simp

/-- **The reader square summed over its tag and its tied corner** is the passage. -/
theorem readerSquare_sum (o₀ u r₀ : Fin L.order) :
    ∑ lk, oCode C o₀ lk * readerSquare C lk u r₀ =
      crossConst C * readerCycle C r₀ u (C.label o₀).1 (C.label r₀).1 := by
  rw [crossConst, ← sum_modCycle C r₀ u o₀ r₀]
  refine Finset.sum_congr rfl fun lk _ => ?_
  unfold readerSquare
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun li _ => ?_
  rw [codeO_eq, codeO_eq, ite_sameO, ite_sameO, oCode_symm C li r₀]
  simp only [modCycle, Complex.star_def, core_symm' li r₀]
  ring

/-- **A matching path between two roots of one base `(i, p)`.** -/
theorem matchPath_block (i : Fin C.h) (p : Fin C.s) (x y : Cube C.e) (a b : Fin C.h) :
    matchPath C (colour C i p x a) (colour C i p y b) =
      C.h * (C.gauge (colour C i p x a) * C.gauge (colour C i p y b)) * matchPhase x y := by
  unfold matchPath
  have e : ∀ m, L.core m (colour C i p y b) * conj (L.core (colour C i p x a) m) * eCode C (colour C i p x a) m =
      eCode C (colour C i p x a) m * (L.core m (colour C i p y b) * conj (L.core (colour C i p x a) m)) :=
    fun m => by ring
  simp only [e]
  rw [sum_eCode_class]
  have hxx : matchPhase x x = 1 := by
    unfold matchPhase; rw [cube_add_self]; simp [hamming]
  have term : ∀ a', L.core (colour C i p x a') (colour C i p y b) * conj (L.core (colour C i p x a) (colour C i p x a')) =
      C.gauge (colour C i p x a) * C.gauge (colour C i p y b) * matchPhase x y := by
    intro a'
    rw [core_eq_gauge C (colour C i p x a'), core_eq_gauge C (colour C i p x a), gcore_same, gcore_same, hxx]
    simp only [map_mul, NoPump.gauge_conj C, map_one]
    have := gauge_mul_self C (colour C i p x a')
    linear_combination (C.gauge (colour C i p x a) * C.gauge (colour C i p y b) * matchPhase x y) * this
  simp only [term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The centre in the gauged core.** -/
theorem centreSum_gauge (r₀ r₁ r₂ r₃ : Fin L.order) :
    centreSum r₀ r₁ r₂ r₃ = C.gauge r₀ * C.gauge r₁ * C.gauge r₂ * C.gauge r₃ *
      ∑ w, gcore C r₀ w * conj (gcore C r₁ w) * gcore C r₂ w * conj (gcore C r₃ w) := by
  unfold centreSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [core_eq_gauge C r₀, core_eq_gauge C r₁, core_eq_gauge C r₂, core_eq_gauge C r₃]
  simp only [map_mul, NoPump.gauge_conj C]
  have := gauge_mul_self C w
  linear_combination (C.gauge r₀ * C.gauge r₁ * C.gauge r₂ * C.gauge r₃ *
    (gcore C r₀ w * conj (gcore C r₁ w) * gcore C r₂ w * conj (gcore C r₃ w))) *
      (C.gauge w * C.gauge w + 1) * this

/-- Every gauge sign raised to an even power is one. -/
theorem gauge_pow_even (u : Fin L.order) (j : ℕ) : C.gauge u ^ (2 * j) = 1 := by
  rw [pow_mul, sq, gauge_mul_self, one_pow]

/-- **The field pair in the gauged core**: `Φ_n(u, v) = gcore(u, v)^{n mod 2} f(u) conj f(v)`
with `f = γ^n W(n)`. -/
theorem phiClass_gauge (n : ℕ) (u v : Fin L.order) :
    phiClass P L n u v = gcore C u v ^ (n % 2) * (C.gauge u ^ n * classMoment L n u) *
      conj (C.gauge v ^ n * classMoment L n v) := by
  unfold phiClass
  rw [core_eq_gauge C u v]
  simp only [map_mul, map_pow, NoPump.gauge_conj C, Complex.star_def]
  obtain ⟨j, hj | hj⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
  · subst hj
    rw [show 2 * j % 2 = 0 by omega, pow_zero, pow_zero, gauge_pow_even, gauge_pow_even]
    ring
  · subst hj
    rw [show (2 * j + 1) % 2 = 1 by omega, pow_one, pow_one, pow_succ, pow_succ, gauge_pow_even, gauge_pow_even]
    have h1 := gauge_mul_self C u
    have h2 := gauge_mul_self C v
    linear_combination (gcore C u v * classMoment L (2 * j + 1) u * conj (classMoment L (2 * j + 1) v)) *
      ((C.gauge v * C.gauge v) * h1 + h2) - (gcore C u v * classMoment L (2 * j + 1) u *
        conj (classMoment L (2 * j + 1) v)) * ((C.gauge v * C.gauge v) * h1 + h2)

/-- The bare field root summed over its hidden label. -/
def fieldSum (n : ℕ) (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (z : Fin L.order) : ℂ :=
  ∑ a, field C n i p x a * gcore C (colour C i p x a) z

/-- The character table at the outer inverse is the conjugate. -/
theorem u_outerInv (i k a : Fin C.h) : C.U i a (outerInv C i k) = conj (C.U i a k) := by
  have h1 := C.U_mul i a k (outerInv C i k)
  rw [mul_outerInv, C.U_one] at h1
  have h2 := U_normSq C i a k
  calc C.U i a (outerInv C i k) = (conj (C.U i a k) * C.U i a k) * C.U i a (outerInv C i k) := by rw [h2, one_mul]
    _ = conj (C.U i a k) * (C.U i a k * C.U i a (outerInv C i k)) := by ring
    _ = _ := by rw [← h1, mul_one]

/-- **A bare field root equals the reader root at a centre of outer label `inv_i k`.** -/
theorem fieldSum_eq_rootSum (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Cube C.e)
    (r : Fin C.s) (y : Cube C.e) (b : Fin C.h) :
    fieldSum C n i p x (colour C (outerInv C i k) r y b) = rootSum C n i p k x (colour C (outerInv C i k) r y b) := by
  rw [rootSum_colour]
  simp only [↓reduceIte]
  unfold fieldSum
  have e : ∀ a, field C n i p x a * gcore C (colour C i p x a) (colour C (outerInv C i k) r y b) =
      (C.A i (outerInv C i k) p r * C.α i (outerInv C i k) x * C.α (outerInv C i k) i y *
        sgn (permPairing (C.perm i (outerInv C i k)) x y) * C.U (outerInv C i k) b i) *
        (conj (C.U i a k) * field C n i p x a) := by
    intro a
    rw [gcore_colour, u_outerInv]
    ring
  simp only [e, ← Finset.mul_sum]
  unfold reader
  have hh := h_ne_zero C
  field_simp

/-- The four-root network as a sum over the centre of products of root sums. -/
theorem fourNetwork_rootSum (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Fin 4 → Cube C.e) :
    fourNetwork C n i p k x = ((C.h : ℂ) ^ 2)⁻¹ * (matchPhase (x 0) (x 1) * matchPhase (x 2) (x 3)) ^ (1 - n % 2) *
      ∑ z, rootSum C n i p k (x 0) z * conj (rootSum C n i p k (x 1) z) *
        rootSum C n i p k (x 2) z * conj (rootSum C n i p k (x 3) z) := by
  set M := (matchPhase (x 0) (x 1) * matchPhase (x 2) (x 3)) ^ (1 - n % 2) with hM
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

/-- A sixfold sum of products regroups by pulling `E₃ r₃`, `E₂ r₂`, `E₁ r₁` and `E₀ r₀` out of the
    inner sums and collecting the sum over `lk` of `O lk · RS lk u r₀`. -/
theorem rearrange6 {α : Type} [Fintype α] (S c : ℂ) (E₀ E₁ E₂ E₃ O : α → ℂ) (RS : α → α → α → ℂ)
    (CO : α → α → α → α → α → ℂ) :
    (∑ r₃, ∑ r₂, ∑ r₁, ∑ lk, (S * (E₁ r₁ * E₂ r₂ * E₃ r₃) * (O lk * 1 * 1 * 1)) *
      ∑ u, ∑ r₀, (c * E₀ r₀ * RS lk u r₀) * CO u r₀ r₁ r₂ r₃) =
    ∑ r₃, E₃ r₃ * ∑ r₂, E₂ r₂ * ∑ r₁, E₁ r₁ * ∑ u, ∑ r₀, E₀ r₀ *
      (S * c * (∑ lk, O lk * RS lk u r₀) * CO u r₀ r₁ r₂ r₃) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₀ _ => ?_
  refine Finset.sum_congr rfl fun lk _ => ?_
  ring

/-- Summing the passage over its second corner: the base of the first corner. -/
theorem sum_readerCycle (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a₀ l l' : Fin C.h) (F : Fin L.order → ℂ) :
    ∑ u, readerCycle C (colour C i p x a₀) u l l' * F u =
      ∑ a, (C.h : ℂ)⁻¹ * (C.U i a₀ l * conj (C.U i a₀ l') * conj (C.U i a l) * C.U i a l') *
        F (colour C i p x a) := by
  rw [sum_label C, Finset.sum_eq_single i, Finset.sum_eq_single p, Finset.sum_eq_single x]
  · simp [readerCycle_eq]
  · intro y _ hy; refine Finset.sum_eq_zero fun a _ => ?_; simp [readerCycle_eq, Ne.symm hy]
  · simp
  · intro p' _ hp
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
    simp [readerCycle_eq, Ne.symm hp]
  · simp
  · intro i' _ hi
    refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
    simp [readerCycle_eq, Ne.symm hi]
  · simp

/-- The F-code of two colours in the same block is one. -/
theorem fCode_block (i : Fin C.h) (p : Fin C.s) (x y : Cube C.e) (a b : Fin C.h) :
    fCode C (colour C i p x a) (colour C i p y b) = 1 := by
  simp [fCode, SameF, label_colour]

/-- For complex numbers, `A B M₂₃ (M₀₁ (Z · 1 · 1 · 1)) = A B (M₀₁ M₂₃ Z)`. -/
theorem four_regroup (A B M₂₃ M₀₁ Z : ℂ) : A * B * M₂₃ * (M₀₁ * (Z * 1 * 1 * 1)) = A * B * (M₀₁ * M₂₃ * Z) := by ring

/-- The gauged centre with the two matching paths: the gauges cancel. -/
theorem core_block (i : Fin C.h) (p : Fin C.s) (x : Fin 4 → Cube C.e) (a₀ a₁ a₂ a₃ : Fin C.h) :
    matchPath C (colour C i p (x 0) a₀) (colour C i p (x 1) a₁) *
      matchPath C (colour C i p (x 2) a₂) (colour C i p (x 3) a₃) *
      centreSum (colour C i p (x 0) a₀) (colour C i p (x 1) a₁) (colour C i p (x 2) a₂)
        (colour C i p (x 3) a₃) =
      (C.h : ℂ) ^ 2 * (matchPhase (x 0) (x 1) * matchPhase (x 2) (x 3)) *
        ∑ w, gcore C (colour C i p (x 0) a₀) w * conj (gcore C (colour C i p (x 1) a₁) w) *
          gcore C (colour C i p (x 2) a₂) w * conj (gcore C (colour C i p (x 3) a₃) w) := by
  rw [matchPath_block, matchPath_block, centreSum_gauge]
  set Z := ∑ w, gcore C (colour C i p (x 0) a₀) w * conj (gcore C (colour C i p (x 1) a₁) w) *
    gcore C (colour C i p (x 2) a₂) w * conj (gcore C (colour C i p (x 3) a₃) w)
  have h0 := gauge_mul_self C (colour C i p (x 0) a₀)
  have h1 := gauge_mul_self C (colour C i p (x 1) a₁)
  have h2 := gauge_mul_self C (colour C i p (x 2) a₂)
  have h3 := gauge_mul_self C (colour C i p (x 3) a₃)
  set g0 := C.gauge (colour C i p (x 0) a₀)
  set g1 := C.gauge (colour C i p (x 1) a₁)
  set g2 := C.gauge (colour C i p (x 2) a₂)
  set g3 := C.gauge (colour C i p (x 3) a₃)
  set W := (C.h : ℂ) ^ 2 * (matchPhase (x 0) (x 1) * matchPhase (x 2) (x 3)) * Z
  linear_combination W * (g1 * g1 * g2 * g2 * g3 * g3) * h0 + W * (g2 * g2 * g3 * g3) * h1 +
    W * (g3 * g3) * h2 + W * h3

/-- Summing over `u` against the reader cycle at the colour `(i, p, x, a₀)` replaces the reader
    cycle by `h⁻¹ U a₀ l conj (U a₀ l') conj (U a l) U a l'` and the colour `u` by `(i, p, x, a)`,
    summed over hidden labels `a`. -/
theorem sum_readerCycle' (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a₀ l l' : Fin C.h) (A B E D : ℂ)
    (c : Fin L.order) {n : ℕ} :
    ∑ u, A * (B * readerCycle C (colour C i p x a₀) u l l') * (phiClass P L n u c * E * D) =
      ∑ a, A * (B * ((C.h : ℂ)⁻¹ * (C.U i a₀ l * conj (C.U i a₀ l') * conj (C.U i a l) * C.U i a l'))) *
        (phiClass P L n (colour C i p x a) c * E * D) := by
  have e : ∀ u, A * (B * readerCycle C (colour C i p x a₀) u l l') * (phiClass P L n u c * E * D) =
      readerCycle C (colour C i p x a₀) u l l' * (A * B * (phiClass P L n u c * E * D)) := fun u => by ring
  simp only [e]
  rw [sum_readerCycle]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The gauged class moment of a colour is its field value. -/
theorem field_def (n : ℕ) (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h) :
    C.gauge (colour C i p x a) ^ n * classMoment L n (colour C i p x a) = field C n i p x a := rfl

/-- A fivefold sum of a product factors into a sum of products of four single sums. -/
theorem five_sum {α β : Type} [Fintype α] [Fintype β] (K : ℂ) (V U₀ F₁ F₂ F₃ : α → ℂ)
    (P₀ P₁ P₂ P₃ : α → β → ℂ) :
    (∑ a₃, ∑ a₂, ∑ a₁, ∑ a₀, ∑ au, K * (U₀ a₀ * V au) * (F₁ a₁ * F₂ a₂ * F₃ a₃) *
      ∑ w, P₀ a₀ w * P₁ a₁ w * P₂ a₂ w * P₃ a₃ w) =
      K * (∑ au, V au) * ∑ w, (∑ a₀, U₀ a₀ * P₀ a₀ w) * (∑ a₁, F₁ a₁ * P₁ a₁ w) *
        (∑ a₂, F₂ a₂ * P₂ a₂ w) * (∑ a₃, F₃ a₃ * P₃ a₃ w) := by
  have inner : ∀ a₃ a₂ a₁ a₀, (∑ au, K * (U₀ a₀ * V au) * (F₁ a₁ * F₂ a₂ * F₃ a₃) *
      ∑ w, P₀ a₀ w * P₁ a₁ w * P₂ a₂ w * P₃ a₃ w) =
      K * (∑ au, V au) * ∑ w, (U₀ a₀ * P₀ a₀ w) * (F₁ a₁ * P₁ a₁ w) * (F₂ a₂ * P₂ a₂ w) * (F₃ a₃ * P₃ a₃ w) := by
    intro a₃ a₂ a₁ a₀
    rw [← Finset.sum_mul]
    have e1 : ∑ au, K * (U₀ a₀ * V au) * (F₁ a₁ * F₂ a₂ * F₃ a₃) =
        K * U₀ a₀ * (F₁ a₁ * F₂ a₂ * F₃ a₃) * ∑ au, V au := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ w, (U₀ a₀ * P₀ a₀ w) * (F₁ a₁ * P₁ a₁ w) * (F₂ a₂ * P₂ a₂ w) * (F₃ a₃ * P₃ a₃ w) =
        U₀ a₀ * (F₁ a₁ * F₂ a₂ * F₃ a₃) * ∑ w, P₀ a₀ w * P₁ a₁ w * P₂ a₂ w * P₃ a₃ w := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
    ring
  simp only [inner, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, a₃, 2, a₂, 2, a₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a₃, 2, a₂]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a₃]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- The bare field roots read as reader roots in the centre sum. -/
theorem sum_fieldSum (n : ℕ) (i : Fin C.h) (p : Fin C.s) (k : Fin C.h) (x : Fin 4 → Cube C.e) :
    ∑ w, rootSum C n i p k (x 0) w * conj (fieldSum C n i p (x 1) w) * fieldSum C n i p (x 2) w *
      conj (fieldSum C n i p (x 3) w) =
    ∑ w, rootSum C n i p k (x 0) w * conj (rootSum C n i p k (x 1) w) * rootSum C n i p k (x 2) w *
      conj (rootSum C n i p k (x 3) w) := by
  rw [sum_label C, sum_label C]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hl : l = outerInv C i k
  · subst hl
    rw [fieldSum_eq_rootSum, fieldSum_eq_rootSum, fieldSum_eq_rootSum]
  · rw [rootSum_colour]
    simp [hl]

/-- Every match phase raised to the fourth power is one. -/
theorem matchPhase_pow_four {e : ℕ} (x y : Cube e) : matchPhase x y ^ 4 = 1 := by
  unfold matchPhase
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]

/-- On the support of the four-root tensor the squared matching factors are one. -/
theorem fourStar_mul_match (n : ℕ) (b : Cable C) (x : Fin 4 → Cube C.e) :
    fourStar C n b x * ((matchPhase (x 0) (x 1) * matchPhase (x 2) (x 3)) ^ 2) ^ (n % 2) = fourStar C n b x := by
  unfold fourStar
  split_ifs with h
  · have h23 : matchPhase (x 2) (x 3) = matchPhase (x 0) (x 1) := by
      unfold matchPhase; rw [add_eq_of_sum h]
    rw [h23, show (matchPhase (x 0) (x 1) * matchPhase (x 0) (x 1)) ^ 2 = matchPhase (x 0) (x 1) ^ 4 by ring,
      matchPhase_pow_four, one_pow, mul_one]
  · simp

variable {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}

/-- On the pairs of a cable, the four-root gadget reads as `w⁻⁴` times the four-star. -/
theorem fourDrawing_block (Lb : ChartLabels L R) {n : ℕ} (fi : FourIndex C R n) (i : Fin C.h) (p : Fin C.s)
    (k : Fin C.h) (x : Fin 4 → Cube C.e) (a : Fin 4 → Fin C.h) (o : Fin 4 → Fin L.order)
    (ho : ∀ t, (C.label (o t)).1 = k) :
    Lb.F.complexEmbedding ((fourDrawing C Lb fi).value Lb.M ![colour C i p (x 0) (a 0), o 0,
      colour C i p (x 1) (a 1), o 1, colour C i p (x 2) (a 2), o 2, colour C i p (x 3) (a 3), o 3]) =
      ((fibreSize C : ℂ) ^ 4)⁻¹ * fourStar C n (i, p, k) x := by
  rw [fourDrawing_read]
  have hoo : ∀ t, oCode C (o 0) (o t) = 1 := fun t => by simp [oCode, ho]
  rw [hoo 1, hoo 2, hoo 3, rearrange6]
  simp only [readerSquare_sum, ho 0, label_colour, eCode_symm C _ (colour C i p (x 0) (a 0))]
  simp only [sum_eCode_class]
  simp only [label_colour, fCode_block, four_regroup, core_block]
  conv_lhs => enter [2, a₃, 2, a₂, 2, a₁]; rw [Finset.sum_comm]
  simp only [sum_readerCycle']
  simp only [phiClass_gauge C, gcore_same, C.U_one, map_one, mul_one, field_def]
  set G₀ := matchPhase (x 0) (x 1)
  set G₂ := matchPhase (x 2) (x 3)
  set K : ℂ := (outerSize C : ℂ) ^ 3 * (fourConst C)⁻¹ * crossConst C * (C.h : ℂ)⁻¹ * (C.h : ℂ) ^ 2 *
    (G₀ ^ (n % 2) * G₂ ^ (n % 2)) * (G₀ * G₂)
  have reshape : ∀ a₃ a₂ a₁ a₀ au : Fin C.h,
      (outerSize C : ℂ) ^ 3 * (fourConst C)⁻¹ *
          (crossConst C * ((C.h : ℂ)⁻¹ * (C.U i a₀ k * conj (C.U i au k)))) *
        (G₀ ^ (n % 2) * field C n i p (x 0) au * conj (field C n i p (x 1) a₁) *
            (G₂ ^ (n % 2) * field C n i p (x 2) a₂ * conj (field C n i p (x 3) a₃)) *
          ((C.h : ℂ) ^ 2 * (G₀ * G₂) *
            ∑ w, gcore C (colour C i p (x 0) a₀) w * conj (gcore C (colour C i p (x 1) a₁) w) *
                gcore C (colour C i p (x 2) a₂) w * conj (gcore C (colour C i p (x 3) a₃) w))) =
      K * (C.U i a₀ k * (conj (C.U i au k) * field C n i p (x 0) au)) *
        (conj (field C n i p (x 1) a₁) * field C n i p (x 2) a₂ * conj (field C n i p (x 3) a₃)) *
        ∑ w, gcore C (colour C i p (x 0) a₀) w * conj (gcore C (colour C i p (x 1) a₁) w) *
          gcore C (colour C i p (x 2) a₂) w * conj (gcore C (colour C i p (x 3) a₃) w) := by
    intro a₃ a₂ a₁ a₀ au
    simp only [K]
    ring
  simp only [reshape]
  rw [five_sum]
  have hV : ∑ au, conj (C.U i au k) * field C n i p (x 0) au = C.h * reader C n i p k (x 0) := by
    unfold reader
    have := h_ne_zero C
    field_simp
  have hF : ∀ (t : Fin 4) w, ∑ a, conj (field C n i p (x t) a) * conj (gcore C (colour C i p (x t) a) w) =
      conj (fieldSum C n i p (x t) w) := by
    intro t w; simp only [fieldSum, map_sum, map_mul]
  have hF' : ∀ (t : Fin 4) w, ∑ a, field C n i p (x t) a * gcore C (colour C i p (x t) a) w =
      fieldSum C n i p (x t) w := fun t w => rfl
  have hR : ∀ w, reader C n i p k (x 0) * ∑ a, C.U i a k * gcore C (colour C i p (x 0) a) w =
      rootSum C n i p k (x 0) w := by
    intro w; simp only [rootSum, rootTerm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hV]
  simp only [hF, hF']
  rw [show K * (↑C.h * reader C n i p k (x 0)) = K * C.h * reader C n i p k (x 0) by ring,
    mul_assoc (K * C.h), Finset.mul_sum]
  simp only [← mul_assoc, hR]
  rw [sum_fieldSum]
  have hN := fourNetwork_rootSum C n i p k x
  rw [fourNetwork_eq] at hN
  have hh := h_ne_zero C
  have hG0 : G₀ ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hG2 : G₂ ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hG : G₀ * G₂ ≠ 0 := mul_ne_zero hG0 hG2
  have hM : (G₀ * G₂) ^ (1 - n % 2) ≠ 0 := pow_ne_zero _ hG
  set Sw := ∑ w, rootSum C n i p k (x 0) w * conj (rootSum C n i p k (x 1) w) * rootSum C n i p k (x 2) w *
    conj (rootSum C n i p k (x 3) w)
  have hsum : Sw = (C.h : ℂ) ^ 2 * ((C.h : ℂ) ^ 3 * C.s * 2 ^ C.e * fourStar C n (i, p, k) x) *
      ((G₀ * G₂) ^ (1 - n % 2))⁻¹ := by
    rw [hN]; field_simp; rfl
  rw [hsum]
  have hS : (outerSize C : ℂ) ≠ 0 := by
    have := C.s_pos; have := C.two_le_h
    exact_mod_cast (show outerSize C ≠ 0 from
      Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by positivity)) (by omega))
  have hw : (fibreSize C : ℂ) ≠ 0 := by
    have h1 := C.two_le_h; have h2 := C.s_pos
    exact_mod_cast (show fibreSize C ≠ 0 from
      Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by positivity)) (by omega)))
  have hN0 : crossConst C ≠ 0 := by
    have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
    have : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    unfold crossConst
    exact mul_ne_zero this (mul_ne_zero (mul_ne_zero hh hs) (pow_ne_zero _ two_ne_zero))
  have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
  have hmatch := fourStar_mul_match C n (i, p, k) x
  simp only [K, fourConst]
  rcases Nat.mod_two_eq_zero_or_one n with hk | hk
  · rw [hk] at hmatch ⊢
    simp only [pow_zero, Nat.sub_zero, pow_one, mul_one] at hmatch ⊢
    field_simp
  · rw [hk] at hmatch ⊢
    simp only [pow_one, Nat.sub_self, pow_zero, inv_one, mul_one] at hmatch ⊢
    field_simp
    linear_combination hmatch

/-- The strand pins of four cable colours list the two wires of each colour in order. -/
theorem pins_four (x : Fin 4 → Fin (Fintype.card (Fin 2 → Fin L.order))) :
    SymPlGH.Drawn.strandPins (cableColour L) false x = ![cableColour L (x 0) 0, cableColour L (x 0) 1,
      cableColour L (x 1) 0, cableColour L (x 1) 1, cableColour L (x 2) 0, cableColour L (x 2) 1,
      cableColour L (x 3) 0, cableColour L (x 3) 1] := by
  funext t; fin_cases t <;> rfl

/-- Two colours with nonzero F-code have the same base block. -/
theorem fCode_ne_zero {u v : Fin L.order} (h : fCode C u v ≠ 0) : baseBlock C u = baseBlock C v := by
  unfold fCode at h
  split_ifs at h with hs
  · exact Prod.ext hs.1 hs.2
  · exact absurd rfl h

/-- If a function on `Fin 4` is not constant, its value at `0` differs from one of the others. -/
theorem fin4_ne {α : Type} {f : Fin 4 → α} (h : ∃ p p', f p ≠ f p') :
    f 0 ≠ f 1 ∨ f 0 ≠ f 2 ∨ f 0 ≠ f 3 := by
  by_contra hc
  push Not at hc
  obtain ⟨p, p', hp⟩ := h
  apply hp
  obtain ⟨h1, h2, h3⟩ := hc
  fin_cases p <;> fin_cases p' <;> simp_all

/-- The four-root gadget vanishes when two of its base colours lie in different base blocks. -/
theorem fourDrawing_local₀ (Lb : ChartLabels L R) {n : ℕ} (fi : FourIndex C R n) (b₀ o₀ b₁ o₁ b₂ o₂ b₃ o₃ : Fin L.order)
    (hx : baseBlock C b₀ ≠ baseBlock C b₁ ∨ baseBlock C b₀ ≠ baseBlock C b₂ ∨ baseBlock C b₀ ≠ baseBlock C b₃) :
    Lb.F.complexEmbedding ((fourDrawing C Lb fi).value Lb.M ![b₀, o₀, b₁, o₁, b₂, o₂, b₃, o₃]) = 0 := by
  rw [fourDrawing_read]
  refine Finset.sum_eq_zero fun r₃ _ => Finset.sum_eq_zero fun r₂ _ => Finset.sum_eq_zero fun r₁ _ =>
    Finset.sum_eq_zero fun lk _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun r₀ _ => ?_
  by_cases e₁ : eCode C b₁ r₁ = 0
  · simp [e₁]
  by_cases e₂ : eCode C b₂ r₂ = 0
  · simp [e₂]
  by_cases e₃ : eCode C b₃ r₃ = 0
  · simp [e₃]
  by_cases e₀ : eCode C r₀ b₀ = 0
  · simp [e₀]
  by_cases f₁ : fCode C r₀ r₁ = 0
  · simp [f₁]
  by_cases f₂ : fCode C r₁ r₂ = 0
  · simp [f₂]
  by_cases f₃ : fCode C r₂ r₃ = 0
  · simp [f₃]
  exfalso
  have B₀ := eCode_ne_zero C e₀
  have B₁ := eCode_ne_zero C e₁
  have B₂ := eCode_ne_zero C e₂
  have B₃ := eCode_ne_zero C e₃
  have F₁ := fCode_ne_zero C f₁
  have F₂ := fCode_ne_zero C f₂
  have F₃ := fCode_ne_zero C f₃
  rcases hx with h | h | h
  · exact h (B₀.symm.trans (F₁.trans B₁.symm))
  · exact h (B₀.symm.trans (F₁.trans (F₂.trans B₂.symm)))
  · exact h (B₀.symm.trans (F₁.trans (F₂.trans (F₃.trans B₃.symm))))

/-- The four-root gadget vanishes when two of its outer colours lie in different tag blocks. -/
theorem fourDrawing_local₁ (Lb : ChartLabels L R) {n : ℕ} (fi : FourIndex C R n) (b₀ o₀ b₁ o₁ b₂ o₂ b₃ o₃ : Fin L.order)
    (hx : tagBlock C o₀ ≠ tagBlock C o₁ ∨ tagBlock C o₀ ≠ tagBlock C o₂ ∨ tagBlock C o₀ ≠ tagBlock C o₃) :
    Lb.F.complexEmbedding ((fourDrawing C Lb fi).value Lb.M ![b₀, o₀, b₁, o₁, b₂, o₂, b₃, o₃]) = 0 := by
  rw [fourDrawing_read]
  refine Finset.sum_eq_zero fun r₃ _ => Finset.sum_eq_zero fun r₂ _ => Finset.sum_eq_zero fun r₁ _ =>
    Finset.sum_eq_zero fun lk _ => ?_
  rcases hx with h | h | h
  · simp [oCode_eq_zero C h]
  · simp [oCode_eq_zero C h]
  · simp [oCode_eq_zero C h]

/-- The four-root gadget is linked. -/
theorem fourDrawing_linked (Lb : ChartLabels L R) {n : ℕ} (fi : FourIndex C R n) :
    SymPlGH.Drawn.Linked (fourDrawing C Lb fi) := by
  unfold fourDrawing
  exact SymPlGH.Drawn.fourGadget_linked _ (SymPlGH.Drawn.rot_linked _ (crossGadget_linked Lb _)) _ _ _ _ _ _ _ _ _ _

/-- The four-root gadget has zero tally. -/
theorem fourDrawing_tallied (Lb : ChartLabels L R) {n : ℕ} (fi : FourIndex C R n) :
    SymPlGH.Drawn.Tallied (fourDrawing C Lb fi) Lb.charge fun _ => 0 := by
  unfold fourDrawing
  exact SymPlGH.Drawn.fourGadget_tallied Lb.charge _ (SymPlGH.Drawn.rot_tallied_zero _ _
    (crossGadget_tallied Lb _ (by intro j; fin_cases j <;> simp [Lb.labCharge]))) _ _ _ _ _ _ _ _
    Lb.hpCharge Lb.hmCharge Lb.hpCharge Lb.hmCharge Lb.hpCharge Lb.hmCharge (Lb.labCharge _) (Lb.labCharge _)
    (Lb.labCharge _) (Lb.labCharge _) (Lb.labCharge _)

/-- Reading index `j` of the list of a four-tuple gives its entry at `j`. -/
theorem getD_ofFn4 {α : Type} (p : Fin 4 → α) (d : α) (j : Fin 4) : (List.ofFn p).getD j d = p j := by
  fin_cases j <;> simp [List.ofFn_succ]

/-- **The four-root tensor on a cable** (Lemma 37.5). -/
def liftedFour (Lb : ChartLabels L R) {n : ℕ} (fi : FourIndex C R n) (b : Cable C) :
    LiftedAtom (cableSetting C Lb fi.toCodeIndex b) 4 (fourTensor C n b) where
  table := gadgetTable C Lb fi.toCodeIndex b false (n := 4) (fourDrawing C Lb fi)
  draw := gadgetDrawing C Lb fi.toCodeIndex b false (n := 4) (fourDrawing C Lb fi)
  conn := gadgetDrawing_conn C Lb fi.toCodeIndex b false (n := 4) _
    (SymPlGH.Drawn.drawingConn_of_linked _ (fourDrawing_linked C Lb fi))
  bal := gadgetDrawing_balanced C Lb fi.toCodeIndex b false (n := 4) _ (fourDrawing_tallied C Lb fi)
  local₀ x hx := by
    refine eq_zero_of_embedding ?_
    show Lb.F.complexEmbedding ((fourDrawing C Lb fi).value Lb.M
      (SymPlGH.Drawn.strandPins (cableColour L) false x)) = 0
    erw [pins_four]
    exact fourDrawing_local₀ C Lb fi _ _ _ _ _ _ _ _ (fin4_ne hx)
  local₁ x hx := by
    refine eq_zero_of_embedding ?_
    show Lb.F.complexEmbedding ((fourDrawing C Lb fi).value Lb.M
      (SymPlGH.Drawn.strandPins (cableColour L) false x)) = 0
    erw [pins_four]
    exact fourDrawing_local₁ C Lb fi _ _ _ _ _ _ _ _ (fin4_ne hx)
  restrict y := by
    show Lb.F.complexEmbedding ((fourDrawing C Lb fi).value Lb.M
      (SymPlGH.Drawn.strandPins (cableColour L) false fun j => ((cableSetting C Lb fi.toCodeIndex b).emb (y j)).val)) = _
    erw [pins_four]
    rw [colour_emb', colour_emb', colour_emb', colour_emb']
    let β := fun t => (Fintype.equivFin (BlockPair C)).symm (y t)
    refine (fourDrawing_block C Lb fi b.1 b.2.1 b.2.2 (fun t => toZ (β t).1) (fun t => (β t).2.1)
      (fun t => colour C b.2.2 (β t).2.2.1 (β t).2.2.2.1 (β t).2.2.2.2) (fun t => by simp [label_colour])).trans ?_
    simp only [fourTensor, getD_ofFn4, κ_eq]
    rw [show ((cableSetting C Lb fi.toCodeIndex b).w : ℂ) = fibreSize C from rfl, inv_pow]

end SymPlGH.Hardness.Ordinary.Moments
