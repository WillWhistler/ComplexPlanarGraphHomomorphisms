module

public import SymPlGH.Hardness.Ordinary.MomentChart

/-!
# One modulus, equal profiles and the four-root phase

Section 37, from the three tests of `MomentChart`.

* `Moments.normSq_eq_of_live` (Lemma 37.4): all live cables have one modulus
  `λ`, the common positive value of the compressed unary;
* `Moments.profile_eq` (Lemma 37.4): two live cables with the same `(i, k)`
  have proportional coefficients, `d_α(x) d_β(0) = d_α(0) d_β(x)`. The theta
  value at `(α, β)` and at `(α, α)` are positive reals (the Ising form is
  positive definite), hence equal; equality in the Ising form at a
  unimodular vector forces it to be constant (triangle inequality);
* `Moments.isQuadPhase_rootCoeff` (Lemma 37.5): on a live cable the four-root
  coefficient `δ = d_b α_{i, inv_i k}`, normalized at zero, is a proper
  quadratic phase: the four-root tensor is translation invariant (the matchgate
  product form with its constant diagonal), so `δ` has constant second difference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The squared modulus of a complex number is `conj z · z`. -/
theorem normSq_cast (z : ℂ) : ((Complex.normSq z : ℝ) : ℂ) = conj z * z :=
  Complex.normSq_eq_conj_mul_self

/-- The cube of dimension `e` has `2 ^ e` points. -/
theorem card_cube (e : ℕ) : Fintype.card (Cube e) = 2 ^ e := by
  simp [Cube, ZMod.card]

/-- On a live cable the modulus is positive. -/
theorem normSq_pos_of_live {n : ℕ} (hB : BlockClasses C n) {b : Cable C} (hb : Live C n b)
    (x : Cube C.e) : 0 < Complex.normSq (cab C n b x) := by
  obtain ⟨y, hy⟩ := hb
  rw [normSq_cab_const C hB b x y]
  exact Complex.normSq_pos.mpr hy

/-- Under the block classes, the modulus tensor of a cable is `2 ^ e` times the squared modulus of
    its cable value at zero. -/
theorem modulusTensor_eq {n : ℕ} (hB : BlockClasses C n) (b : Cable C) :
    modulusTensor C n b = (((2 : ℝ) ^ C.e * Complex.normSq (cab C n b 0) : ℝ) : ℂ) := by
  unfold modulusTensor
  congr 1
  rw [Finset.sum_congr rfl fun x _ => normSq_cab_const C hB b x 0, Finset.sum_const,
    Finset.card_univ, card_cube, nsmul_eq_mul]
  push_cast; ring

/-- **Lemma 37.4**: one modulus on all live cables. -/
theorem normSq_eq_of_live {n : ℕ} (hB : BlockClasses C n) (hA : ModuliLines C n) {b b' : Cable C}
    (hb : Live C n b) (hb' : Live C n b') :
    Complex.normSq (cab C n b 0) = Complex.normSq (cab C n b' 0) := by
  have h := eq_of_schurRaysFinite hA
    (mul_pos (pow_pos two_pos _) (normSq_pos_of_live C hB hb 0))
    (mul_pos (pow_pos two_pos _) (normSq_pos_of_live C hB hb' 0))
    (modulusTensor_eq C hB b) (modulusTensor_eq C hB b')
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h

/-- The Ising form of a constant `r` is `r ^ 2` times the sum of the Ising entries. -/
theorem isingForm_const {e : ℕ} (ρ : Fin e → ℝ) (r : ℝ) :
    isingForm ρ (fun _ => (r : ℂ)) = ((r ^ 2 * ∑ x, ∑ y, ising ρ x y : ℝ) : ℂ) := by
  simp only [isingForm, Complex.conj_ofReal]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The Ising form is quadratic in its argument. -/
theorem isingForm_smul {e : ℕ} (ρ : Fin e → ℝ) (r : ℝ) (u : Cube e → ℂ) :
    isingForm ρ (fun x => (r : ℂ) * u x) = ((r ^ 2 : ℝ) : ℂ) * isingForm ρ u := by
  simp only [isingForm, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  push_cast; ring

/-- **Lemma 37.4**: equal profiles at equal `(i, k)`. -/
theorem profile_eq {n : ℕ} (hB : BlockClasses C n) (hA : ModuliLines C n) (hE : ThetaLines C n)
    {α β : Cable C} (hα : Live C n α) (hβ : Live C n β) (hi : α.1 = β.1) (hk : α.2.2 = β.2.2)
    (x : Cube C.e) : cab C n α x * cab C n β 0 = cab C n α 0 * cab C n β x := by
  set lam := Complex.normSq (cab C n α 0) with hlam
  have hlam_pos : 0 < lam := normSq_pos_of_live C hB hα 0
  have hNα : ∀ z, conj (cab C n α z) * cab C n α z = (lam : ℂ) := by
    intro z; rw [← normSq_cast, normSq_cab_const C hB α z 0]
  have hNβ : ∀ z, conj (cab C n β z) * cab C n β z = (lam : ℂ) := by
    intro z; rw [← normSq_cast, normSq_cab_const C hB β z 0, normSq_eq_of_live C hB hA hβ hα]
  set u : Cube C.e → ℂ := fun z => cab C n α z * conj (cab C n β z) with hu
  -- the two theta values
  have hT : (0 : ℝ) < ∑ x, ∑ y, ising (C.ρ α.1) x y :=
    Finset.sum_pos (fun x _ => Finset.sum_pos (fun y _ => ising_pos (C.ρ_pos α.1) x y)
      Finset.univ_nonempty) Finset.univ_nonempty
  have hαα : thetaValue C n α α = ((lam ^ 2 * ∑ x, ∑ y, ising (C.ρ α.1) x y : ℝ) : ℂ) := by
    simp only [thetaValue, and_self, ite_true]
    rw [← isingForm_const]
    refine congrArg _ ?_
    funext z
    rw [mul_comm, hNα]
  have hune : u ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [hu, Pi.zero_apply] at h0
    have : conj (cab C n β 0) ≠ 0 := by
      rw [map_ne_zero]; exact Complex.normSq_pos.mp (normSq_pos_of_live C hB hβ 0)
    exact mul_ne_zero (Complex.normSq_pos.mp hlam_pos) this h0
  obtain ⟨r, hr, hruv⟩ := isingForm_pos (C.ρ_pos α.1) (C.ρ_lt_one α.1) hune
  have hαβ : thetaValue C n α β = (r : ℂ) := by
    simp only [thetaValue, hi, hk, and_self, ite_true]
    rw [← hi]; exact hruv
  have heq := eq_of_schurRaysFinite (a := (α, α)) (b := (α, β)) hE
    (mul_pos (pow_pos hlam_pos 2) hT) hr hαα hαβ
  have hlC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam_pos.ne'
  -- the unimodular vector `u / λ`
  have hform : isingForm (C.ρ α.1) (fun z => ((lam⁻¹ : ℝ) : ℂ) * u z) =
      ((∑ x, ∑ y, ising (C.ρ α.1) x y : ℝ) : ℂ) := by
    rw [isingForm_smul, hruv, ← heq]
    push_cast
    field_simp
  have hunit : ∀ z, conj (((lam⁻¹ : ℝ) : ℂ) * u z) * (((lam⁻¹ : ℝ) : ℂ) * u z) = 1 := by
    intro z
    simp only [hu, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have e1 : conj (cab C n α z) * cab C n β z * (cab C n α z * conj (cab C n β z)) =
        (conj (cab C n α z) * cab C n α z) * (conj (cab C n β z) * cab C n β z) := by ring
    calc ((lam⁻¹ : ℝ) : ℂ) * (conj (cab C n α z) * cab C n β z) *
          (((lam⁻¹ : ℝ) : ℂ) * (cab C n α z * conj (cab C n β z)))
        = ((lam⁻¹ : ℝ) : ℂ) ^ 2 * (conj (cab C n α z) * cab C n β z *
            (cab C n α z * conj (cab C n β z))) := by ring
      _ = 1 := by
        rw [e1, hNα, hNβ]
        push_cast
        field_simp
  have hconst := const_of_isingForm_eq (C.ρ_pos α.1) hunit hform x 0
  have hlamC : ((lam⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have : lam⁻¹ ≠ 0 := inv_ne_zero hlam_pos.ne'
    exact_mod_cast this
  have H : cab C n α x * conj (cab C n β x) = cab C n α 0 * conj (cab C n β 0) :=
    mul_left_cancel₀ hlamC hconst
  apply mul_left_cancel₀ hlC
  linear_combination (cab C n β 0 * cab C n β x) * H - (cab C n α x * cab C n β 0) * hNβ x +
    (cab C n α 0 * cab C n β x) * hNβ 0

/-! ### Lemma 37.5: the four-root phase -/

/-- Reading index `j` of the list of a tuple gives the entry at `j`. -/
theorem getD_ofFn {α : Type} {n : ℕ} (y : Fin n → α) (j : Fin n) (d : α) :
    (List.ofFn y).getD j d = y j := by
  simp [List.getD_eq_getElem?_getD]

/-- Every endpoint phase has unit modulus. -/
theorem α_normSq (i j : Fin C.h) (x : Cube C.e) : conj (C.α i j x) * C.α i j x = 1 :=
  C.α_unimodular i j x

/-- The match phase of a point with itself is one. -/
theorem matchPhase_self {e : ℕ} (x : Cube e) : matchPhase x x = 1 := by
  rw [matchPhase, cube_add_self]; simp [hamming]

/-- Under the block classes, the four-star of a live cable is invariant under a common translation. -/
theorem fourStar_translate {n : ℕ} (hB : BlockClasses C n) {b : Cable C}
    (hb : Live C n b) (x : Fin 4 → Cube C.e) (t : Cube C.e) :
    fourStar C n b (fun j => x j + t) = fourStar C n b x := by
  obtain ⟨G, group, C', -, h4, hnpf⟩ := hB b hb
  set lam := Complex.normSq (cab C n b 0)
  have hlam_pos : 0 < lam := normSq_pos_of_live C hB hb 0
  have hδ : ∀ z, conj (rootCoeff C n b z) * rootCoeff C n b z = (lam : ℂ) := by
    intro z
    simp only [rootCoeff, map_mul]
    rw [show conj (cab C n b z) * conj (C.α b.1 (outerInv C b.1 b.2.2) z) *
        (cab C n b z * C.α b.1 (outerInv C b.1 b.2.2) z) =
        (conj (cab C n b z) * cab C n b z) *
          (conj (C.α b.1 (outerInv C b.1 b.2.2) z) * C.α b.1 (outerInv C b.1 b.2.2) z) by ring,
      α_normSq, mul_one, ← normSq_cast, normSq_cab_const C hB b z 0]
  have hdiag : ∀ y : PlanarHom.Boolean.Cube C.e,
      fourTensor C n b (List.ofFn fun _ : Fin (3 + 1) => y) = ((lam ^ 2 : ℝ) : ℂ) := by
    intro y
    simp only [fourTensor, getD_ofFn, fourStar]
    have hs : toZ y + toZ y + toZ y + toZ y = 0 := by
      rw [cube_add_self, zero_add, cube_add_self]
    rw [ite_eq_left hs, matchPhase_self, mul_one, one_pow, mul_one]
    push_cast
    linear_combination (rootCoeff C n b (toZ y) * conj (rootCoeff C n b (toZ y))) * hδ (toZ y) +
      (lam : ℂ) * hδ (toZ y)
  have hκ : ((lam ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hlam_pos 2).ne'
  have hinv := translate_eq_of_mem C' (n := 3) (fun _ => hnpf) h4 hκ hdiag
    (fun j => ofZ (x j)) (ofZ t)
  simp only [fourTensor, getD_ofFn, toZ_cadd, toZ_ofZ] at hinv
  exact hinv

/-- In the cube, `s + (s + b) + (s + b + c) + (s + c) = 0`. -/
theorem cube_sum_zero {e : ℕ} (s b c : Cube e) : s + (s + b) + (s + b + c) + (s + c) = 0 := by
  funext d
  simp only [Pi.add_apply, Pi.zero_apply]
  have : ∀ x y z : ZMod 2, x + (x + y) + (x + y + z) + (x + z) = 0 := by decide
  exact this _ _ _

/-- `s + (s + b) = b` in the cube. -/
theorem cube_pair {e : ℕ} (s b : Cube e) : s + (s + b) = b := by
  rw [← add_assoc, cube_add_self, zero_add]

/-- `(s + b + c) + (s + c) = b` in the cube. -/
theorem cube_pair' {e : ℕ} (s b c : Cube e) : s + b + c + (s + c) = b := by
  funext d
  simp only [Pi.add_apply]
  have : ∀ x y z : ZMod 2, x + y + z + (x + z) = y := by decide
  exact this _ _ _

/-- The four-root tensor along the parallelogram `(s, s+b, s+b+c, s+c)`. -/
theorem fourStar_parallelogram (n : ℕ) (b : Cable C) (s v w : Cube C.e) :
    fourStar C n b ![s, s + v, s + v + w, s + w] =
      rootCoeff C n b s * conj (rootCoeff C n b (s + v)) * rootCoeff C n b (s + v + w) *
        conj (rootCoeff C n b (s + w)) * (matchPhase 0 v * matchPhase 0 v) ^ (1 - n % 2) := by
  simp only [fourStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [ite_eq_left (cube_sum_zero s v w)]
  simp only [matchPhase, cube_pair, cube_pair', zero_add]

/-- **Lemma 37.5**: on a live cable the normalized four-root coefficient is a
proper quadratic phase. -/
theorem isQuadPhase_rootCoeff {n : ℕ} (hB : BlockClasses C n) {b : Cable C} (hb : Live C n b) :
    IsQuadPhase fun x => rootCoeff C n b x / rootCoeff C n b 0 := by
  set lam := Complex.normSq (cab C n b 0)
  have hlam_pos : 0 < lam := normSq_pos_of_live C hB hb 0
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = rootCoeff C n b := ⟨_, rfl⟩
  have hδ : ∀ z, conj (δ z) * δ z = (lam : ℂ) := by
    intro z
    simp only [hδdef, rootCoeff, map_mul]
    rw [show conj (cab C n b z) * conj (C.α b.1 (outerInv C b.1 b.2.2) z) *
        (cab C n b z * C.α b.1 (outerInv C b.1 b.2.2) z) =
        (conj (cab C n b z) * cab C n b z) *
          (conj (C.α b.1 (outerInv C b.1 b.2.2) z) * C.α b.1 (outerInv C b.1 b.2.2) z) by ring,
      α_normSq, mul_one, ← normSq_cast, normSq_cab_const C hB b z 0]
  have hlC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam_pos.ne'
  have hne : ∀ z, δ z ≠ 0 := fun z h => hlC (by rw [← hδ z, h, mul_zero])
  have hconj : ∀ z, conj (δ z) = lam * (δ z)⁻¹ := fun z => by
    rw [← hδ z]; field_simp [hne z]
  rw [← hδdef]
  refine isQuadPhase_of_secondDiff (by simp [div_self (hne 0)]) ?_
  intro s v w
  have h1 := fourStar_translate C hB hb ![0, v, v + w, w] s
  have e1 : (fun j => (![0, v, v + w, w] : Fin 4 → Cube C.e) j + s) = ![s, s + v, s + v + w, s + w] := by
    funext j
    fin_cases j <;> simp <;> abel
  have e2 : (![0, v, v + w, w] : Fin 4 → Cube C.e) = ![0, 0 + v, 0 + v + w, 0 + w] := by
    simp
  rw [e1, e2, fourStar_parallelogram, fourStar_parallelogram, ← hδdef] at h1
  have hM : (matchPhase 0 v * matchPhase 0 v) ^ (1 - n % 2) ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero ?_ ?_) <;> simp [matchPhase]
  have h2 := mul_right_cancel₀ hM h1
  simp only [zero_add, hconj] at h2
  have hl := hne (s + v); have hl2 := hne (s + w); have hl3 := hne v; have hl4 := hne w
  have h0 := hne 0
  have E2 : δ s * δ (s + v + w) * δ v * δ w = δ 0 * δ (v + w) * δ (s + v) * δ (s + w) := by
    calc δ s * δ (s + v + w) * δ v * δ w
        = (δ s * (lam * (δ (s + v))⁻¹) * δ (s + v + w) * (lam * (δ (s + w))⁻¹)) *
            (δ (s + v) * δ (s + w) * δ v * δ w) / (lam : ℂ) ^ 2 := by
          field_simp
      _ = (δ 0 * (lam * (δ v)⁻¹) * δ (v + w) * (lam * (δ w)⁻¹)) *
            (δ (s + v) * δ (s + w) * δ v * δ w) / (lam : ℂ) ^ 2 := by rw [h2]
      _ = δ 0 * δ (v + w) * δ (s + v) * δ (s + w) := by
          field_simp
  rw [show δ (s + v + w) / δ 0 * (δ s / δ 0) * (δ v / δ 0 * (δ w / δ 0)) =
      (δ s * δ (s + v + w) * δ v * δ w) / δ 0 ^ 4 by ring, E2]
  field_simp

end SymPlGH.Hardness.Ordinary.Moments
