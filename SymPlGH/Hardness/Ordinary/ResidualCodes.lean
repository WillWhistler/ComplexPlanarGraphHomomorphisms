module

public import SymPlGH.Hardness.Ordinary.ResidualLift
public import SymPlGH.Hardness.Ordinary.ResidualCompare

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code indicators `1_G` and `1_F` are approximable (Section 36)

Section 36 (the projections `P_E` and `P_G`,
normalised Schur power limits of `N` and of `Δ(N)`, and `P_F` and `P_O`),
Lemma 34.3 (`twins Δ(N) = D(F)`, the code `G`), Section 34 (the `G`-class
correlation).

* `classActual_realDiam`: the diamond of a symmetric class actual binary is
  class actual (the physical diamond gadget).
* `NoPump.U_col`, `NoPump.U_normSq`: the hidden tables of a separated chart
  have orthogonal columns and unimodular entries (the absolute values of a
  character of the finite group `(O, *_i)` form a finite subgroup of the
  positive reals).
* `NoPump.normSq_gCorr`: for colours `x, y` and a class `(j, x₂)` of the
  code `G`, the correlation `Σ_{c ∈ (j, x₂)} H(c, x) H̄(c, y)` has squared
  modulus `(h s)² [x, y in one F-class]`.
* `NoPump.realDiam_gInd`: `Δ(1_G) = h 2^e (h s)² 1_F`.
* `approxEven_gInd`: `1_G` is the limit of the Schur powers of `Δ(N)/σ`;
  `approxEven_fIndicator`: `1_F` is the limit of their diamonds, scaled.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  Filter Topology
open scoped BigOperators ComplexConjugate Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The diamond of a symmetric class actual binary is class actual. -/
theorem classActual_realDiam {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : ClassActual P L M)
    (symm : ∀ a b, M b a = M a b) : ClassActual P L (realDiam L.core M) := by
  obtain ⟨T, hT, c, hc, hTM⟩ := hM
  refine ⟨physDiamond P L T, physDiamond_mem_lib hT.1,
    c * ((L.rowSize : ℂ) ^ 2 * L.scale ^ (2 * L.period)), ?_, ?_⟩
  · refine mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ L.scale_ne_zero))
    exact_mod_cast L.rowSize_pos.ne'
  · ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
    rw [res_physDiamond_image hT i j]
    have hTe : ∀ c' d, P.field.complexEmbedding (res P L T c' d) = c * (M c' d : ℂ) := by
      intro c' d
      have := congrFun (congrFun hTM c') d
      simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
        using this
    simp_rw [hTe]
    rw [← complex_diam_eq_real L.core symm i j]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d _ => ?_
    ring

namespace NoPump

/-- Column orthogonality of the hidden tables. -/
theorem U_col (C : SeparatedChart P L X) (j k k' : Fin C.h) :
    ∑ a, C.U j a k * conj (C.U j a k') = if k = k' then (C.h : ℂ) else 0 := by
  have hh : (C.h : ℂ) ≠ 0 := by
    have := C.two_le_h; exact_mod_cast (show C.h ≠ 0 by omega)
  have h1 : ((C.h : ℂ)⁻¹ • C.U j) * (C.U j).conjTranspose = 1 := by
    rw [Matrix.smul_mul, C.U_orth, smul_smul, inv_mul_cancel₀ hh, one_smul]
  have h2 := mul_eq_one_comm.mp h1
  have e := congrFun (congrFun h2 k') k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply] at e
  have hsum : ∑ a, C.U j a k * conj (C.U j a k') =
      C.h * ∑ a, star (C.U j a k') * ((C.h : ℂ)⁻¹ * C.U j a k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def]
    field_simp
  rw [hsum, e]
  by_cases h : k = k'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The hidden tables have unimodular entries. -/
theorem U_normSq (C : SeparatedChart P L X) (j a k : Fin C.h) : Complex.normSq (C.U j a k) = 1 := by
  set f : Fin C.h → ℝ := fun k => Complex.normSq (C.U j a k) with hf
  have hmul : ∀ k k', f (C.mul j k k') = f k * f k' := fun k k' => by
    simp only [hf, C.U_mul, Complex.normSq_mul]
  have hone : f j = 1 := by simp [hf, C.U_one]
  have hpos : ∀ k, 0 < f k := by
    intro k
    obtain ⟨k', hk'⟩ := C.mul_inv j k
    have e := hmul k k'
    rw [hk', hone] at e
    rcases (Complex.normSq_nonneg (C.U j a k)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : f k = 0 := h.symm
      rw [this, zero_mul] at e
      exact one_ne_zero e
  obtain ⟨kM, -, hM⟩ := Finset.exists_max_image Finset.univ f ⟨j, Finset.mem_univ _⟩
  obtain ⟨km, -, hm⟩ := Finset.exists_min_image Finset.univ f ⟨j, Finset.mem_univ _⟩
  have h1 : f kM ≤ 1 := by
    have := hM (C.mul j kM kM) (Finset.mem_univ _)
    rw [hmul] at this
    nlinarith [hpos kM]
  have h2 : 1 ≤ f km := by
    have := hm (C.mul j km km) (Finset.mem_univ _)
    rw [hmul] at this
    nlinarith [hpos km]
  have h3 := hM k (Finset.mem_univ _)
  have h4 := hm k (Finset.mem_univ _)
  show f k = 1
  linarith

/-- A complex number with `conj z · z = 1` has squared modulus one. -/
theorem normSq_of_star_mul {z : ℂ} (hz : star z * z = 1) : Complex.normSq z = 1 := by
  have := Complex.normSq_eq_conj_mul_self (z := z)
  rw [← Complex.star_def, hz] at this
  exact_mod_cast this

/-- Every gauge sign of the chart is real. -/
theorem gauge_conj (C : SeparatedChart P L X) (u : Fin L.order) : conj (C.gauge u) = C.gauge u := by
  rcases C.gauge_sign u with h | h <;> rw [h] <;> simp

/-- Every gauge sign of the chart has unit modulus. -/
theorem gauge_mul_conj (C : SeparatedChart P L X) (u : Fin L.order) :
    C.gauge u * conj (C.gauge u) = 1 := by
  rw [gauge_conj]; rcases C.gauge_sign u with h | h <;> rw [h] <;> norm_num

/-- The separated entry of the core (`SeparatedChart.separated` without
gauges). -/
def sepTerm (C : SeparatedChart P L X) (u v : Fin L.order) : ℂ :=
  C.A (C.label u).1 (C.label v).1 (C.label u).2.1 (C.label v).2.1 *
    C.α (C.label u).1 (C.label v).1 (C.label u).2.2.1 *
    C.α (C.label v).1 (C.label u).1 (C.label v).2.2.1 *
    (-1) ^ (permPairing (C.perm (C.label u).1 (C.label v).1) (C.label u).2.2.1
      (C.label v).2.2.1).val *
    C.U (C.label u).1 (C.label u).2.2.2 (C.label v).1 *
    C.U (C.label v).1 (C.label v).2.2.2 (C.label u).1

/-- The product of a core entry and the conjugate of another in the same row factors through the
    gauge and the separated terms. -/
theorem core_mul_conj (C : SeparatedChart P L X) (c x y : Fin L.order) :
    L.core c x * conj (L.core c y) =
      C.gauge x * conj (C.gauge y) * (sepTerm C c x * conj (sepTerm C c y)) := by
  have hx : L.core c x = C.gauge c * C.gauge x * sepTerm C c x := by
    rw [sepTerm, ← C.separated c x]
    have h1 := gauge_mul_conj C c
    have h2 := gauge_mul_conj C x
    rw [gauge_conj] at h1 h2
    linear_combination (-(L.core c x) * C.gauge x * C.gauge x) * h1 - L.core c x * h2
  have hy : L.core c y = C.gauge c * C.gauge y * sepTerm C c y := by
    rw [sepTerm, ← C.separated c y]
    have h1 := gauge_mul_conj C c
    have h2 := gauge_mul_conj C y
    rw [gauge_conj] at h1 h2
    linear_combination (-(L.core c y) * C.gauge y * C.gauge y) * h1 - L.core c y * h2
  rw [hx, hy, map_mul, map_mul]
  calc C.gauge c * C.gauge x * sepTerm C c x *
        (conj (C.gauge c) * conj (C.gauge y) * conj (sepTerm C c y))
      = (C.gauge c * conj (C.gauge c)) *
          (C.gauge x * conj (C.gauge y) * (sepTerm C c x * conj (sepTerm C c y))) := by ring
    _ = _ := by rw [gauge_mul_conj, one_mul]

/-- The class of a colour in the code `G`: outer and active label. -/
def gKey (C : SeparatedChart P L X) (u : Fin L.order) : Fin C.h × Cube C.e :=
  ((C.label u).1, (C.label u).2.2.1)

/-- The `0/1` indicator of the code `G`. -/
def gInd (C : SeparatedChart P L X) : Matrix (Fin L.order) (Fin L.order) ℝ :=
  fun u v => if gKey C u = gKey C v then 1 else 0

/-- A sum over the fibre of a `G`-key is a sum over the residual and hidden coordinates. -/
theorem sum_gFibre (C : SeparatedChart P L X) (g : Fin L.order → ℂ) (b : Fin C.h × Cube C.e) :
    ∑ c ∈ Finset.univ.filter (fun c => gKey C c = b), g c =
      ∑ p₂ : Fin C.s, ∑ a₂ : Fin C.h, g (C.label.symm (b.1, p₂, b.2, a₂)) := by
  rw [Finset.sum_filter, ← C.label.symm.sum_comp]
  simp only [gKey, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b.1 (fun j _ hj => by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
      fun a _ => ?_
    rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h) hj)
    (by simp)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single b.2 (fun x _ hx => Finset.sum_eq_zero fun a _ => by
    rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.snd h) hx) (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- The `G`-class correlation. -/
def gCorrSum (C : SeparatedChart P L X) (x y : Fin L.order) (b : Fin C.h × Cube C.e) : ℂ :=
  ∑ p₂ : Fin C.s, ∑ a₂ : Fin C.h,
    L.core (C.label.symm (b.1, p₂, b.2, a₂)) x * conj (L.core (C.label.symm (b.1, p₂, b.2, a₂)) y)

/-- The rows of each residual factor are orthogonal with squared norm `s`. -/
theorem a_rowC (C : SeparatedChart P L X) (i j : Fin C.h) (p p' : Fin C.s) :
    ∑ r, C.A i j p r * conj (C.A i j p' r) = if p = p' then (C.s : ℂ) else 0 := by
  have e := congrFun (congrFun (C.A_hadamard i j) p) p'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at e
  rw [show (∑ r, C.A i j p r * conj (C.A i j p' r)) = ∑ r, C.A i j p r * star (C.A i j p' r) from
    rfl, e]
  split_ifs <;> simp

/-- **The `G`-class correlation** (Section 34): squared modulus
`(h s)² [x, y in one F-class]`. -/
theorem normSq_gCorr (C : SeparatedChart P L X) (x y : Fin L.order) (b : Fin C.h × Cube C.e) :
    Complex.normSq (gCorrSum C x y b) =
      if fClass C x = fClass C y then ((C.h * C.s : ℕ) : ℝ) ^ 2 else 0 := by
  obtain ⟨j, x₂⟩ := b
  set i := (C.label x).1
  set i' := (C.label y).1
  set p := (C.label x).2.1
  set p' := (C.label y).2.1
  set Ψ : ℂ := C.α j i x₂ * conj (C.α j i' x₂) *
      (C.α i j (C.label x).2.2.1 * conj (C.α i' j (C.label y).2.2.1)) *
      ((-1) ^ (permPairing (C.perm j i) x₂ (C.label x).2.2.1).val *
        conj ((-1) ^ (permPairing (C.perm j i') x₂ (C.label y).2.2.1).val)) *
      (C.U i (C.label x).2.2.2 j * conj (C.U i' (C.label y).2.2.2 j)) with hΨ
  have hterm : ∀ p₂ a₂, L.core (C.label.symm (j, p₂, x₂, a₂)) x *
      conj (L.core (C.label.symm (j, p₂, x₂, a₂)) y) =
      (C.gauge x * conj (C.gauge y) * Ψ) * (C.A j i p₂ p * conj (C.A j i' p₂ p')) *
        (C.U j a₂ i * conj (C.U j a₂ i')) := by
    intro p₂ a₂
    rw [core_mul_conj C, sepTerm, sepTerm]
    simp only [Equiv.apply_symm_apply, map_mul, hΨ]
    ring
  have hK : gCorrSum C x y (j, x₂) = (C.gauge x * conj (C.gauge y) * Ψ) *
      (∑ p₂, C.A j i p₂ p * conj (C.A j i' p₂ p')) * (∑ a₂, C.U j a₂ i * conj (C.U j a₂ i')) := by
    unfold gCorrSum
    simp only
    simp_rw [hterm]
    set K0 := C.gauge x * conj (C.gauge y) * Ψ
    calc ∑ p₂, ∑ a₂, K0 * (C.A j i p₂ p * conj (C.A j i' p₂ p')) * (C.U j a₂ i * conj (C.U j a₂ i'))
        = ∑ p₂, K0 * (C.A j i p₂ p * conj (C.A j i' p₂ p')) *
            ∑ a₂, C.U j a₂ i * conj (C.U j a₂ i') := by simp_rw [Finset.mul_sum]
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hunit : Complex.normSq (C.gauge x * conj (C.gauge y) * Ψ) = 1 := by
    have hg : ∀ u, Complex.normSq (C.gauge u) = 1 := fun u => by
      rcases C.gauge_sign u with h | h <;> rw [h] <;> simp
    have hα : ∀ a b z, Complex.normSq (C.α a b z) = 1 := fun a b z =>
      normSq_of_star_mul (C.α_unimodular a b z)
    have hs : ∀ k : ℕ, Complex.normSq ((-1 : ℂ) ^ k) = 1 := fun k => by
      rw [map_pow]; simp
    simp only [hΨ, Complex.normSq_mul, Complex.normSq_conj, hg, hα, hs, U_normSq]
    norm_num
  rw [hK, Complex.normSq_mul, Complex.normSq_mul, hunit, one_mul, U_col]
  by_cases hi : i = i'
  · rw [ite_eq_left hi]
    have hA : ∑ p₂, C.A j i p₂ p * conj (C.A j i' p₂ p') = if p = p' then (C.s : ℂ) else 0 := by
      rw [← hi, C.A_transpose i j]
      simp only [Matrix.transpose_apply]
      exact a_rowC C i j p p'
    rw [hA]
    by_cases hp : p = p'
    · rw [ite_eq_left hp, ite_eq_left (by simp [fClass, i, i', p, p'] at hi hp ⊢; exact ⟨hi, hp⟩)]
      rw [Complex.normSq_natCast, Complex.normSq_natCast]
      push_cast; ring
    · rw [ite_eq_right hp, ite_eq_right (by
        intro h; simp only [fClass, Prod.mk.injEq] at h; exact hp h.2)]
      simp
  · rw [ite_eq_right hi, ite_eq_right (by intro h; simp only [fClass, Prod.mk.injEq] at h; exact hi h.1)]
    simp

/-- A double sum over pairs with one key is a sum of squared moduli of fibre
sums. -/
theorem sum_key_eq {n β : Type} [Fintype n] [Fintype β] [DecidableEq β] (key : n → β) (w : n → ℂ) :
    ∑ c, ∑ d, (if key c = key d then (1 : ℝ) else 0) * (w c * conj (w d)).re =
      ∑ b, Complex.normSq (∑ c ∈ Finset.univ.filter (fun c => key c = b), w c) := by
  have rhs : ∀ b, Complex.normSq (∑ c ∈ Finset.univ.filter (fun c => key c = b), w c) =
      ∑ c ∈ Finset.univ.filter (fun c => key c = b),
        ∑ d ∈ Finset.univ.filter (fun d => key d = b), (w c * conj (w d)).re := by
    intro b
    have hn : ∀ z : ℂ, Complex.normSq z = (z * conj z).re := fun z => by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [hn, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun c _ => Complex.re_sum _ _
  have lhs : ∀ c, ∑ d, (if key c = key d then (1 : ℝ) else 0) * (w c * conj (w d)).re =
      ∑ d ∈ Finset.univ.filter (fun d => key d = key c), (w c * conj (w d)).re := by
    intro c
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : key c = key d
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [lhs, rhs]
  rw [← Finset.sum_fiberwise Finset.univ key]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c hc => ?_
  rw [(Finset.mem_filter.mp hc).2]

/-- **`Δ(1_G) = h 2^e (h s)² 1_F`** (Lemma 34.3). -/
theorem realDiam_gInd (C : SeparatedChart P L X) (x y : Fin L.order) :
    realDiam L.core (gInd C) x y = if fClass C x = fClass C y then
      ((C.h * 2 ^ C.e : ℕ) : ℝ) * ((C.h * C.s : ℕ) : ℝ) ^ 2 else 0 := by
  unfold realDiam
  simp only [gInd]
  rw [sum_key_eq (gKey C) (diamW L.core x y)]
  have hb : ∀ b, (∑ c ∈ Finset.univ.filter (fun c => gKey C c = b), diamW L.core x y c) =
      gCorrSum C x y b := fun b => by
    rw [sum_gFibre]; rfl
  simp_rw [hb, normSq_gCorr]
  rw [Finset.sum_const, Finset.card_univ]
  split_ifs
  · simp only [Fintype.card_prod, Fintype.card_fin, Cube, Fintype.card_fun, ZMod.card,
      nsmul_eq_mul]
  · simp

/-- **Approximants of `1_G`**: the Schur powers of `Δ(N)/σ`. -/
theorem gInd_approximants (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) :
    ∃ A : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ, (∀ k, ClassActual P L (A k)) ∧
      (∀ k a b, A k b a = A k a b) ∧
      ∀ u v, Tendsto (fun k => A k u v) atTop (𝓝 (gInd C u v)) := by
  have hp := hX.1
  have nnX := hp.1.1
  obtain ⟨psdX, -⟩ := hp.1.2
  obtain ⟨hD, -⟩ := classActualPump_realDiam nh hp
  set Δ := realDiam L.core X with hΔ
  set σ := ∑ c, ∑ d, X c d with hσdef
  let u0 : Fin L.order := ⟨0, L.order_pos⟩
  have hσ : 0 < σ := by
    have h1 : X u0 u0 ≤ ∑ d, X u0 d := Finset.single_le_sum (fun d _ => nnX u0 d) (Finset.mem_univ u0)
    have h2 : ∑ d, X u0 d ≤ σ := Finset.single_le_sum (f := fun c => ∑ d, X c d)
      (fun c _ => Finset.sum_nonneg fun d _ => nnX c d) (Finset.mem_univ u0)
    have h3 : X u0 u0 = C.scale := pump_diag C u0
    linarith [C.scale_pos]
  have diag : ∀ u, Δ u u = σ := fun u => diam_diag core_unimodular X u
  have psdΔ : Δ.PosSemidef := diam_posSemidef nnX
  set Dh : Matrix (Fin L.order) (Fin L.order) ℝ := σ⁻¹ • Δ with hDh
  have Dh_nn : ∀ u v, 0 ≤ Dh u v := fun u v => by
    rw [hDh, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hσ.le) (diam_nonneg psdX u v)
  have Dh_le : ∀ u v, Dh u v ≤ 1 := fun u v => by
    rw [hDh, Matrix.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hσ, mul_one]
    exact psd_entry_le psdΔ hσ.le (fun a => Or.inr (diag a)) u v
  have Dh_one : ∀ u v, Dh u v = 1 ↔ gKey C u = gKey C v := fun u v => by
    rw [hDh, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_one₀ hσ.ne', eq_comm, ← diag u,
      C.diam_entry u v, gKey, gKey, Prod.mk.injEq]
  have Dh_act : ClassActual P L Dh := ClassActual.smul hD.2 (inv_ne_zero hσ.ne')
  refine ⟨fun k => Matrix.of fun u v => Dh u v ^ (k + 1), fun k => ?_, fun k a b => ?_,
    fun u v => ?_⟩
  · show ClassActual P L (Matrix.of fun u v => Dh u v ^ (k + 1))
    induction k with
    | zero => convert Dh_act using 1; ext; simp
    | succ k ih =>
      have e : (Matrix.of fun u v => Dh u v ^ (k + 1 + 1)) =
          (Matrix.of fun u v => Dh u v ^ (k + 1)) ⊙ Dh := by
        ext u v; simp [Matrix.hadamard_apply, pow_succ]
      rw [e]; exact ClassActual.hadamard ih Dh_act
  · simp only [Matrix.of_apply, hDh, Matrix.smul_apply, smul_eq_mul, hΔ, diam_symm]
  · simp only [Matrix.of_apply, gInd]
    by_cases h : gKey C u = gKey C v
    · rw [ite_eq_left h, (Dh_one u v).mpr h]
      simp only [one_pow]; exact tendsto_const_nhds
    · rw [ite_eq_right h]
      have hlt : Dh u v < 1 := lt_of_le_of_ne (Dh_le u v) (fun e => h ((Dh_one u v).mp e))
      exact (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one (Dh_nn u v) hlt)

end NoPump

open NoPump

/-- **`1_G` is approximable** (Section 36: `P_G`, a normalised Schur power
limit of `Δ(N)`). -/
theorem approxEven_gInd (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) :
    (fun x : Fin 2 → Fin L.order => ((gInd C (x 0) (x 1) : ℝ) : ℂ)) ∈ ApproxEven P L 2 := by
  obtain ⟨A, hA, -, lim⟩ := gInd_approximants nh hX C
  exact ApproxEven.of_tendsto (fun k => ApproxEven.classActual (hA k))
    (fun x => (Complex.continuous_ofReal.tendsto _).comp (lim _ _))

/-- **`1_F` is approximable** (Section 36: `P_F`): the limit of the diamonds of
the approximants of `1_G`, scaled by `(h 2^e (h s)²)⁻¹`. -/
theorem approxEven_fIndicator (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) :
    (fun x : Fin 2 → Fin L.order => fIndicator C (x 0) (x 1)) ∈ ApproxEven P L 2 := by
  obtain ⟨A, hA, symm, lim⟩ := gInd_approximants nh hX C
  have hΔ : ∀ k, ClassActual P L (realDiam L.core (A k)) := fun k =>
    classActual_realDiam (hA k) (symm k)
  have limΔ : ∀ u v, Tendsto (fun k => realDiam L.core (A k) u v) atTop
      (𝓝 (realDiam L.core (gInd C) u v)) := by
    intro u v
    unfold realDiam
    exact tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ =>
      (lim c d).mul_const _
  have h1 : (fun x : Fin 2 → Fin L.order => ((realDiam L.core (gInd C) (x 0) (x 1) : ℝ) : ℂ)) ∈
      ApproxEven P L 2 :=
    ApproxEven.of_tendsto (fun k => ApproxEven.classActual (hΔ k))
      (fun x => (Complex.continuous_ofReal.tendsto _).comp (limΔ _ _))
  set κ : ℝ := ((C.h * 2 ^ C.e : ℕ) : ℝ) * ((C.h * C.s : ℕ) : ℝ) ^ 2 with hκ
  have hκ0 : κ ≠ 0 := by
    have : 0 < C.h := by have := C.two_le_h; omega
    have : 0 < C.h * C.s := Nat.mul_pos this C.s_pos
    have : 0 < C.h * 2 ^ C.e := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    rw [hκ]; positivity
  refine ApproxEven.congr (ApproxEven.smul h1 ((κ : ℂ)⁻¹)) fun x => ?_
  rw [realDiam_gInd]
  unfold fIndicator
  split_ifs
  · rw [← hκ]; exact inv_mul_cancel₀ (by exact_mod_cast hκ0)
  · simp

end SymPlGH.Hardness.Ordinary
