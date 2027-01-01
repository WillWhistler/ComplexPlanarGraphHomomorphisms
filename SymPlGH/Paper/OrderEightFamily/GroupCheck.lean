module

public import SymPlGH.Paper.OrderEightFamily.TorsionGauss
public import SymPlGH.Paper.QuadraticPhaseClosure

/-!
# A finite test for the form (Q) and for group type

A function `m` on a finite abelian group with values in `ℤ[i]` is a quadratic mark (of the form
(Q)) if it vanishes, or if for a point `a₀` of its support the support is `a₀ + K` for a
subgroup `K`, all nonzero values have one absolute value, and the second differences of `m` on
`a₀ + K`, cleared of denominators, do not depend on the base point. `QMarkTest` is this test;
`isQuadraticMark_of_test` proves it sufficient.

`isOfGroupType_of_test` gives group type of `D K D`, with `K` the matrix of a symmetric unit
bicharacter `β` of `Γ` read on the twin classes `a`, from the test on the moments of degree
`0, 1, 2, 3` of the phases `D`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper.QuadraticPhase
open scoped ComplexConjugate

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- The test at one base point `a₀` of the support. -/
def QMarkAt (m : Γ → GaussianInt) (a₀ : Γ) : Prop :=
  (∀ u v, m (a₀ + u) ≠ 0 → m (a₀ + v) ≠ 0 → m (a₀ + (u + v)) ≠ 0) ∧
  (∀ u, m (a₀ + u) ≠ 0 → m (a₀ + -u) ≠ 0) ∧
  (∀ u, m (a₀ + u) ≠ 0 → (m (a₀ + u)).norm = (m a₀).norm) ∧
  ∀ c u v, m (a₀ + c) ≠ 0 → m (a₀ + u) ≠ 0 → m (a₀ + v) ≠ 0 →
    m (a₀ + c + u + v) * m (a₀ + c) * (m (a₀ + u) * m (a₀ + v)) =
      m (a₀ + u + v) * m a₀ * (m (a₀ + c + u) * m (a₀ + c + v))

instance (m : Γ → GaussianInt) (a₀ : Γ) : Decidable (QMarkAt m a₀) := by
  unfold QMarkAt; infer_instance

/-- The test: `m` vanishes, or it passes at a point of its support. -/
def QMarkTest (m : Γ → GaussianInt) : Prop := (∀ g, m g = 0) ∨ ∃ a₀, m a₀ ≠ 0 ∧ QMarkAt m a₀

instance (m : Γ → GaussianInt) : Decidable (QMarkTest m) := by unfold QMarkTest; infer_instance

theorem gauss_norm_eq_iff {u v : GaussianInt} : u.norm = v.norm ↔ ‖(u : ℂ)‖ = ‖(v : ℂ)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, ← GaussianInt.intCast_real_norm]
  exact_mod_cast Iff.rfl

omit [Fintype Γ] [DecidableEq Γ] in
theorem isQuadraticMark_of_test {m : Γ → GaussianInt} (h : QMarkTest m) :
    IsQuadraticMark (fun g => (m g : ℂ)) := by
  rcases h with h0 | ⟨a₀, ha₀, hadd, hneg, hnorm, hsec⟩
  · left; funext g; simp [h0 g]
  have hzero : m (a₀ + 0) ≠ 0 := by rwa [add_zero]
  let K : AddSubgroup Γ :=
    { carrier := {u | m (a₀ + u) ≠ 0}
      add_mem' := fun {u v} hu hv => hadd u v hu hv
      zero_mem' := hzero
      neg_mem' := fun {u} hu => hneg u hu }
  have hc : (m a₀ : ℂ) ≠ 0 := by rwa [Ne, GaussianInt.toComplex_eq_zero]
  have hK : ∀ u, u ∈ K ↔ m (a₀ + u) ≠ 0 := fun _ => Iff.rfl
  have hKc : ∀ u ∈ K, (m (a₀ + u) : ℂ) ≠ 0 := fun u hu => by
    rwa [Ne, GaussianInt.toComplex_eq_zero]
  right
  refine ⟨K, a₀, m a₀, fun g => (m g : ℂ) / m a₀, hc, ⟨fun u hu => ?_, ?_⟩, fun u _ => ?_,
    fun a ha => ?_⟩
  · rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hc)]
    exact gauss_norm_eq_iff.mp (hnorm u hu)
  · intro c hc' u hu v hv
    have e1 := hsec c u v hc' hu hv
    have e1' : (m (a₀ + c + u + v) : ℂ) * m (a₀ + c) * (m (a₀ + u) * m (a₀ + v)) =
        m (a₀ + u + v) * m a₀ * (m (a₀ + c + u) * m (a₀ + c + v)) := by
      have := congrArg GaussianInt.toComplex e1
      simpa only [map_mul] using this
    have h1 : (m (a₀ + c + u) : ℂ) ≠ 0 := by
      have := hKc (c + u) (K.add_mem hc' hu); rwa [← add_assoc] at this
    have h2 : (m (a₀ + c + v) : ℂ) ≠ 0 := by
      have := hKc (c + v) (K.add_mem hc' hv); rwa [← add_assoc] at this
    have h3 := hKc u hu
    have h4 := hKc v hv
    simp only [secondDiff]
    field_simp
    linear_combination e1'
  · field_simp
  · have : m (a₀ + (a - a₀)) = 0 := by
      by_contra hne; exact ha ((hK _).mpr hne)
    rw [add_sub_cancel] at this
    simp [this]

/-! ### Powers of `i` -/

theorem gpow_add (a b : ZMod 4) : gpow (a + b) = gpow a * gpow b := by
  revert a b; decide

theorem gpow_neg (a : ZMod 4) : gpow (-a) = star (gpow a) := by
  revert a; decide

theorem cpow_add (a b : ZMod 4) : cpow (a + b) = cpow a * cpow b := by
  rw [cpow_eq_gpow, cpow_eq_gpow, cpow_eq_gpow, gpow_add, map_mul]

theorem conj_cpow (a : ZMod 4) : conj (cpow a) = cpow (-a) := by
  rw [cpow_eq_gpow, cpow_eq_gpow, gpow_neg, GaussianInt.toComplex_star]

theorem cpow_natCast_mul (d : ℕ) (a : ZMod 4) : cpow ((d : ZMod 4) * a) = cpow a ^ d := by
  induction d with
  | zero => simp [cpow]
  | succ d ih => rw [Nat.cast_succ, add_mul, one_mul, cpow_add, ih, pow_succ]

theorem cpow_pow_four (a : ZMod 4) : cpow a ^ 4 = 1 := by
  rw [← cpow_natCast_mul]
  have : ((4 : ℕ) : ZMod 4) * a = 0 := by
    rw [show ((4 : ℕ) : ZMod 4) = 0 from rfl, zero_mul]
  rw [this]; simp [cpow]

theorem norm_cpow (a : ZMod 4) : ‖cpow a‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (cpow_pow_four a) (by norm_num)

/-! ### Group type from the test on the moments -/

/-- The moment of degree `k` of the phases `i ^ δ` on the twin classes `a`, in `ℤ[i]`. -/
def gaussMoment {n : ℕ} (a : Fin n → Γ) (δ : Fin n → ZMod 4) (k : ℕ) (γ : Γ) : GaussianInt :=
  (List.ofFn fun x => if a x = γ then gpow ((k : ZMod 4) * δ x) else 0).sum

omit [AddCommGroup Γ] [Fintype Γ] in
open scoped Classical in
theorem twinMoment_eq {n : ℕ} (a : Fin n → Γ) (δ : Fin n → ZMod 4) (d : ℕ) (γ : Γ) :
    twinMoment a (fun x => cpow (δ x)) d γ = (gaussMoment a δ (d % 4) γ : ℂ) := by
  simp only [twinMoment, gaussMoment, List.sum_ofFn, map_sum, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext; simp) fun x _ => ?_
  rw [← cpow_eq_gpow, ← cpow_natCast_mul]
  congr 1
  congr 1
  exact (ZMod.natCast_mod d 4).symm

/-- **Group type from a finite test.** Let `a` map the colours onto `Γ`, `E` be an additive,
symmetric exponent form on `Γ` whose matrix `i ^ E` is Hadamard, and the core exponents be
`E (a x) (a y)`. If the moments of degree `0` to `3` of `i ^ δ` pass the test of the form (Q),
then `D K D`, `D = diag (i ^ δ)`, is of group type. -/
theorem isOfGroupType_of_test {n : ℕ} (a : Fin n → Γ) (ha : Function.Surjective a)
    (E : Γ → Γ → ZMod 4) (hadd : ∀ u u' v, E (u + u') v = E u v + E u' v)
    (hsymm : ∀ u v, E u v = E v u)
    (hhad : ∀ u v, ∑ w, gpow (E u w - E v w) = if u = v then (Fintype.card Γ : GaussianInt) else 0)
    (δ : Fin n → ZMod 4) (hq : ∀ k < 4, QMarkTest (gaussMoment a δ k)) :
    IsOfGroupType (ofExponents fun x y => δ x + δ y + E (a x) (a y)) := by
  refine ⟨Γ, inferInstance, inferInstance, a, fun x => cpow (δ x), 4, fun u v => cpow (E u v), 1,
    ha, by norm_num, fun y => cpow_pow_four _, ?_, fun u v => by simp only [hsymm u v], ?_, ?_, ?_⟩
  · refine ⟨fun u v => norm_cpow _, fun u u' v => by rw [hadd, cpow_add],
      fun u v v' => by rw [hsymm, hadd, cpow_add, hsymm v u, hsymm v' u]⟩
  · intro u v
    have h := congrArg GaussianInt.toComplex (hhad u v)
    simp only [map_sum, ← cpow_eq_gpow, sub_eq_add_neg, cpow_add, ← conj_cpow] at h
    rw [h]
    split_ifs <;> simp
  · intro d
    have : (fun γ => twinMoment a (fun x => cpow (δ x)) d γ) =
        fun γ => (gaussMoment a δ (d % 4) γ : ℂ) := funext (twinMoment_eq a δ d)
    rw [show twinMoment a (fun x => cpow (δ x)) d = _ from this]
    exact isQuadraticMark_of_test (hq _ (Nat.mod_lt _ (by norm_num)))
  · intro y z
    simp only [ofExponents, cpow_add, one_mul]

/-! ### The test on codes -/

section Codes

variable {k : ℕ} (add : Fin k → Fin k → Fin k) (neg : Fin k → Fin k)

/-- The test at a base point, on a group given by codes `Fin k` with an addition table. -/
def QMarkAtF (v : Fin k → GaussianInt) (a₀ : Fin k) : Prop :=
  (∀ u w, v (add a₀ u) ≠ 0 → v (add a₀ w) ≠ 0 → v (add a₀ (add u w)) ≠ 0) ∧
  (∀ u, v (add a₀ u) ≠ 0 → v (add a₀ (neg u)) ≠ 0) ∧
  (∀ u, v (add a₀ u) ≠ 0 → (v (add a₀ u)).norm = (v a₀).norm) ∧
  ∀ c u w, v (add a₀ c) ≠ 0 → v (add a₀ u) ≠ 0 → v (add a₀ w) ≠ 0 →
    v (add (add (add a₀ c) u) w) * v (add a₀ c) * (v (add a₀ u) * v (add a₀ w)) =
      v (add (add a₀ u) w) * v a₀ * (v (add (add a₀ c) u) * v (add (add a₀ c) w))

instance (v : Fin k → GaussianInt) (a₀ : Fin k) : Decidable (QMarkAtF add neg v a₀) := by
  unfold QMarkAtF; infer_instance

/-- The test on codes. -/
def QMarkTestF (v : Fin k → GaussianInt) : Prop :=
  (∀ i, v i = 0) ∨ ∃ a₀, v a₀ ≠ 0 ∧ QMarkAtF add neg v a₀

instance (v : Fin k → GaussianInt) : Decidable (QMarkTestF add neg v) := by
  unfold QMarkTestF; infer_instance

omit [Fintype Γ] [DecidableEq Γ] in
theorem qMarkTest_of_codes (e : Fin k ≃ Γ) (hadd : ∀ i j, e (add i j) = e i + e j)
    (hneg : ∀ i, e (neg i) = -e i) {m : Γ → GaussianInt} (h : QMarkTestF add neg (m ∘ e)) :
    QMarkTest m := by
  have hadd' : ∀ g h : Γ, g + h = e (add (e.symm g) (e.symm h)) := fun g h => by simp [hadd]
  have hneg' : ∀ g : Γ, -g = e (neg (e.symm g)) := fun g => by simp [hneg]
  rcases h with h0 | ⟨a₀, ha₀, h1, h2, h3, h4⟩
  · left; intro g; simpa using h0 (e.symm g)
  · right
    refine ⟨e a₀, ha₀, fun u w hu hw => ?_, fun u hu => ?_, fun u hu => ?_,
      fun c u w hc hu hw => ?_⟩
    · have := h1 (e.symm u) (e.symm w)
      simp only [Function.comp_apply, hadd, Equiv.apply_symm_apply] at this
      exact this hu hw
    · have := h2 (e.symm u)
      simp only [Function.comp_apply, hadd, hneg, Equiv.apply_symm_apply] at this
      exact this hu
    · have := h3 (e.symm u)
      simp only [Function.comp_apply, hadd, Equiv.apply_symm_apply] at this
      exact this hu
    · have := h4 (e.symm c) (e.symm u) (e.symm w)
      simp only [Function.comp_apply, hadd, Equiv.apply_symm_apply] at this
      exact this hc hu hw

end Codes

/-! ### The test by phases -/

/-- The exponent `p` with `x = i ^ p r`, if there is one (else `0`). -/
def phOf (r x : GaussianInt) : ZMod 4 :=
  if x = ⟨-r.im, r.re⟩ then 1 else if x = -r then 2 else if x = ⟨r.im, -r.re⟩ then 3 else 0

/-- The test by phases at a base point: the support is a coset of a subgroup, every value on it is
`i ^ p` times the value at the base point, and the exponents `p` have constant second
differences. -/
def QMarkAtE (m : Γ → GaussianInt) (a₀ : Γ) : Prop :=
  (∀ u v, m (a₀ + u) ≠ 0 → m (a₀ + v) ≠ 0 → m (a₀ + (u + v)) ≠ 0) ∧
  (∀ u, m (a₀ + u) ≠ 0 → m (a₀ + -u) ≠ 0) ∧
  (∀ u, m (a₀ + u) ≠ 0 → m (a₀ + u) = gpow (phOf (m a₀) (m (a₀ + u))) * m a₀) ∧
  ∀ c u v, m (a₀ + c) ≠ 0 → m (a₀ + u) ≠ 0 → m (a₀ + v) ≠ 0 →
    phOf (m a₀) (m (a₀ + c + u + v)) + phOf (m a₀) (m (a₀ + c)) +
        (phOf (m a₀) (m (a₀ + u)) + phOf (m a₀) (m (a₀ + v))) =
      phOf (m a₀) (m (a₀ + u + v)) + phOf (m a₀) (m a₀) +
        (phOf (m a₀) (m (a₀ + c + u)) + phOf (m a₀) (m (a₀ + c + v)))

theorem norm_gpow_mul (p : ZMod 4) (r : GaussianInt) : (gpow p * r).norm = r.norm := by
  rw [Zsqrtd.norm_mul]
  have : (gpow p).norm = 1 := by revert p; decide
  rw [this, one_mul]

omit [Fintype Γ] [DecidableEq Γ] in
theorem qMarkAt_of_E {m : Γ → GaussianInt} {a₀ : Γ} (h : QMarkAtE m a₀) : QMarkAt m a₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun u hu => by rw [h3 u hu, norm_gpow_mul], fun c u v hc hu hv => ?_⟩
  have e4 := h4 c u v hc hu hv
  set ph := fun x => phOf (m a₀) (m x)
  have hm : ∀ x, m (a₀ + x) ≠ 0 → m (a₀ + x) = gpow (ph (a₀ + x)) * m a₀ := h3
  have z0 : m (a₀ + 0) ≠ 0 := by
    have := h1 c (-c) hc (h2 c hc); rwa [add_neg_cancel] at this
  have hcu : m (a₀ + (c + u)) ≠ 0 := h1 c u hc hu
  have hcv : m (a₀ + (c + v)) ≠ 0 := h1 c v hc hv
  have huv : m (a₀ + (u + v)) ≠ 0 := h1 u v hu hv
  have hcuv : m (a₀ + (c + u + v)) ≠ 0 := h1 (c + u) v hcu hv
  rw [add_assoc a₀ c u, add_assoc a₀ (c + u) v, add_assoc a₀ u v, add_assoc a₀ c v]
  rw [add_assoc a₀ c u, add_assoc a₀ (c + u) v, add_assoc a₀ u v, add_assoc a₀ c v] at e4
  have ha0 : m a₀ = gpow (ph (a₀ + 0)) * m a₀ := by
    have := hm 0 z0; rw [add_zero] at this ⊢; exact this
  rw [hm _ hcuv, hm _ hc, hm _ hu, hm _ hv, hm _ huv, hm _ hcu, hm _ hcv]
  have hr : m a₀ ≠ 0 := by simpa using z0
  have hp0 : gpow (ph (a₀ + 0)) = 1 := by
    have := ha0; nth_rewrite 1 [← one_mul (m a₀)] at this
    exact (mul_right_cancel₀ hr this).symm
  have e4' : ph (a₀ + (c + u + v)) + ph (a₀ + c) + (ph (a₀ + u) + ph (a₀ + v)) =
      ph (a₀ + (u + v)) + ph (a₀ + 0) + (ph (a₀ + (c + u)) + ph (a₀ + (c + v))) := by
    simpa only [ph, add_zero] using e4
  have key : ∀ a b c d : ZMod 4, gpow a * m a₀ * (gpow b * m a₀) *
      (gpow c * m a₀ * (gpow d * m a₀)) = gpow (a + b + (c + d)) * m a₀ ^ 4 := by
    intro a b c d; simp only [gpow_add]; ring
  have key2 : ∀ a c d : ZMod 4, gpow a * m a₀ * m a₀ * (gpow c * m a₀ * (gpow d * m a₀)) =
      gpow (a + ph (a₀ + 0) + (c + d)) * m a₀ ^ 4 := by
    intro a c d; simp only [gpow_add, hp0]; ring
  rw [key, key2, e4']

/-- The test by phases. -/
def QMarkTestE (m : Γ → GaussianInt) : Prop := (∀ g, m g = 0) ∨ ∃ a₀, m a₀ ≠ 0 ∧ QMarkAtE m a₀

omit [Fintype Γ] [DecidableEq Γ] in
theorem qMarkTest_of_E {m : Γ → GaussianInt} (h : QMarkTestE m) : QMarkTest m := by
  rcases h with h | ⟨a₀, ha, hE⟩
  · exact Or.inl h
  · exact Or.inr ⟨a₀, ha, qMarkAt_of_E hE⟩

section CodesE

variable {k : ℕ} (add : Fin k → Fin k → Fin k) (neg : Fin k → Fin k)

/-- The phase exponents of `v` relative to `v a₀`, read from their list, computed once. -/
def phM (v : Fin k → GaussianInt) (a₀ x : Fin k) : ZMod 4 :=
  (List.ofFn fun i => phOf (v a₀) (v i)).getD x.val 0

theorem phM_eq (v : Fin k → GaussianInt) (a₀ x : Fin k) : phM v a₀ x = phOf (v a₀) (v x) := by
  simp [phM, List.getD_eq_getElem?_getD]

/-- The test by phases on codes. -/
def QMarkAtEF (v : Fin k → GaussianInt) (a₀ : Fin k) : Prop :=
  (∀ u w, v (add a₀ u) ≠ 0 → v (add a₀ w) ≠ 0 → v (add a₀ (add u w)) ≠ 0) ∧
  (∀ u, v (add a₀ u) ≠ 0 → v (add a₀ (neg u)) ≠ 0) ∧
  (∀ u, v (add a₀ u) ≠ 0 → v (add a₀ u) = gpow (phM v a₀ (add a₀ u)) * v a₀) ∧
  ∀ c u w, v (add a₀ c) ≠ 0 → v (add a₀ u) ≠ 0 → v (add a₀ w) ≠ 0 →
    phM v a₀ (add (add (add a₀ c) u) w) + phM v a₀ (add a₀ c) +
        (phM v a₀ (add a₀ u) + phM v a₀ (add a₀ w)) =
      phM v a₀ (add (add a₀ u) w) + phM v a₀ a₀ +
        (phM v a₀ (add (add a₀ c) u) + phM v a₀ (add (add a₀ c) w))

instance (v : Fin k → GaussianInt) (a₀ : Fin k) : Decidable (QMarkAtEF add neg v a₀) := by
  unfold QMarkAtEF; infer_instance

def QMarkTestEF (v : Fin k → GaussianInt) : Prop :=
  (∀ i, v i = 0) ∨ ∃ a₀, v a₀ ≠ 0 ∧ QMarkAtEF add neg v a₀

instance (v : Fin k → GaussianInt) : Decidable (QMarkTestEF add neg v) := by
  unfold QMarkTestEF; infer_instance

omit [Fintype Γ] [DecidableEq Γ] in
theorem qMarkTest_of_codesE (e : Fin k ≃ Γ) (hadd : ∀ i j, e (add i j) = e i + e j)
    (hneg : ∀ i, e (neg i) = -e i) {m : Γ → GaussianInt} (h : QMarkTestEF add neg (m ∘ e)) :
    QMarkTest m := by
  refine qMarkTest_of_E ?_
  rcases h with h0 | ⟨a₀, ha₀, h1, h2, h3, h4⟩
  · left; intro g; simpa using h0 (e.symm g)
  · simp only [phM_eq] at h3 h4
    right
    refine ⟨e a₀, ha₀, fun u w hu hw => ?_, fun u hu => ?_, fun u hu => ?_,
      fun c u w hc hu hw => ?_⟩
    · have := h1 (e.symm u) (e.symm w)
      simp only [Function.comp_apply, hadd, Equiv.apply_symm_apply] at this
      exact this hu hw
    · have := h2 (e.symm u)
      simp only [Function.comp_apply, hadd, hneg, Equiv.apply_symm_apply] at this
      exact this hu
    · have := h3 (e.symm u)
      simp only [Function.comp_apply, hadd, Equiv.apply_symm_apply] at this
      exact this hu
    · have := h4 (e.symm c) (e.symm u) (e.symm w)
      simp only [Function.comp_apply, hadd, Equiv.apply_symm_apply] at this
      exact this hc hu hw

end CodesE

/-! ### Moments of degree zero and three -/

omit [Fintype Γ] [DecidableEq Γ] in
theorem qMarkTest_const {c : GaussianInt} (hc : c ≠ 0) : QMarkTest (fun _ : Γ => c) :=
  Or.inr ⟨0, hc, fun _ _ _ _ => hc, fun _ _ => hc, fun _ _ => rfl, fun _ _ _ _ _ _ => by ring⟩

omit [Fintype Γ] [DecidableEq Γ] in
theorem qMarkTest_star {m : Γ → GaussianInt} (h : QMarkTest m) : QMarkTest fun g => star (m g) := by
  have hs : ∀ z : GaussianInt, star z = 0 ↔ z = 0 := fun z => star_eq_zero
  rcases h with h0 | ⟨a₀, ha, h1, h2, h3, h4⟩
  · left; intro g; simp [h0 g]
  · right
    refine ⟨a₀, by simpa [hs] using ha, fun u v hu hv => ?_, fun u hu => ?_, fun u hu => ?_,
      fun c u v hc hu hv => ?_⟩
    · simpa [hs] using h1 u v (by simpa [hs] using hu) (by simpa [hs] using hv)
    · simpa [hs] using h2 u (by simpa [hs] using hu)
    · rw [Zsqrtd.norm_conj, Zsqrtd.norm_conj]; exact h3 u (by simpa [hs] using hu)
    · have := h4 c u v (by simpa [hs] using hc) (by simpa [hs] using hu) (by simpa [hs] using hv)
      simpa only [star_mul'] using congrArg star this

theorem gpow_three_mul (e : ZMod 4) : gpow ((3 : ℕ) * e) = star (gpow ((1 : ℕ) * e)) := by
  revert e; decide

omit [AddCommGroup Γ] [Fintype Γ] in
theorem gaussMoment_three {n : ℕ} (a : Fin n → Γ) (δ : Fin n → ZMod 4) :
    gaussMoment a δ 3 = fun γ => star (gaussMoment a δ 1 γ) := by
  funext γ
  simp only [gaussMoment, List.sum_ofFn]
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact gpow_three_mul _
  · simp

/-- **Group type from tests on the moments of degree one and two.** As `isOfGroupType_of_test`,
with the moment of degree `0` constant and nonzero, and the moment of degree `3` the conjugate of
the moment of degree `1`. -/
theorem isOfGroupType_of_tests {n : ℕ} (a : Fin n → Γ) (ha : Function.Surjective a)
    (E : Γ → Γ → ZMod 4) (hadd : ∀ u u' v, E (u + u') v = E u v + E u' v)
    (hsymm : ∀ u v, E u v = E v u)
    (hhad : ∀ u v, ∑ w, gpow (E u w - E v w) = if u = v then (Fintype.card Γ : GaussianInt) else 0)
    {c : GaussianInt} (hc : c ≠ 0) (hsize : ∀ γ, gaussMoment a (fun _ => 0) 0 γ = c)
    (δ : Fin n → ZMod 4) (h1 : QMarkTest (gaussMoment a δ 1)) (h2 : QMarkTest (gaussMoment a δ 2)) :
    IsOfGroupType (ofExponents fun x y => δ x + δ y + E (a x) (a y)) := by
  refine isOfGroupType_of_test a ha E hadd hsymm hhad δ fun k hk => ?_
  interval_cases k
  · have : gaussMoment a δ 0 = fun _ => c := by
      funext γ; rw [← hsize γ]; simp [gaussMoment]
    rw [this]; exact qMarkTest_const hc
  · exact h1
  · exact h2
  · rw [gaussMoment_three]; exact qMarkTest_star h1

end SymPlGH.Paper.OrderEightFamily
