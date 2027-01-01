module

public import SymPlGH.Evaluation.Odd.Record.ComplexMinimalIdempotent
public import SymPlGH.Core.ProjectiveFrame

/-!
# Available projections and the root of the record datum

See Section 15.

The reference of a complex record datum carries an actuality predicate `Act` on its elements: an element is actual
when a nonzero multiple of it is an actual state of the reference (in the frame, a member of the bank on the
reference cable). A projection is available when it is a central idempotent which is zero or actual (`AvailableProj`).
With the unit actual, a minimal nonzero available projection exists (`exists_minimalAvailableProj`): the one of least
rank among the nonzero ones. If actual elements are closed under products (up to zero) and nonzero scalars and lie on
finitely many rays, the powers rule of Lemma 15.17 holds: for a positive actual central `z` (the product of the
adjoint of an element `w` with `w`), `z h` is a multiple of `h` (`exists_prod_minimalAvailableProj_eq_smul`); its powers
lie on finitely many rays, so `z` has one nonzero eigenvalue `λ`, `λ⁻¹ z` is an actual central idempotent, and its
product with `h` is available under `h`. At a datum rooted at `h` the multiple is the reading
(`prod_root_eq_reading_of_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix
open scoped ComplexOrder

variable {C : ComplexRecordData} (Act : (Fin C.rdim → ℂ) → Prop)

/-- **An available projection** (for Lemma 15.17): a central idempotent of the reference which is zero or actual. -/
def AvailableProj (r : Fin C.rdim → ℂ) : Prop :=
  C.IsCentral r ∧ C.prod r r = r ∧ (r = 0 ∨ Act r)

/-- **A minimal nonzero available projection** (for Lemma 15.23). -/
def MinimalAvailableProj (h : Fin C.rdim → ℂ) : Prop :=
  AvailableProj Act h ∧ h ≠ 0 ∧ ∀ p, AvailableProj Act p → C.prod p h = p → p = 0 ∨ p = h

variable {Act}

/-- Left multiplication by `a` is zero iff `a` is zero. -/
theorem leftMul_eq_zero_iff (laws : C.ReferenceLaws) (a : Fin C.rdim → ℂ) : C.leftMul a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [← leftMul_unit laws a, h, zero_mulVec]
  · rintro rfl
    rw [← zero_smul ℂ (0 : Fin C.rdim → ℂ), leftMul_smul, zero_smul]

/-- The unit is idempotent. -/
theorem prod_unit_unit (laws : C.ReferenceLaws) : C.prod C.unit C.unit = C.unit :=
  eq_of_leftMul laws (by rw [leftMul_prod laws, leftMul_unit_eq_one laws, Matrix.one_mul])

/-- **A minimal nonzero available projection exists** when the unit is actual and nonzero. -/
theorem exists_minimalAvailableProj (laws : C.ReferenceLaws) (hu : C.unit ≠ 0) (act_unit : Act C.unit) :
    ∃ h, MinimalAvailableProj Act h := by
  classical
  let Q : ℕ → Prop := fun n => ∃ r, AvailableProj Act r ∧ r ≠ 0 ∧ (C.leftMul r).rank = n
  have hex : ∃ n, Q n :=
    ⟨_, C.unit, ⟨unit_central laws, prod_unit_unit laws, Or.inr act_unit⟩, hu, rfl⟩
  obtain ⟨h, hav, h0, hrank⟩ := Nat.find_spec hex
  refine ⟨h, hav, h0, fun p hp hph => ?_⟩
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  right
  by_contra hne
  have hLhh : C.leftMul h * C.leftMul h = C.leftMul h := by rw [← leftMul_prod laws, hav.2.1]
  have hLpp : C.leftMul p * C.leftMul p = C.leftMul p := by rw [← leftMul_prod laws, hp.2.1]
  have hLph : C.leftMul p * C.leftMul h = C.leftMul p := by rw [← leftMul_prod laws, hph]
  have hLhp : C.leftMul h * C.leftMul p = C.leftMul p := by
    rw [← leftMul_prod laws, ← (isCentral_iff_prod p).mp hp.1 h, hph]
  have hLne : C.leftMul p ≠ C.leftMul h := fun e => hne (eq_of_leftMul laws e)
  have hlt := rank_lt_of_lt hLhh hLhp hLpp hLph hLne
  have hle := Nat.find_min' hex ⟨p, hp, hp0, rfl⟩
  rw [hrank] at hlt
  omega

/-- A positive semidefinite matrix whose powers satisfy `H^m = c H^n` for some `n < m` has at most one nonzero
eigenvalue: `H H = μ H`. -/
theorem exists_mul_self_eq_smul_of_pow_eq {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) {n k : ℕ} (hk : 0 < k) {c : ℂ} (hpow : H ^ (n + k) = c • H ^ n) :
    ∃ μ : ℂ, H * H = μ • H := by
  have herm : H.IsHermitian := hH.1
  set r : ι → ℝ := herm.eigenvalues with hr
  have hr0 : ∀ i, 0 ≤ r i := hH.eigenvalues_nonneg
  set d : ι → ℂ := RCLike.ofReal ∘ r with hd
  set φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) herm.eigenvectorUnitary with hφ
  have spec : H = φ (diagonal d) := herm.spectral_theorem
  have hpowD : ∀ j : ℕ, H ^ j = φ (diagonal (d ^ j)) := by
    intro j
    rw [spec, ← map_pow, diagonal_pow]
  have hφinj : Function.Injective φ := φ.injective
  have hentry : ∀ i, d i ^ (n + k) = c * d i ^ n := by
    intro i
    have h := hpow
    rw [hpowD, hpowD, ← map_smul] at h
    have h' := congrFun (congrFun (hφinj h) i) i
    simpa [diagonal_apply] using h'
  have hk' : ∀ i, d i ≠ 0 → d i ^ k = c := by
    intro i hi
    have h := hentry i
    rw [pow_add] at h
    exact mul_left_cancel₀ (pow_ne_zero n hi) (h.trans (mul_comm _ _))
  by_cases hex : ∃ i, d i ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨d i₀, ?_⟩
    have hdi : ∀ i, d i * d i = d i₀ * d i := by
      intro i
      by_cases hi : d i = 0
      · simp [hi]
      · have e : d i ^ k = d i₀ ^ k := (hk' i hi).trans (hk' i₀ hi₀).symm
        have e' : r i ^ k = r i₀ ^ k := by
          have := congrArg Complex.re e
          simpa [hd, ← Complex.ofReal_pow] using this
        have hri : r i = r i₀ := (pow_left_inj₀ (hr0 i) (hr0 i₀) hk.ne').mp e'
        simp [hd, hri]
    rw [spec, ← map_mul, ← map_smul, diagonal_mul_diagonal]
    congr 1
    ext i j
    simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij; exact hdi i
    · simp
  · push Not at hex
    refine ⟨0, ?_⟩
    have hz : diagonal d = 0 := by
      ext i j
      simp [diagonal_apply, hex i]
    rw [spec, hz, map_zero, zero_mul, zero_smul]

/-- A nilpotent Hermitian matrix is zero. -/
theorem matrix_eq_zero_of_pow_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (herm : H.IsHermitian) {m : ℕ} (h : H ^ m = 0) : H = 0 := by
  set d : ι → ℂ := RCLike.ofReal ∘ herm.eigenvalues with hd
  set φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) herm.eigenvectorUnitary with hφ
  have spec : H = φ (diagonal d) := herm.spectral_theorem
  have h' : φ (diagonal (d ^ m)) = φ 0 := by rw [map_zero, ← diagonal_pow, map_pow, ← spec, h]
  have hd0 : ∀ i, d i = 0 := by
    intro i
    have := congrFun (congrFun (φ.injective h') i) i
    simp only [diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] at this
    exact pow_eq_zero_iff'.mp this |>.1
  have hz : diagonal d = 0 := by
    ext i j
    simp [diagonal_apply, hd0 i]
  rw [spec, hz, map_zero]

/-- A positive semidefinite matrix with `H H = 0` is zero. -/
theorem eq_zero_of_mul_self_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (h : H * H = 0) : H = 0 := by
  have h' : Hᴴ * H = 0 := by rw [hH.eq]; exact h
  exact Matrix.conjTranspose_mul_self_eq_zero.mp h'

variable (act_prod : ∀ z z', Act z → Act z' → C.prod z z' = 0 ∨ Act (C.prod z z'))
  (act_smul : ∀ (c : ℂ) z, c ≠ 0 → Act z → Act (c • z))
  (act_finite : (projectiveRay ℂ '' {z : Fin C.rdim → ℂ | Act z}).Finite)

/-- The powers `z^(j+1)` of an element under the product of the reference. -/
def prodPow (z : Fin C.rdim → ℂ) : ℕ → Fin C.rdim → ℂ
  | 0 => z
  | j + 1 => C.prod z (prodPow z j)

/-- Left multiplication by the `j`-th product power of `z` is the `(j + 1)`-st power of left multiplication by `z`. -/
theorem leftMul_prodPow (laws : C.ReferenceLaws) (z : Fin C.rdim → ℂ) :
    ∀ j, C.leftMul (prodPow z j) = C.leftMul z ^ (j + 1)
  | 0 => by simp [prodPow]
  | j + 1 => by rw [prodPow, leftMul_prod laws, leftMul_prodPow laws z j, ← pow_succ']

include act_prod in
/-- Every product power of an actual element is zero or actual. -/
theorem prodPow_actual {z : Fin C.rdim → ℂ} (hz : Act z) : ∀ j, prodPow z j = 0 ∨ Act (prodPow z j)
  | 0 => Or.inr hz
  | j + 1 => by
    rcases prodPow_actual hz j with h | h
    · left
      show C.prod z (prodPow z j) = 0
      rw [h, ← zero_smul ℂ (0 : Fin C.rdim → ℂ)]
      exact eq_of_leftMul_zero
    · exact act_prod z _ hz h
where
  eq_of_leftMul_zero : C.prod z ((0 : ℂ) • (0 : Fin C.rdim → ℂ)) = (0 : ℂ) • (0 : Fin C.rdim → ℂ) := by
    funext i
    simp [prod]

include act_prod act_smul act_finite in
/-- **The powers rule** (Section 15): for an actual central `z` whose left multiplication is positive semidefinite,
the product of `z` with a minimal nonzero available projection `h` is a multiple of `h`. Positivity cannot be
dropped: `z = p − p'` for two orthogonal central projections under `h` has `z² = p + p'` and its powers on two rays,
while its spectral projections `(p + p') ± z` are sums, outside the rays class. -/
theorem exists_prod_minimalAvailableProj_eq_smul_of_psd (laws : C.ReferenceLaws) {h : Fin C.rdim → ℂ}
    (hh : MinimalAvailableProj Act h) {z : Fin C.rdim → ℂ} (hz : C.IsCentral z)
    (hpsd : (C.leftMul z).PosSemidef) (hact : Act z) :
    ∃ c : ℂ, C.prod z h = c • h := by
  classical
  set H := C.leftMul z with hHdef
  have hHpos : H.PosSemidef := hpsd
  by_cases hz0 : z = 0
  · exact ⟨0, by rw [hz0, zero_smul]; funext i; simp [prod]⟩
  -- the powers of `z` are nonzero and actual
  have hpow0 : ∀ j, prodPow z j ≠ 0 := by
    intro j hj
    apply hz0
    have hHj : H ^ (j + 1) = 0 := by rw [← leftMul_prodPow laws z j, hj, (leftMul_eq_zero_iff laws 0).mpr rfl]
    have hHz : H = 0 := matrix_eq_zero_of_pow_eq_zero hHpos.1 hHj
    exact (leftMul_eq_zero_iff laws z).mp hHz
  have hpowAct : ∀ j, Act (prodPow z j) := fun j =>
    (prodPow_actual act_prod hact j).resolve_left (hpow0 j)
  -- two powers on one ray
  have hmaps : ∀ j, projectiveRay ℂ (prodPow z j) ∈ projectiveRay ℂ '' {z : Fin C.rdim → ℂ | Act z} :=
    fun j => ⟨_, hpowAct j, rfl⟩
  obtain ⟨a, b, hab, hrays⟩ : ∃ a b : ℕ, a ≠ b ∧ projectiveRay ℂ (prodPow z a) = projectiveRay ℂ (prodPow z b) := by
    have hfin := act_finite.to_subtype
    let f : ℕ → projectiveRay ℂ '' {z : Fin C.rdim → ℂ | Act z} := fun j => ⟨_, hmaps j⟩
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact ⟨a, b, hab, congrArg Subtype.val he⟩
  -- order the two powers
  obtain ⟨n, k, hk, hnk⟩ : ∃ n k : ℕ, 0 < k ∧ projectiveRay ℂ (prodPow z (n + k)) = projectiveRay ℂ (prodPow z n) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b - a, by omega, by rw [show a + (b - a) = b by omega]; exact hrays.symm⟩
    · exact ⟨b, a - b, by omega, by rw [show b + (a - b) = a by omega]; exact hrays⟩
  obtain ⟨u, hu⟩ := (projectiveRay_eq_iff ℂ _ _).mp hnk.symm
  have hHpow : H ^ (n + k + 1) = (u : ℂ) • H ^ (n + 1) := by
    rw [← leftMul_prodPow laws z, ← leftMul_prodPow laws z, ← hu, Units.smul_def, leftMul_smul]
  obtain ⟨μ, hμ⟩ := exists_mul_self_eq_smul_of_pow_eq hHpos hk
    (show H ^ ((n + 1) + k) = (u : ℂ) • H ^ (n + 1) by rw [show n + 1 + k = n + k + 1 by omega]; exact hHpow)
  have hzz : C.prod z z = μ • z := eq_of_leftMul laws (by rw [leftMul_prod laws, leftMul_smul]; exact hμ)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    apply hz0
    have hHH : H * H = 0 := by rw [hμ, zero_smul]
    exact (leftMul_eq_zero_iff laws z).mp (eq_zero_of_mul_self_eq_zero hHpos.1 hHH)
  -- the support of `z` is an actual central idempotent
  set p : Fin C.rdim → ℂ := μ⁻¹ • z with hp
  have hpc : C.IsCentral p := smul_central _ hz
  have hpp : C.prod p p = p := by
    apply eq_of_leftMul laws
    rw [leftMul_prod laws, hp, leftMul_smul, smul_mul_smul_comm, ← hHdef, hμ, smul_smul]
    congr 1
    field_simp
  have hpAct : Act p := act_smul _ _ (inv_ne_zero hμ0) hact
  -- its product with `h` is available under `h`
  set q : Fin C.rdim → ℂ := C.prod p h with hq
  have hqc : C.IsCentral q := prod_central laws hpc hh.1.1
  have hLq : C.leftMul q = C.leftMul p * C.leftMul h := leftMul_prod laws p h
  have hLpp : C.leftMul p * C.leftMul p = C.leftMul p := by rw [← leftMul_prod laws, hpp]
  have hLhh : C.leftMul h * C.leftMul h = C.leftMul h := by rw [← leftMul_prod laws, hh.1.2.1]
  have hcomm : C.leftMul p * C.leftMul h = C.leftMul h * C.leftMul p := by
    rw [← leftMul_prod laws, ← leftMul_prod laws, (isCentral_iff_prod p).mp hpc h]
  have hqq : C.prod q q = q := by
    apply eq_of_leftMul laws
    rw [leftMul_prod laws, hLq]
    calc C.leftMul p * C.leftMul h * (C.leftMul p * C.leftMul h)
        = C.leftMul p * (C.leftMul h * C.leftMul p) * C.leftMul h := by simp only [Matrix.mul_assoc]
      _ = C.leftMul p * (C.leftMul p * C.leftMul h) * C.leftMul h := by rw [hcomm]
      _ = (C.leftMul p * C.leftMul p) * (C.leftMul h * C.leftMul h) := by simp only [Matrix.mul_assoc]
      _ = C.leftMul p * C.leftMul h := by rw [hLpp, hLhh]
  have hqAv : AvailableProj Act q := by
    refine ⟨hqc, hqq, ?_⟩
    rcases hh.1.2.2 with h0 | hhAct
    · exact absurd h0 hh.2.1
    · exact act_prod p h hpAct hhAct
  have hqh : C.prod q h = q := by
    apply eq_of_leftMul laws
    rw [leftMul_prod laws, hLq, Matrix.mul_assoc, hLhh]
  -- `z h = μ q` and `q ∈ {0, h}`
  have hzh : C.prod z h = μ • q := by
    apply eq_of_leftMul laws
    rw [leftMul_prod laws, leftMul_smul, hLq, hp, leftMul_smul, smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ hμ0, one_smul]
  rcases hh.2.2 q hqAv hqh with h0 | hqh'
  · exact ⟨0, by rw [hzh, h0, smul_zero, zero_smul]⟩
  · exact ⟨μ, by rw [hzh, hqh']⟩

include act_prod act_smul act_finite in
/-- **At a datum rooted at a minimal nonzero available projection, an actual central element with positive
semidefinite left multiplication acts on the root by its reading** (Section 15). -/
theorem prod_root_eq_reading_of_psd (laws : C.Laws) (hh : MinimalAvailableProj Act C.root)
    {z : Fin C.rdim → ℂ} (hz : C.IsCentral z) (hpsd : (C.leftMul z).PosSemidef) (hact : Act z) :
    C.prod z C.root = (∑ i, C.reading i * z i) • C.root := by
  obtain ⟨c, hc⟩ := exists_prod_minimalAvailableProj_eq_smul_of_psd act_prod act_smul act_finite
    laws.to_reference_laws hh hz hpsd hact
  have hζ := laws.reading_mul z C.root hz laws.root_central
  rw [laws.reading_root, mul_one, hc] at hζ
  simp only [Pi.smul_apply, smul_eq_mul] at hζ
  rw [Finset.sum_congr rfl fun i _ => mul_left_comm (C.reading i) c (C.root i), ← Finset.mul_sum,
    laws.reading_root, mul_one] at hζ
  rw [hc, hζ]

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
