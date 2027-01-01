module

public import SymPlGH.Paper.Section14StepsRuns
public import SymPlGH.Paper.Section14StepsDisplacement

/-!
# The passage of the other colour formed with two exponents (Section 14.6, Step 4)

For odd `a, b` the vectors `σ^{ab}_{yŷ}(x) = C^a(x, y) conj C^b(x, ŷ)` (`sig`) give the projections
`P'^{(a,b)}_{ŷy} = n⁻¹ σ^{ab}_{yŷ} σ^{ab *}_{yŷ}` on the left colours (`Pp`); they are projections of rank one with
orthogonal columns and sum `I` in every row and column (`Pp_mul_col`, `Pp_sum_row`, `Pp_sum_col`). For odd `u, u'`
the array `κ_{ŷy}(X) = ∑_{y'} P'^{(u)}_{y'y} X P'^{(u')}_{y'ŷ}` (`kap`) is the passage of the right colour at the
exponent `u` on the row leg of a matrix and at `u'` on its column leg. It satisfies

* (14.kdiag) `kap_diag`: `κ^{(e)}_{ŷy}(δ_x) = ∑_z ⟨z, ŷ | y, x⟩_e δ_z`;
* (14.kprod) `kap_mul`: `κ^{(u,u')}_{ŷy}(Y₁ Y₂) = ∑_{y'} κ^{(u,u'')}_{y'y}(Y₁) κ^{(u'',u')}_{ŷy'}(Y₂)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsOtherColour

open Matrix SymPlGH.Paper.StepsRuns
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "nn" => (Fintype.card ι : ℂ)

/-- `σ^{ab}_{yŷ}(x) = C^a(x, y) conj C^b(x, ŷ)`. -/
def sig (C : Matrix ι ι ℂ) (a b : ℤ) (y yh x : ι) : ℂ := pw C a x y * conj (pw C b x yh)

/-- **`P'^{(a,b)}_{ŷy} = n⁻¹ σ^{ab}_{yŷ} σ^{ab *}_{yŷ}`**, a matrix on the left colours. -/
def Pp (C : Matrix ι ι ℂ) (a b : ℤ) (yh y : ι) : Matrix ι ι ℂ :=
  Matrix.of fun z z' => nn⁻¹ * sig C a b y yh z * conj (sig C a b y yh z')

/-- **The passage of the right colour on matrices, formed with the exponents `u`, `u'`**:
`κ_{ŷy}(X) = ∑_{y'} P'^{(u)}_{y'y} X P'^{(u')}_{y'ŷ}`. -/
def kap (C : Matrix ι ι ℂ) (u u' : ℤ) (yh y : ι) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ y', Pp C u u y' y * X * Pp C u' u' y' yh

section Laws

variable {C : Matrix ι ι ℂ}

/-- The columns of `P'^{(a,b)}` are orthogonal: `P'_{y₁y'} P'_{y₂y'} = [y₁ = y₂] P'_{y₁y'}`. -/
theorem Pp_mul_col {a b : ℤ} (hA : (pw C a).IsHadamard) (hB : (pw C b).IsHadamard) (y₁ y₂ y' : ι) :
    Pp C a b y₁ y' * Pp C a b y₂ y' = if y₁ = y₂ then Pp C a b y₁ y' else 0 := by
  ext z z'
  have inner : ∑ w, conj (sig C a b y' y₁ w) * sig C a b y' y₂ w = if y₁ = y₂ then nn else 0 := by
    have h := had_col hB y₂ y₁
    have e : ∀ w, conj (sig C a b y' y₁ w) * sig C a b y' y₂ w = conj (pw C b w y₂) * pw C b w y₁ := fun w => by
      have := had_abs hA w y'
      simp only [sig, map_mul, Complex.conj_conj]
      linear_combination (conj (pw C b w y₂) * pw C b w y₁) * this
    simp only [e, h]
    exact if_congr eq_comm rfl rfl
  calc (Pp C a b y₁ y' * Pp C a b y₂ y') z z'
      = nn⁻¹ * nn⁻¹ * sig C a b y' y₁ z * conj (sig C a b y' y₂ z') *
          ∑ w, conj (sig C a b y' y₁ w) * sig C a b y' y₂ w := by
        simp only [Matrix.mul_apply, Pp, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [inner]
        by_cases h : y₁ = y₂
        · subst h
          have hn := card_ne_zero_of_had (ι := ι) z
          simp only [ite_true, Pp, Matrix.of_apply]
          field_simp
        · simp [h]

/-- The rows of `P'^{(a,b)}` sum to `I`: `∑_y P'_{ŷy} = I`. -/
theorem Pp_sum_row {a b : ℤ} (hA : (pw C a).IsHadamard) (hB : (pw C b).IsHadamard) (yh : ι) :
    ∑ y, Pp C a b yh y = 1 := by
  ext z z'
  rw [Matrix.sum_apply]
  have e : ∀ y, Pp C a b yh y z z' =
      nn⁻¹ * (conj (pw C b z yh) * pw C b z' yh) * (pw C a z y * conj (pw C a z' y)) := fun y => by
    simp only [Pp, sig, Matrix.of_apply, map_mul, Complex.conj_conj]; ring
  simp only [e, ← Finset.mul_sum, had_row hA z z', Matrix.one_apply]
  by_cases h : z = z'
  · subst h
    have hn := card_ne_zero_of_had (ι := ι) z
    have := had_abs hB z yh
    simp only [ite_true]
    rw [this]; field_simp
  · simp [h]

/-- The columns of `P'^{(a,b)}` sum to `I`: `∑_ŷ P'_{ŷy} = I`. -/
theorem Pp_sum_col {a b : ℤ} (hA : (pw C a).IsHadamard) (hB : (pw C b).IsHadamard) (y : ι) :
    ∑ yh, Pp C a b yh y = 1 := by
  ext z z'
  rw [Matrix.sum_apply]
  have e : ∀ yh, Pp C a b yh y z z' =
      nn⁻¹ * (pw C a z y * conj (pw C a z' y)) * (conj (pw C b z yh) * pw C b z' yh) := fun yh => by
    simp only [Pp, sig, Matrix.of_apply, map_mul, Complex.conj_conj]; ring
  have hrow : ∑ yh, conj (pw C b z yh) * pw C b z' yh = if z = z' then nn else 0 := by
    have h := had_row hB z' z
    have h' := congrArg conj h
    simp only [map_sum, map_mul, Complex.conj_conj] at h'
    rw [show (∑ yh, conj (pw C b z yh) * pw C b z' yh) = ∑ yh, conj (pw C b z yh) * pw C b z' yh from rfl]
    rw [show (∑ yh, conj (pw C b z yh) * pw C b z' yh) = ∑ yh, pw C b z' yh * conj (pw C b z yh) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
    by_cases hz : z = z'
    · simp [hz]
    · simp [hz, Ne.symm hz]
  simp only [e, ← Finset.mul_sum, hrow, Matrix.one_apply]
  by_cases h : z = z'
  · subst h
    have hn := card_ne_zero_of_had (ι := ι) z
    have := had_abs hA z y
    simp only [ite_true]
    rw [show pw C a z y * conj (pw C a z y) = conj (pw C a z y) * pw C a z y from mul_comm _ _, this]
    field_simp
  · simp [h]

/-- **(14.kprod)** `κ^{(u,u')}_{ŷy}(Y₁ Y₂) = ∑_{y'} κ^{(u,u'')}_{y'y}(Y₁) κ^{(u'',u')}_{ŷy'}(Y₂)`. -/
theorem kap_mul {u u' u'' : ℤ} (h'' : (pw C u'').IsHadamard) (yh y : ι) (Y₁ Y₂ : Matrix ι ι ℂ) :
    kap C u u' yh y (Y₁ * Y₂) = ∑ y', kap C u u'' y' y Y₁ * kap C u'' u' yh y' Y₂ := by
  have step : ∀ y', kap C u u'' y' y Y₁ * kap C u'' u' yh y' Y₂ =
      ∑ a, Pp C u u a y * Y₁ * Pp C u'' u'' a y' * Y₂ * Pp C u' u' a yh := fun y' => by
    simp only [kap, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · have := Pp_mul_col h'' h'' a a y'
      rw [if_pos rfl] at this
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Pp C u'' u'' a y') (Pp C u'' u'' a y'), this]
    · intro b _ hb
      have := Pp_mul_col h'' h'' b a y'
      rw [if_neg hb] at this
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Pp C u'' u'' b y') (Pp C u'' u'' a y'), this]
      simp
    · simp
  simp only [step]
  rw [Finset.sum_comm, kap]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [← Finset.sum_mul, ← Matrix.mul_assoc, Pp_sum_row h'' h'' a, Matrix.one_mul]

/-- **(14.kdiag)** `κ^{(e)}_{ŷy}(δ_x) = ∑_z ⟨z, ŷ | y, x⟩_e δ_z`. -/
theorem kap_diag {e : ℤ} (hE : (pw C e).IsHadamard) (yh y x : ι) :
    kap C e e yh y (Matrix.single x x 1) = ∑ z, coef C e z yh y x • Matrix.single z z 1 := by
  ext z z'
  have hn := card_ne_zero_of_had (ι := ι) x
  have lhs : kap C e e yh y (Matrix.single x x 1) z z' =
      nn⁻¹ * nn⁻¹ * (pw C e z y * conj (pw C e x y) * pw C e x yh * conj (pw C e z' yh)) *
        ∑ y', conj (pw C e z y') * pw C e z' y' := by
    simp only [kap, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Pp, sig, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_eq_single x (fun w _ hw => by
      rw [Finset.sum_eq_zero fun v _ => by simp [Ne.symm hw]]; simp) (by simp)]
    rw [Finset.sum_eq_single x (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    have := had_abs hE x y'
    simp only [and_self, ite_true, mul_one, map_mul, Complex.conj_conj]
    linear_combination (nn⁻¹ * nn⁻¹ * (pw C e z y * conj (pw C e x y) * pw C e x yh * conj (pw C e z' yh)) *
      (conj (pw C e z y') * pw C e z' y')) * this
  have hsum : ∑ y', conj (pw C e z y') * pw C e z' y' = if z = z' then nn else 0 := by
    rw [show (∑ y', conj (pw C e z y') * pw C e z' y') = ∑ y', pw C e z' y' * conj (pw C e z y') from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, had_row hE z' z]
    by_cases h : z = z'
    · simp [h]
    · simp [h, Ne.symm h]
  rw [lhs, hsum, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : z = z'
  · subst h
    rw [Finset.sum_eq_single z (fun w _ hw => by simp [hw]) (by simp)]
    simp only [and_self, ite_true, coef]
    field_simp
  · simp only [h, ite_false, mul_zero]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    by_cases h1 : w = z
    · by_cases h2 : w = z'
      · exact absurd (h1.symm.trans h2) h
      · simp [h2]
    · simp [h1]

end Laws

end SymPlGH.Paper.StepsOtherColour
