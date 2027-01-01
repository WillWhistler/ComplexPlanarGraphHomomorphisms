module

public import Mathlib

/-!
# Channels: the range of `Φ^*Φ` is an algebra, and `Φ` is a homomorphism on it (Section 14.6, Step 4)

A completely positive map on the matrices of a colour wire is given in Kraus form, `Φ(X) = ∑_l G_l X G_l^*`
(`kraus`); it is unital when `∑_l G_l G_l^* = I` and preserves the trace when `∑_l G_l^* G_l = I`. Its adjoint
for the trace form is `Φ^*(X) = ∑_l G_l^* X G_l` (`krausAdj`), and `Ψ = Φ^* Φ` is again a unital map in Kraus
form, with the operators `G_m^* G_l`.

* `kadisonSchwarz_eq`: for a unital map in Kraus form, `Φ(X^*X) - Φ(X)^*Φ(X)` is of the form `D^*D`; so it
  vanishes as soon as the two traces agree (the equality case of the Kadison–Schwarz inequality).
* `range_star`, `range_mul` (the step `The range is an algebra'): if `Φ` is unital and preserves the trace, the
  fixed space `𝓑 = {X : Ψ X = X}` of `Ψ = Φ^*Φ` is closed under adjoints and products.
* `hom_on_range` (the step `A conjugation', first part): on `𝓑` the map `Φ` respects products and adjoints, and
  it is injective there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsChannel

open Matrix
open scoped ComplexOrder

variable {ι J L : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

/-- **A map in Kraus form**, `Φ(X) = ∑_j K_j X K_j^*`. -/
def kraus (K : J → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := ∑ j, K j * X * (K j)ᴴ

/-- **Its adjoint for the trace form**, `Φ^*(X) = ∑_j K_j^* X K_j`. -/
def krausAdj (K : J → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := ∑ j, (K j)ᴴ * X * K j

theorem kraus_conjTranspose (K : J → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : kraus K Xᴴ = (kraus K X)ᴴ := by
  simp only [kraus, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem kraus_add (K : J → Matrix ι ι ℂ) (X Y : Matrix ι ι ℂ) : kraus K (X + Y) = kraus K X + kraus K Y := by
  simp only [kraus, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem kraus_smul (K : J → Matrix ι ι ℂ) (c : ℂ) (X : Matrix ι ι ℂ) : kraus K (c • X) = c • kraus K X := by
  simp only [kraus, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- `Φ^*` in Kraus form: `Φ^* = kraus (K^*)`. -/
theorem krausAdj_eq (K : J → Matrix ι ι ℂ) : krausAdj K = kraus fun j => (K j)ᴴ := by
  funext X
  simp only [krausAdj, kraus, conjTranspose_conjTranspose]

/-- `Ψ = Φ^* Φ` in Kraus form, with the operators `G_m^* G_l`. -/
theorem krausAdj_kraus (G : L → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    krausAdj G (kraus G X) = kraus (fun p : L × L => (G p.2)ᴴ * G p.1) X := by
  simp only [krausAdj, kraus, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  exact Finset.sum_comm

/-- **The Kadison–Schwarz defect is a square**: for a unital map in Kraus form,
`Φ(X^*X) - Φ(X)^*Φ(X) = D^* D` with `D = (1 - V V^*) B`, `V` the column of the `K_j^*` and `B` that of the
`X K_j^*`. -/
theorem kadisonSchwarz_defect (K : J → Matrix ι ι ℂ) (unital : ∑ j, K j * (K j)ᴴ = 1) (X : Matrix ι ι ℂ) :
    ∃ D : Matrix (J × ι) ι ℂ, kraus K (Xᴴ * X) - (kraus K X)ᴴ * kraus K X = Dᴴ * D := by
  let V : Matrix (J × ι) ι ℂ := Matrix.of fun p b => (K p.1)ᴴ p.2 b
  let B : Matrix (J × ι) ι ℂ := Matrix.of fun p b => (X * (K p.1)ᴴ) p.2 b
  have VV : Vᴴ * V = 1 := by
    rw [← unital]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y _ => by
      simp only [V, conjTranspose_apply, Matrix.of_apply, star_star]
  have hΦ : kraus K X = Vᴴ * B := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, kraus, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [V, B, conjTranspose_apply, Matrix.of_apply, star_star]
  have hΦ2 : kraus K (Xᴴ * X) = Bᴴ * B := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, kraus, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : K j * (Xᴴ * X) * (K j)ᴴ = (X * (K j)ᴴ)ᴴ * (X * (K j)ᴴ) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_apply]
    rfl
  refine ⟨(1 - V * Vᴴ) * B, ?_⟩
  have P : (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc V, ← Matrix.mul_assoc Vᴴ, VV,
      Matrix.one_mul]
    abel
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (1 - V * Vᴴ), P, hΦ, hΦ2, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

/-- **The equality case of the Kadison–Schwarz inequality**: for a unital map in Kraus form, if
`tr Φ(X^*X) = tr Φ(X)^*Φ(X)` then `Φ(X^*X) = Φ(X)^*Φ(X)`. -/
theorem kadisonSchwarz_eq (K : J → Matrix ι ι ℂ) (unital : ∑ j, K j * (K j)ᴴ = 1) (X : Matrix ι ι ℂ)
    (h : trace (kraus K (Xᴴ * X)) = trace ((kraus K X)ᴴ * kraus K X)) :
    kraus K (Xᴴ * X) = (kraus K X)ᴴ * kraus K X := by
  obtain ⟨D, hD⟩ := kadisonSchwarz_defect K unital X
  have tr0 : trace (Dᴴ * D) = 0 := by rw [← hD, trace_sub, h, sub_self]
  rw [← sub_eq_zero, hD, trace_conjTranspose_mul_self_eq_zero_iff.mp tr0, Matrix.mul_zero]

/-- A trace-preserving map in Kraus form preserves the trace. -/
theorem trace_kraus (K : J → Matrix ι ι ℂ) (tp : ∑ j, (K j)ᴴ * K j = 1) (X : Matrix ι ι ℂ) :
    trace (kraus K X) = trace X := by
  simp only [kraus, trace_sum]
  rw [show (∑ j, trace (K j * X * (K j)ᴴ)) = ∑ j, trace ((K j)ᴴ * K j * X) from
    Finset.sum_congr rfl fun j _ => by rw [trace_mul_cycle, Matrix.mul_assoc], ← trace_sum, ← Finset.sum_mul, tp,
    Matrix.one_mul]

/-- The adjoint of a map in Kraus form for the trace form. -/
theorem trace_kraus_adj (K : J → Matrix ι ι ℂ) (X Y : Matrix ι ι ℂ) :
    trace ((kraus K X)ᴴ * Y) = trace (Xᴴ * krausAdj K Y) := by
  simp only [kraus, krausAdj, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, trace_sum, conjTranspose_mul,
    conjTranspose_conjTranspose]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Polarization**: for a linear map `F` that commutes with adjoints, if `F(Z^*Z) = F(Z)^*F(Z)` for all `Z` of
a subspace, then `F(X^*Y) = F(X)^*F(Y)` there. -/
theorem polarize (F : Matrix ι ι ℂ → Matrix ι ι ℂ) (hadd : ∀ X Y, F (X + Y) = F X + F Y)
    (hsmul : ∀ (c : ℂ) X, F (c • X) = c • F X) (P : Matrix ι ι ℂ → Prop) (padd : ∀ X Y, P X → P Y → P (X + Y))
    (psmul : ∀ (c : ℂ) X, P X → P (c • X)) (hsq : ∀ Z, P Z → F (Zᴴ * Z) = (F Z)ᴴ * F Z)
    {X Y : Matrix ι ι ℂ} (hX : P X) (hY : P Y) : F (Xᴴ * Y) = (F X)ᴴ * F Y := by
  set q : Matrix ι ι ℂ → Matrix ι ι ℂ → Matrix ι ι ℂ := fun A B => F (Aᴴ * B) - (F A)ᴴ * F B with hq
  have qadd : ∀ A B, q (A + Y) (B + Y) = q A B + q A Y + q Y B + q Y Y := fun A B => by
    simp only [hq, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hadd]
    abel
  have e1 := hsq (X + Y) (padd X Y hX hY)
  have e2 := hsq (X + Complex.I • Y) (padd _ _ hX (psmul _ Y hY))
  have eX := hsq X hX
  have eY := hsq Y hY
  have s1 : q X Y + q Y X = 0 := by
    have : q (X + Y) (X + Y) = 0 := by simp only [hq, e1, sub_self]
    have h' : q (X + Y) (X + Y) = q X X + q X Y + q Y X + q Y Y := by
      simp only [hq, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hadd]
      abel
    rw [h'] at this
    simp only [hq, eX, eY, sub_self, zero_add, add_zero] at this
    simpa only [hq] using this
  have s2 : q X Y - q Y X = 0 := by
    have : q (X + Complex.I • Y) (X + Complex.I • Y) = 0 := by simp only [hq, e2, sub_self]
    have h' : q (X + Complex.I • Y) (X + Complex.I • Y) =
        q X X + Complex.I • (q X Y - q Y X) + q Y Y := by
      simp only [hq, conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add, hadd, hsmul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_I, smul_sub]
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      simp only [smul_add, smul_smul, mul_neg, hII, neg_neg, one_smul, neg_smul]
      match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
    rw [h'] at this
    simp only [hq, eX, eY, sub_self, zero_add, add_zero] at this
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    exact (smul_eq_zero.mp this).resolve_left hI
  have : (2 : ℂ) • q X Y = 0 := by
    rw [two_smul]
    calc q X Y + q X Y = (q X Y + q Y X) + (q X Y - q Y X) := by abel
      _ = 0 := by rw [s1, s2, add_zero]
  have hq0 : q X Y = 0 := (smul_eq_zero.mp this).resolve_left two_ne_zero
  exact sub_eq_zero.mp hq0

variable (G : L → Matrix ι ι ℂ)

/-- `Ψ = Φ^*Φ`. -/
def psi (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := krausAdj G (kraus G X)

theorem psi_unital (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1) :
    ∑ p : L × L, ((G p.2)ᴴ * G p.1) * ((G p.2)ᴴ * G p.1)ᴴ = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [← tp]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [show (∑ l, (G m)ᴴ * G l * ((G l)ᴴ * G m)) = (G m)ᴴ * (∑ l, G l * (G l)ᴴ) * G m by
    rw [Matrix.mul_sum, Finset.sum_mul]; simp only [Matrix.mul_assoc], unital, Matrix.mul_one]

/-- **The fixed space of `Φ^*Φ` is closed under adjoints.** -/
theorem range_star {X : Matrix ι ι ℂ} (hX : psi G X = X) : psi G Xᴴ = Xᴴ := by
  rw [psi, kraus_conjTranspose, krausAdj_eq, kraus_conjTranspose, ← krausAdj_eq]
  exact congrArg conjTranspose hX

theorem psi_add (X Y : Matrix ι ι ℂ) : psi G (X + Y) = psi G X + psi G Y := by
  simp only [psi, kraus_add, krausAdj_eq]

theorem psi_smul (c : ℂ) (X : Matrix ι ι ℂ) : psi G (c • X) = c • psi G X := by
  simp only [psi, kraus_smul, krausAdj_eq]

/-- **The fixed space of `Φ^*Φ` is closed under products** (the step `The range is an algebra'), for `Φ` unital
and trace preserving. -/
theorem range_mul (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1) {X Y : Matrix ι ι ℂ}
    (hX : psi G X = X) (hY : psi G Y = Y) : psi G (X * Y) = X * Y := by
  have hpsi : ∀ Z, psi G Z = kraus (fun p : L × L => (G p.2)ᴴ * G p.1) Z := fun Z => krausAdj_kraus G Z
  have trpsi : ∀ Z, trace (psi G Z) = trace Z := fun Z => by
    rw [psi, krausAdj_eq, trace_kraus _ (by simpa only [conjTranspose_conjTranspose] using unital),
      trace_kraus _ tp]
  have sq : ∀ Z, psi G Z = Z → psi G (Zᴴ * Z) = Zᴴ * Z := fun Z hZ => by
    have h := kadisonSchwarz_eq _ (psi_unital G tp unital) Z (by rw [← hpsi, ← hpsi, trpsi, hZ])
    rw [← hpsi, ← hpsi, hZ] at h
    exact h
  have pol := polarize (psi G) (psi_add G) (psi_smul G) (fun Z => psi G Z = Z)
    (fun A B hA hB => by rw [psi_add, hA, hB]) (fun c A hA => by rw [psi_smul, hA])
    (fun Z hZ => by rw [sq Z hZ, hZ]) (range_star G hX) hY
  rw [conjTranspose_conjTranspose, range_star G hX, conjTranspose_conjTranspose, hY] at pol
  exact pol

/-- **On the fixed space of `Φ^*Φ` the map `Φ` respects products and adjoints, and is injective** (the step
`A conjugation', first part), for `Φ` unital and trace preserving. -/
theorem hom_on_range (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1) {X Y : Matrix ι ι ℂ}
    (hX : psi G X = X) (hY : psi G Y = Y) :
    kraus G (X * Y) = kraus G X * kraus G Y ∧ kraus G Xᴴ = (kraus G X)ᴴ ∧ (kraus G X = 0 → X = 0) := by
  have sq : ∀ Z, psi G Z = Z → kraus G (Zᴴ * Z) = (kraus G Z)ᴴ * kraus G Z := fun Z hZ => by
    refine kadisonSchwarz_eq G unital Z ?_
    rw [trace_kraus G tp, trace_kraus_adj, ← psi, hZ]
  refine ⟨?_, kraus_conjTranspose G X, fun h0 => ?_⟩
  · have pol := polarize (kraus G) (kraus_add G) (kraus_smul G) (fun Z => psi G Z = Z)
      (fun A B hA hB => by rw [psi_add, hA, hB]) (fun c A hA => by rw [psi_smul, hA])
      sq (range_star G hX) hY
    rw [conjTranspose_conjTranspose, kraus_conjTranspose, conjTranspose_conjTranspose] at pol
    exact pol
  · rw [← hX, psi, h0]
    simp [krausAdj]

end SymPlGH.Paper.StepsChannel
