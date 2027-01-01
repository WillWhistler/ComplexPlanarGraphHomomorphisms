module

public import SymPlGH.Paper.Section15StepsHostPaddedProduct

/-!
# Section 15.11, Lemma 15.43 (8b)(iii): padding is a bijection

At a place `c`, with the host `E` and the padded strings `T⁺`, padding `f ↦ f⁺ = padMap f` is a bijection from the
maps `𝒩 ⊗ T₁ → 𝒩 ⊗ T₂` that commute with the two actions of the list algebra `𝒩` onto the maps `T₁⁺ → T₂⁺` that
commute with the two actions of the host. It is injective by the faithfulness of the padding (Lemma 15.40), and a
map `F` of the second kind is the padding of
`f = λ₀^{-2} (ev ⊗ 1 ⊗ ev)(1_H ⊗ F ⊗ 1_M)(ev^* ⊗ 1 ⊗ ev^*)`, read on the paddings `C_T` (`unpad`).

* `NBimodMap`, `HostBimodMap`: the two kinds of maps;
* `Corner.padMap_hostBimod`: the padding of a map of the first kind is of the second kind;
* `Corner.paddingBijective`: **Lemma 15.43(iii)**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

section Maps

variable (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M

/-- **A map between strings that commutes with the two actions of the list algebra.** -/
def NBimodMap (T₁ T₂ : List Bool) (f : Matrix (Gs × strType q T₂) (Gs × strType q T₁) ℂ) : Prop :=
  (∀ η, f * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * f) ∧
    ∀ η, f * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) η = adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₂) η * f

/-- **A map between padded strings that commutes with the two actions of the host**: a map `T₁⁺ → T₂⁺` (it is cut to
the padded strings on both sides) with `F λ_{T₁} = λ_{T₂} (1 ⊗ F)` and `F ρ_{T₁} = ρ_{T₂} (F ⊗ 1)`. -/
def HostBimodMap (T₁ T₂ : List Bool) (F : Matrix (Gs × strType q (padded T₂)) (Gs × strType q (padded T₁)) ℂ) : Prop :=
  returning Ks sort pc (padded T₂) * F * returning Ks sort pc (padded T₁) = F ∧
    F * hostLeft M sort pc T₁ =
      hostLeft M sort pc T₂ * ((1 : Matrix (Gs × strType q (padded [])) (Gs × strType q (padded [])) ℂ) ⊗ₖ F) ∧
    F * hostRight M sort pc T₁ =
      hostRight M sort pc T₂ * (F ⊗ₖ (1 : Matrix (Gs × strType q (padded [])) (Gs × strType q (padded [])) ℂ))

end Maps

/-! ### Generic tools -/

section Tools

variable {X Y Z₀ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z₀] [DecidableEq Z₀]

/-- The vector `e` put beside the vectors of `Y`, as a map `Y → X ⊗ Y`. -/
def vecBesideL (e : X → ℂ) : Matrix (X × Y) Y ℂ := Matrix.of fun q y => e q.1 * if q.2 = y then 1 else 0

/-- The vector `e` put beside the vectors of `X`, as a map `X → X ⊗ Y`. -/
def vecBesideR (e : Y → ℂ) : Matrix (X × Y) X ℂ := Matrix.of fun q x => (if q.1 = x then 1 else 0) * e q.2

theorem vecBesideL_mulVec (e : X → ℂ) (t : Y → ℂ) : vecBesideL (Y := Y) e *ᵥ t = fun q => e q.1 * t q.2 := by
  funext q
  simp only [vecBesideL, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem vecBesideR_mulVec (e : Y → ℂ) (t : X → ℂ) : vecBesideR (X := X) e *ᵥ t = fun q => t q.1 * e q.2 := by
  funext q
  simp only [vecBesideR, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem one_kron_vecBesideL (e : X → ℂ) (Fm : Matrix Z₀ Y ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ Fm) * vecBesideL (Y := Y) e = vecBesideL (Y := Z₀) e * Fm := by
  ext ⟨x, z⟩ y
  simp only [vecBesideL, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

theorem kron_one_vecBesideR (e : Y → ℂ) (Fm : Matrix Z₀ X ℂ) :
    (Fm ⊗ₖ (1 : Matrix Y Y ℂ)) * vecBesideR (X := X) e = vecBesideR (X := Z₀) e * Fm := by
  ext ⟨z, y⟩ x
  simp only [vecBesideR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
    rw [Finset.sum_eq_single y]
    · simp only [ite_true]; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb; simp [hb]
  · simp

theorem matrix_eq_of_mulVecs {A B : Matrix X Y ℂ} (h : ∀ v : Y → ℂ, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have e := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using e

end Tools

section Slides

variable {H Mx X Y : Type} [Fintype H] [DecidableEq H] [Fintype Mx] [DecidableEq Mx] [Fintype X] [Fintype Y]

theorem oneKron_mulVec_apply (A : Matrix Mx Mx ℂ) (ω : H × Mx → ℂ) (h : H) (g : Mx) :
    (((1 : Matrix H H ℂ) ⊗ₖ A) *ᵥ ω) (h, g) = ∑ j, A g j * ω (h, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single h]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem kronOne_mulVec_apply (B : Matrix H H ℂ) (ω : H × Mx → ℂ) (h : H) (m : Mx) :
    ((B ⊗ₖ (1 : Matrix Mx Mx ℂ)) *ᵥ ω) (h, m) = ∑ j, B h j * ω (j, m) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem bilinear_slide_right (Z : (H → ℂ) → (Mx → ℂ) → Matrix X Y ℂ)
    (h2 : ∀ h a, Z h a = ∑ g, a g • Z h (Pi.single g 1)) (A : Matrix Mx Mx ℂ) (ω : H × Mx → ℂ) :
    ∑ r : H × Mx, ω r • Z (Pi.single r.1 1) (A *ᵥ Pi.single r.2 1) =
      ∑ s : H × Mx, (((1 : Matrix H H ℂ) ⊗ₖ A) *ᵥ ω) s • Z (Pi.single s.1 1) (Pi.single s.2 1) := by
  have e : ∀ r : H × Mx, ω r • Z (Pi.single r.1 1) (A *ᵥ Pi.single r.2 1) =
      ∑ g, (ω r * A g r.2) • Z (Pi.single r.1 1) (Pi.single g 1) := by
    intro r
    rw [h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_smul, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [Finset.sum_congr rfl fun r _ => e r, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [oneKron_mulVec_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem bilinear_slide_left (Z : (H → ℂ) → (Mx → ℂ) → Matrix X Y ℂ)
    (h1 : ∀ h a, Z h a = ∑ g, h g • Z (Pi.single g 1) a) (B : Matrix H H ℂ) (ω : H × Mx → ℂ) :
    ∑ r : H × Mx, ω r • Z (B *ᵥ Pi.single r.1 1) (Pi.single r.2 1) =
      ∑ s : H × Mx, ((B ⊗ₖ (1 : Matrix Mx Mx ℂ)) *ᵥ ω) s • Z (Pi.single s.1 1) (Pi.single s.2 1) := by
  have e : ∀ r : H × Mx, ω r • Z (B *ᵥ Pi.single r.1 1) (Pi.single r.2 1) =
      ∑ g, (ω r * B g r.1) • Z (Pi.single g 1) (Pi.single r.2 1) := by
    intro r
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_smul, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [Finset.sum_congr rfl fun r _ => e r, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kronOne_mulVec_apply, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [mul_comm]

end Slides

section ListTools

variable {F : CodeFamily Bool} {N' : ℕ} {sort' : Fin N' → Bool} {X : Type} [Fintype X] [DecidableEq X]

theorem expand_sum {lX : (F.Tup sort' → ℂ) → Matrix X X ℂ} (hX : ∀ η, lX η = ∑ a, η a • lX (Pi.single a 1))
    {ι : Type} [Fintype ι] (c : ι → ℂ) (η : ι → F.Tup sort' → ℂ) :
    lX (∑ i, c i • η i) = ∑ i, c i • lX (η i) := by
  rw [hX]
  simp only [hX (η _), Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem expand_smul {lX : (F.Tup sort' → ℂ) → Matrix X X ℂ} (hX : ∀ η, lX η = ∑ a, η a • lX (Pi.single a 1))
    (c : ℂ) (η : F.Tup sort' → ℂ) : lX (c • η) = c • lX η := by
  rw [hX, hX η, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]

end ListTools

section Forward

variable (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ev" => legCap (shoreKindCharts M) sort pc
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl

/-- **The padding on the paddings**: `f⁺ C_{T₁} = C_{T₂} (P ⊗ f ⊗ Q)`. -/
theorem padMap_mul_padConc (hpc : IsPlace M sort pc) {T₁ T₂ : List Bool}
    {f : Matrix (Gs × strType q T₂) (Gs × strType q T₁) ℂ} (hf : NBimodMap M sort T₁ T₂ f) :
    padMap Ks sort pc f * padConc Ks sort T₁ = padConc Ks sort T₂ * ((Pm ⊗ₖ f) ⊗ₖ Qh) := by
  obtain ⟨hp, hcent, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  set O := ((1 : Matrix Gm Gm ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Gh Gh ℂ) with hO
  set L₁ := (Pm ⊗ₖ (1 : Matrix (Gs × strType q T₁) (Gs × strType q T₁) ℂ)) ⊗ₖ Qh with hL₁
  set L₂ := (Pm ⊗ₖ (1 : Matrix (Gs × strType q T₂) (Gs × strType q T₂) ℂ)) ⊗ₖ Qh with hL₂
  have hCO : padConc Ks sort T₂ * O = padCore Ks sort f * padConc Ks sort T₁ := padConc_one_kron Ks sort f hf.1 hf.2
  have hR₁ : returning Ks sort pc (padded T₁) * padConc Ks sort T₁ = padConc Ks sort T₁ * L₁ :=
    returning_padConc Ks sort pc T₁
  have hR₂ : returning Ks sort pc (padded T₂) * padConc Ks sort T₂ = padConc Ks sort T₂ * L₂ :=
    returning_padConc Ks sort pc T₂
  have hW : L₂ * O * L₁ = (Pm ⊗ₖ f) ⊗ₖ Qh := by
    rw [hL₁, hL₂, hO, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, hP, hQ]
  calc padMap Ks sort pc f * padConc Ks sort T₁
      = returning Ks sort pc (padded T₂) * padCore Ks sort f * (returning Ks sort pc (padded T₁) *
          padConc Ks sort T₁) := by rw [padMap_eq_core Ks sort pc f, Matrix.mul_assoc]
    _ = returning Ks sort pc (padded T₂) * (padCore Ks sort f * padConc Ks sort T₁) * L₁ := by
        rw [hR₁]; simp only [Matrix.mul_assoc]
    _ = (returning Ks sort pc (padded T₂) * padConc Ks sort T₂) * O * L₁ := by
        rw [← hCO]; simp only [Matrix.mul_assoc]
    _ = padConc Ks sort T₂ * (L₂ * O * L₁) := by rw [hR₂]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW]

/-- The padding on padded product vectors: `f⁺ C_{T₁}(a ⊗ u ⊗ b) = C_{T₂}(P a ⊗ f u ⊗ Q b)`. -/
theorem padMap_padConc_mulVec (hpc : IsPlace M sort pc) {T₁ T₂ : List Bool}
    {f : Matrix (Gs × strType q T₂) (Gs × strType q T₁) ℂ} (hf : NBimodMap M sort T₁ T₂ f)
    (a : Gm → ℂ) (u : Gs × strType q T₁ → ℂ) (b : Gh → ℂ) :
    padMap Ks sort pc f *ᵥ (padConc Ks sort T₁ *ᵥ fun r => (a r.1.1 * u r.1.2) * b r.2) =
      padConc Ks sort T₂ *ᵥ fun r => ((Pm *ᵥ a) r.1.1 * (f *ᵥ u) r.1.2) * (Qh *ᵥ b) r.2 := by
  rw [Matrix.mulVec_mulVec, padMap_mul_padConc M sort pc hpc hf, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec_l,
    kron_mulVec_prodVec]

theorem padMap_cut (T₁ T₂ : List Bool) (hRR : ∀ T : List Bool, returning Ks sort pc (padded T) *
      returning Ks sort pc (padded T) = returning Ks sort pc (padded T))
    (f : Matrix (Gs × strType q T₂) (Gs × strType q T₁) ℂ) :
    returning Ks sort pc (padded T₂) * padMap Ks sort pc f * returning Ks sort pc (padded T₁) = padMap Ks sort pc f := by
  have e : padMap Ks sort pc f = returning Ks sort pc (padded T₂) * padCore Ks sort f *
      returning Ks sort pc (padded T₁) := padMap_eq_core Ks sort pc f
  rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR, Matrix.mul_assoc _ (returning Ks sort pc (padded T₁)), hRR]

/-- **The padding of a map that commutes with the two actions of the list algebra commutes with the two actions of
the host.** -/
theorem padMap_hostBimod (hpc : IsPlace M sort pc) {T₁ T₂ : List Bool}
    {f : Matrix (Gs × strType q T₂) (Gs × strType q T₁) ℂ} (hf : NBimodMap M sort T₁ T₂ f) :
    HostBimodMap M sort pc T₁ T₂ (padMap Ks sort pc f) := by
  obtain ⟨hp, hcent, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  have hRR := fun T : List Bool => returning_idem_of hpc (padded T)
  have hcut := padMap_cut M sort pc T₁ T₂ hRR f
  have hFp : padMap Ks sort pc f * returning Ks sort pc (padded T₁) = padMap Ks sort pc f := by
    conv_lhs => rw [← hcut]
    rw [Matrix.mul_assoc, hRR, hcut]
  set Z := εE ⊗ₖ padConc Ks sort T₁ with hZ
  set Z' := padConc Ks sort T₁ ⊗ₖ εE with hZ'
  have hZZ : Z * Zᴴ = 1 := by
    rw [hZ, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, strConcatTo_coisometry,
      padConc_coisometry_gen Ks sort T₁, Matrix.one_kronecker_one]
  have hZZ' : Z' * Z'ᴴ = 1 := by
    rw [hZ', Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, strConcatTo_coisometry,
      padConc_coisometry_gen Ks sort T₁, Matrix.one_kronecker_one]
  have hc : ∀ (A : Matrix (Gs × strType q [true]) (Gs × strType q [true]) ℂ) (η : Gs → ℂ) (x : Gm → ℂ),
      Pm *ᵥ (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η *ᵥ (Pm *ᵥ x)) =
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η *ᵥ (Pm *ᵥ x) := by
    intro A η x
    have hcm := adjLeft_adjRight_comm (F := shoreFamily M) (sort := sort)
      (KindCharts.strCarrier (shoreKindCharts M) [true]) pc η
    rw [Matrix.mulVec_mulVec]
    erw [hcm]
    rw [← Matrix.mulVec_mulVec, idem_mulVec hP]
  have hcH : ∀ (η : Gs → ℂ) (y : Gh → ℂ),
      Qh *ᵥ (adjLeft (Y := strType q [false]) (shoreFamily M) sort η *ᵥ (Qh *ᵥ y)) =
        adjLeft (Y := strType q [false]) (shoreFamily M) sort η *ᵥ (Qh *ᵥ y) := by
    intro η y
    have hcm := adjLeft_adjRight_comm (F := shoreFamily M) (sort := sort)
      (KindCharts.strCarrier (shoreKindCharts M) [false]) η pc
    rw [Matrix.mulVec_mulVec]
    erw [← hcm]
    rw [← Matrix.mulVec_mulVec, idem_mulVec hQ]
  refine ⟨hcut, ?_, ?_⟩
  · suffices h : padMap Ks sort pc f * hostLeft M sort pc T₁ * Z =
        hostLeft M sort pc T₂ * ((1 : Matrix (Gs × strType q (padded [])) (Gs × strType q (padded [])) ℂ) ⊗ₖ
          padMap Ks sort pc f) * Z by
      calc padMap Ks sort pc f * hostLeft M sort pc T₁
          = padMap Ks sort pc f * hostLeft M sort pc T₁ * (Z * Zᴴ) := by rw [hZZ, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hZZ, Matrix.mul_one]
    refine matrix_ext_prod5l fun x₁ y₁ x₂ u y₂ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hv : Z *ᵥ (fun p => (x₁ p.1.1 * y₁ p.1.2) * ((x₂ p.2.1.1 * u p.2.1.2) * y₂ p.2.2)) =
        fun p => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 * (padConc Ks sort T₁ *ᵥ fun r => (x₂ r.1.1 * u r.1.2) * y₂ r.2) p.2 :=
      kron_mulVec_prodVec _ _ (fun r : Gm × Gh => x₁ r.1 * y₁ r.2)
        (fun r : (Gm × (Gs × strType q T₁)) × Gh => (x₂ r.1.1 * u r.1.2) * y₂ r.2)
    rw [hv, hostLeft_padConc_mulVec, Matrix.mulVec_mulVec, hFp, padMap_padConc_mulVec M sort pc hpc hf,
      kron_mulVec_prodVec, Matrix.one_mulVec, padMap_padConc_mulVec M sort pc hpc hf, hostLeft_padConc_mulVec,
      returning_padConc_mulVec, legCap_cutM_mulVec M sort pc hpc]
    simp only [idem_mulVec hP, idem_mulVec hQ, hc]
  · suffices h : padMap Ks sort pc f * hostRight M sort pc T₁ * Z' =
        hostRight M sort pc T₂ * (padMap Ks sort pc f ⊗ₖ
          (1 : Matrix (Gs × strType q (padded [])) (Gs × strType q (padded [])) ℂ)) * Z' by
      calc padMap Ks sort pc f * hostRight M sort pc T₁
          = padMap Ks sort pc f * hostRight M sort pc T₁ * (Z' * Z'ᴴ) := by rw [hZZ', Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hZZ', Matrix.mul_one]
    refine matrix_ext_prod5r fun x₁ u y₁ x₂ y₂ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hv : Z' *ᵥ (fun p => ((x₁ p.1.1.1 * u p.1.1.2) * y₁ p.1.2) * (x₂ p.2.1 * y₂ p.2.2)) =
        fun p => (padConc Ks sort T₁ *ᵥ fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2) p.1 * (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.2 :=
      kron_mulVec_prodVec _ _ (fun r : (Gm × (Gs × strType q T₁)) × Gh => (x₁ r.1.1 * u r.1.2) * y₁ r.2)
        (fun r : Gm × Gh => x₂ r.1 * y₂ r.2)
    rw [hv, hostRight_padConc_mulVec, Matrix.mulVec_mulVec, hFp, padMap_padConc_mulVec M sort pc hpc hf,
      kron_mulVec_prodVec, Matrix.one_mulVec, padMap_padConc_mulVec M sort pc hpc hf, hostRight_padConc_mulVec,
      returning_padConc_mulVec, legCap_cutH_mulVec M sort pc hpc]
    simp only [idem_mulVec hP, idem_mulVec hQ, hcH]

end Forward

/-! ### The inverse of the padding -/

section Inverse

variable (M : pair.ShoreMatrices C finite charts) {n : ℕ} (sort : Fin (n + 2) → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ev" => legCap (shoreKindCharts M) sort pc
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "κ" => legKappa M sort pc

/-- The padded product vector `x ⊗ u ⊗ y` as a map of `u`. -/
def padIns (T : List Bool) (x : Gm → ℂ) (y : Gh → ℂ) :
    Matrix ((Gm × (Gs × strType q T)) × Gh) (Gs × strType q T) ℂ :=
  Matrix.of fun i v => (x i.1.1 * (if i.1.2 = v then 1 else 0)) * y i.2

theorem padIns_mulVec (T : List Bool) (x : Gm → ℂ) (y : Gh → ℂ) (u : Gs × strType q T → ℂ) :
    padIns M sort T x y *ᵥ u = fun i => (x i.1.1 * u i.1.2) * y i.2 := by
  funext i
  simp only [padIns, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The coordinate of a padded vector at `a₀ ⊗ · ⊗ b₀`. -/
def selM (T : List Bool) (a₀ : Gm) (b₀ : Gh) : Matrix (Gs × strType q T) ((Gm × (Gs × strType q T)) × Gh) ℂ :=
  Matrix.of fun v i => if i.1.1 = a₀ ∧ i.1.2 = v ∧ i.2 = b₀ then 1 else 0

theorem selM_mulVec (T : List Bool) (a₀ : Gm) (b₀ : Gh) (a : Gm → ℂ) (v : Gs × strType q T → ℂ) (b : Gh → ℂ) :
    selM M sort T a₀ b₀ *ᵥ (fun i => (a i.1.1 * v i.1.2) * b i.2) = (a a₀ * b b₀) • v := by
  funext w
  simp only [selM, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ((a₀, w), b₀)]
  · simp only [and_self, ite_true, one_mul]; ring
  · intro j _ hj
    have : ¬ (j.1.1 = a₀ ∧ j.1.2 = w ∧ j.2 = b₀) := by
      rintro ⟨h1, h2, h3⟩
      exact hj (Prod.ext (Prod.ext h1 h2) h3)
    simp [this]
  · simp

/-- **The caps of the two legs**: `D_{h,m}(a ⊗ v ⊗ b) = l(ev(h ⊗ a)) r(ev(b ⊗ m)) v`. -/
def capBoth (T : List Bool) (h : Gh → ℂ) (m : Gm → ℂ) :
    Matrix (Gs × strType q T) ((Gm × (Gs × strType q T)) × Gh) ℂ :=
  ∑ a₀ : Gm, ∑ b₀ : Gh, (adjLeft (Y := strType q T) (shoreFamily M) sort
      (ev *ᵥ fun r => h r.1 * (Pi.single a₀ 1 : Gm → ℂ) r.2) *
    adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)
      (ev *ᵥ fun r => (Pi.single b₀ 1 : Gh → ℂ) r.1 * m r.2)) * selM M sort T a₀ b₀

theorem prodVec_expand_right {A B : Type} [Fintype B] [DecidableEq B] (h : A → ℂ) (a : B → ℂ) :
    (fun r : A × B => h r.1 * a r.2) = ∑ a₀, a a₀ • fun r : A × B => h r.1 * (Pi.single a₀ 1 : B → ℂ) r.2 := by
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem prodVec_expand_left {A B : Type} [Fintype A] [DecidableEq A] (b : A → ℂ) (m : B → ℂ) :
    (fun r : A × B => b r.1 * m r.2) = ∑ b₀, b b₀ • fun r : A × B => (Pi.single b₀ 1 : A → ℂ) r.1 * m r.2 := by
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem capBoth_mulVec (T : List Bool) (h : Gh → ℂ) (m : Gm → ℂ) (a : Gm → ℂ) (v : Gs × strType q T → ℂ)
    (b : Gh → ℂ) :
    capBoth M sort pc T h m *ᵥ (fun i => (a i.1.1 * v i.1.2) * b i.2) =
      adjLeft (Y := strType q T) (shoreFamily M) sort (ev *ᵥ fun r => h r.1 * a r.2) *ᵥ
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (ev *ᵥ fun r => b r.1 * m r.2) *ᵥ v) := by
  have eA : ev *ᵥ (fun r => h r.1 * a r.2) = ∑ a₀, a a₀ • ev *ᵥ (fun r => h r.1 * (Pi.single a₀ 1 : Gm → ℂ) r.2) := by
    conv_lhs => rw [prodVec_expand_right h a]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  have eB : ev *ᵥ (fun r => b r.1 * m r.2) = ∑ b₀, b b₀ • ev *ᵥ (fun r => (Pi.single b₀ 1 : Gh → ℂ) r.1 * m r.2) := by
    conv_lhs => rw [prodVec_expand_left b m]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  rw [eA, eB, expand_sum (isLeftActionOf_adjLeft (Y := strType q T) (F := shoreFamily M) (sort := sort)).expand,
    expand_sum (isRightActionOf_adjRight (sort := sort) (F := shoreFamily M) ((shoreKindCharts M).strCarrier T)).expand]
  unfold capBoth
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, selM_mulVec, Matrix.mulVec_smul,
    smul_smul, Matrix.mulVec_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [smul_smul, mul_comm]

theorem capBoth_insL (T : List Bool) (h : Gh → ℂ) (m : Gm → ℂ) (a : Gm → ℂ) (b : Gh → ℂ) :
    capBoth M sort pc T h m * padIns M sort T a b =
      adjLeft (Y := strType q T) (shoreFamily M) sort (ev *ᵥ fun r => h r.1 * a r.2) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (ev *ᵥ fun r => b r.1 * m r.2) := by
  refine matrix_eq_of_mulVecs fun v => ?_
  rw [← Matrix.mulVec_mulVec, padIns_mulVec, capBoth_mulVec, Matrix.mulVec_mulVec]

theorem legM_rM_comm (hpc : IsPlace M sort pc) (η : Gs → ℂ) (x : Gm → ℂ) :
    Pm *ᵥ (rM η *ᵥ (Pm *ᵥ x)) = rM η *ᵥ (Pm *ᵥ x) := by
  obtain ⟨hp, hcent, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  have hcm := adjLeft_adjRight_comm (F := shoreFamily M) (sort := sort)
    (KindCharts.strCarrier (shoreKindCharts M) [true]) pc η
  rw [Matrix.mulVec_mulVec]
  erw [hcm]
  rw [← Matrix.mulVec_mulVec, idem_mulVec hP]

theorem legH_lH_comm (hpc : IsPlace M sort pc) (η : Gs → ℂ) (y : Gh → ℂ) :
    Qh *ᵥ (lH η *ᵥ (Qh *ᵥ y)) = lH η *ᵥ (Qh *ᵥ y) := by
  obtain ⟨hp, hcent, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  have hcm := adjLeft_adjRight_comm (F := shoreFamily M) (sort := sort)
    (KindCharts.strCarrier (shoreKindCharts M) [false]) η pc
  rw [Matrix.mulVec_mulVec]
  erw [← hcm]
  rw [← Matrix.mulVec_mulVec, idem_mulVec hQ]

theorem padConc_balUH_mulVec (T : List Bool) (η : Gs → ℂ) (a : Gm → ℂ) (u : Gs × strType q T → ℂ) (b : Gh → ℂ) :
    padConc Ks sort T *ᵥ (fun p => (a p.1.1 *
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η *ᵥ u) p.1.2) * b p.2) =
      padConc Ks sort T *ᵥ fun p => (a p.1.1 * u p.1.2) * (lH η *ᵥ b) p.2 := by
  have h0 : padConc Ks sort T * (((1 : Matrix Gm Gm ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      padConc Ks sort T * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) :=
    padConc_bal_UH T η
  have e1 : (((1 : Matrix Gm Gm ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) ⊗ₖ
      (1 : Matrix Gh Gh ℂ)) *ᵥ (fun p : (Gm × (Gs × strType q T)) × Gh => (a p.1.1 * u p.1.2) * b p.2) =
      fun p => (a p.1.1 * (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η *ᵥ u) p.1.2) * b p.2 := by
    rw [kron_mulVec_prodVec_l, kron_mulVec_prodVec, Matrix.one_mulVec, Matrix.one_mulVec]
  have e2 : ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) *ᵥ
      (fun p : (Gm × (Gs × strType q T)) × Gh => (a p.1.1 * u p.1.2) * b p.2) =
      fun p => (a p.1.1 * u p.1.2) * (lH η *ᵥ b) p.2 := by
    rw [kron_mulVec_prodVec_l, Matrix.one_mulVec]
  rw [← e1, Matrix.mulVec_mulVec, h0, ← Matrix.mulVec_mulVec, e2]

/-- **The two actions of the host on both sides of a padded string**: `t ↦ [x, h] t [m, y]`. -/
def hostLR (T : List Bool) (x : Gm → ℂ) (h : Gh → ℂ) (m : Gm → ℂ) (y : Gh → ℂ) :
    Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ :=
  hostLeft M sort pc T * vecBesideL (Y := Gs × strType q (padded T)) (εE *ᵥ fun r => x r.1 * h r.2) *
    (hostRight M sort pc T * vecBesideR (X := Gs × strType q (padded T)) (εE *ᵥ fun r => m r.1 * y r.2))

/-- **`[x, h] C_T(w) [m, y] = C_T(P x ⊗ D_{h,m} w ⊗ Q y)`.** -/
theorem hostLR_padConc (hpc : IsPlace M sort pc) (T : List Bool) (x : Gm → ℂ) (h : Gh → ℂ) (m : Gm → ℂ)
    (y : Gh → ℂ) :
    hostLR M sort pc T x h m y * padConc Ks sort T =
      padConc Ks sort T * padIns M sort T (Pm *ᵥ x) (Qh *ᵥ y) * capBoth M sort pc T h m := by
  obtain ⟨hp, hcent, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  refine matrix_ext_prod3l fun a v b => ?_
  unfold hostLR
  simp only [← Matrix.mulVec_mulVec, vecBesideR_mulVec, vecBesideL_mulVec]
  rw [hostRight_padConc_mulVec, returning_padConc_mulVec, hostLeft_padConc_mulVec, returning_padConc_mulVec,
    capBoth_mulVec, padIns_mulVec]
  simp only [idem_mulVec hP, idem_mulVec hQ, legCap_cutM_mulVec M sort pc hpc, legM_rM_comm M sort pc hpc,
    legH_lH_comm M sort pc hpc]
  rw [← padConc_balance_mulVec, ← padConc_balUH_mulVec]
  have hcm := adjLeft_adjRight_comm (F := shoreFamily M) (sort := sort) (Y := strType q T)
    ((shoreKindCharts M).strCarrier T) (ev *ᵥ fun r => h r.1 * a r.2) (ev *ᵥ fun r => b r.1 * m r.2)
  have key : adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (ev *ᵥ fun r => b r.1 * m r.2) *ᵥ
      (adjLeft (Y := strType q T) (shoreFamily M) sort (ev *ᵥ fun r => h r.1 * a r.2) *ᵥ v) =
      adjLeft (Y := strType q T) (shoreFamily M) sort (ev *ᵥ fun r => h r.1 * a r.2) *ᵥ
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (ev *ᵥ fun r => b r.1 * m r.2) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcm]
  rw [key]

theorem kappa_ev_sum {lam : ℂ} (hgram : ev * evᴴ = lam • 1) :
    ∑ i : Gh × Gm, κ i • (ev *ᵥ fun r => (Pi.single i.1 1 : Gh → ℂ) r.1 * (Pi.single i.2 1 : Gm → ℂ) r.2) =
      lam • (shoreFamily M).frameUnit sort := by
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  rw [kappa_basis_sum M sort pc, legKappa, Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **The cup on both legs**: `∑ κ_r κ_{r'} l(ev(h_r ⊗ x_r)) r(ev(h_{r'} ⊗ x_{r'})) = λ₀²`. -/
theorem kappa_lr_sum {lam : ℂ} (hgram : ev * evᴴ = lam • 1) (T : List Bool) :
    ∑ r : Gh × Gm, ∑ r' : Gh × Gm, (κ r * κ r') •
      (adjLeft (Y := strType q T) (shoreFamily M) sort
          (ev *ᵥ fun s => (Pi.single r.1 1 : Gh → ℂ) s.1 * (Pi.single r.2 1 : Gm → ℂ) s.2) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)
          (ev *ᵥ fun s => (Pi.single r'.1 1 : Gh → ℂ) s.1 * (Pi.single r'.2 1 : Gm → ℂ) s.2)) =
      (lam * lam) • (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) := by
  have e : ∀ r : Gh × Gm, ∑ r' : Gh × Gm, (κ r * κ r') •
      (adjLeft (Y := strType q T) (shoreFamily M) sort
          (ev *ᵥ fun s => (Pi.single r.1 1 : Gh → ℂ) s.1 * (Pi.single r.2 1 : Gm → ℂ) s.2) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)
          (ev *ᵥ fun s => (Pi.single r'.1 1 : Gh → ℂ) s.1 * (Pi.single r'.2 1 : Gm → ℂ) s.2)) =
      (κ r • adjLeft (Y := strType q T) (shoreFamily M) sort
          (ev *ᵥ fun s => (Pi.single r.1 1 : Gh → ℂ) s.1 * (Pi.single r.2 1 : Gm → ℂ) s.2)) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) (lam • (shoreFamily M).frameUnit sort) := by
    intro r
    rw [← kappa_ev_sum M sort pc hgram, expand_sum (isRightActionOf_adjRight (sort := sort) (F := shoreFamily M)
      ((shoreKindCharts M).strCarrier T)).expand, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [e]
  rw [← Finset.sum_mul, ← kappa_ev_sum M sort pc hgram, ← expand_sum (isLeftActionOf_adjLeft (Y := strType q T)
    (F := shoreFamily M) (sort := sort)).expand, kappa_ev_sum M sort pc hgram,
    expand_smul (isLeftActionOf_adjLeft (Y := strType q T) (F := shoreFamily M) (sort := sort)).expand,
    expand_smul (isRightActionOf_adjRight (sort := sort) (F := shoreFamily M) ((shoreKindCharts M).strCarrier T)).expand,
    adjLeft_unit, adjRight_unit, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

/-- **A map that commutes with the actions of the host commutes with `[x, h] · [m, y]`.** -/
theorem hostLR_comm {T₁ T₂ : List Bool} {F : Matrix (Gs × strType q (padded T₂)) (Gs × strType q (padded T₁)) ℂ}
    (hF : HostBimodMap M sort pc T₁ T₂ F) (x : Gm → ℂ) (h : Gh → ℂ) (m : Gm → ℂ) (y : Gh → ℂ) :
    F * hostLR M sort pc T₁ x h m y = hostLR M sort pc T₂ x h m y * F := by
  unfold hostLR
  set cL := vecBesideL (Y := Gs × strType q (padded T₁)) (εE *ᵥ fun r => x r.1 * h r.2) with hcL
  set cR := vecBesideR (X := Gs × strType q (padded T₁)) (εE *ᵥ fun r => m r.1 * y r.2) with hcR
  set cL' := vecBesideL (Y := Gs × strType q (padded T₂)) (εE *ᵥ fun r => x r.1 * h r.2) with hcL'
  set cR' := vecBesideR (X := Gs × strType q (padded T₂)) (εE *ᵥ fun r => m r.1 * y r.2) with hcR'
  have e1 : ((1 : Matrix (Gs × strType q (padded [])) (Gs × strType q (padded [])) ℂ) ⊗ₖ F) * cL = cL' * F :=
    one_kron_vecBesideL _ F
  have e2 : (F ⊗ₖ (1 : Matrix (Gs × strType q (padded [])) (Gs × strType q (padded [])) ℂ)) * cR = cR' * F :=
    kron_one_vecBesideR _ F
  calc F * (hostLeft M sort pc T₁ * cL * (hostRight M sort pc T₁ * cR))
      = (F * hostLeft M sort pc T₁) * cL * (hostRight M sort pc T₁ * cR) := by simp only [Matrix.mul_assoc]
    _ = hostLeft M sort pc T₂ * (((1 : Matrix (Gs × strType q (padded [])) (Gs × strType q (padded [])) ℂ) ⊗ₖ F) *
          cL) * (hostRight M sort pc T₁ * cR) := by rw [hF.2.1]; simp only [Matrix.mul_assoc]
    _ = hostLeft M sort pc T₂ * cL' * ((F * hostRight M sort pc T₁) * cR) := by rw [e1]; simp only [Matrix.mul_assoc]
    _ = hostLeft M sort pc T₂ * cL' * (hostRight M sort pc T₂ *
          ((F ⊗ₖ (1 : Matrix (Gs × strType q (padded [])) (Gs × strType q (padded [])) ℂ)) * cR)) := by
        rw [hF.2.2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e2]; simp only [Matrix.mul_assoc]

theorem padIns_lin_left (T : List Bool) (a : Gm → ℂ) (b : Gh → ℂ) :
    padIns M sort T a b = ∑ g, a g • padIns M sort T (Pi.single g 1) b := by
  ext i v
  simp only [padIns, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i.1.1]
  · rw [Pi.single_eq_same]; ring
  · intro g _ hg; rw [Pi.single_eq_of_ne (Ne.symm hg)]; ring
  · simp

theorem padIns_lin_right (T : List Bool) (a : Gm → ℂ) (b : Gh → ℂ) :
    padIns M sort T a b = ∑ g, b g • padIns M sort T a (Pi.single g 1) := by
  ext i v
  simp only [padIns, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i.2]
  · rw [Pi.single_eq_same]; ring
  · intro g _ hg; rw [Pi.single_eq_of_ne (Ne.symm hg)]; ring
  · simp

theorem capBoth_lin_left (T : List Bool) (h : Gh → ℂ) (m : Gm → ℂ) :
    capBoth M sort pc T h m = ∑ g, h g • capBoth M sort pc T (Pi.single g 1) m := by
  refine matrix_ext_prod3l fun a v b => ?_
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, capBoth_mulVec]
  have e : ev *ᵥ (fun r => h r.1 * a r.2) = ∑ g, h g • ev *ᵥ (fun r => (Pi.single g 1 : Gh → ℂ) r.1 * a r.2) := by
    conv_lhs => rw [prodVec_expand_left h a]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  rw [e, expand_sum (isLeftActionOf_adjLeft (Y := strType q T) (F := shoreFamily M) (sort := sort)).expand,
    Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

theorem capBoth_lin_right (T : List Bool) (h : Gh → ℂ) (m : Gm → ℂ) :
    capBoth M sort pc T h m = ∑ g, m g • capBoth M sort pc T h (Pi.single g 1) := by
  refine matrix_ext_prod3l fun a v b => ?_
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, capBoth_mulVec]
  have e : ev *ᵥ (fun r => b r.1 * m r.2) = ∑ g, m g • ev *ᵥ (fun r => b r.1 * (Pi.single g 1 : Gm → ℂ) r.2) := by
    conv_lhs => rw [prodVec_expand_right b m]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  rw [e, expand_sum (isRightActionOf_adjRight (sort := sort) (F := shoreFamily M)
    ((shoreKindCharts M).strCarrier T)).expand, Matrix.sum_mulVec, Matrix.mulVec_sum]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul]

theorem capBoth_left_act (T : List Bool) (η : Gs → ℂ) (h : Gh → ℂ) (m : Gm → ℂ) :
    capBoth M sort pc T (lH η *ᵥ h) m = adjLeft (Y := strType q T) (shoreFamily M) sort η * capBoth M sort pc T h m := by
  unfold capBoth
  simp only [legCap_left_mulVec, adjLeft_mul, Matrix.mul_sum, Matrix.mul_assoc]

theorem capBoth_right_act (T : List Bool) (η : Gs → ℂ) (h : Gh → ℂ) (m : Gm → ℂ) :
    capBoth M sort pc T h (rM η *ᵥ m) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * capBoth M sort pc T h m := by
  unfold capBoth
  simp only [legCap_right_mulVec, adjRight_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun b₀ _ => ?_
  have hcm := adjLeft_adjRight_comm (F := shoreFamily M) (sort := sort) (Y := strType q T)
    ((shoreKindCharts M).strCarrier T) (ev *ᵥ fun r => h r.1 * (Pi.single a₀ 1 : Gm → ℂ) r.2) η
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcm]

theorem padIns_left_act (T : List Bool) (η : Gs → ℂ) (a : Gm → ℂ) (b : Gh → ℂ) :
    padConc Ks sort T * padIns M sort T a b * adjLeft (Y := strType q T) (shoreFamily M) sort η =
      padConc Ks sort T * padIns M sort T (rM η *ᵥ a) b := by
  have h0 : padConc Ks sort T * (((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) sort η) ⊗ₖ
      (1 : Matrix Gh Gh ℂ)) = padConc Ks sort T *
        ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) :=
    padConc_bal_MU T η
  refine matrix_eq_of_mulVecs fun v => ?_
  have e1 : padIns M sort T a b * adjLeft (Y := strType q T) (shoreFamily M) sort η =
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) sort η) ⊗ₖ
        (1 : Matrix Gh Gh ℂ)) * padIns M sort T a b := by
    refine matrix_eq_of_mulVecs fun w => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, padIns_mulVec, padIns_mulVec, kron_mulVec_prodVec_l,
      kron_mulVec_prodVec, Matrix.one_mulVec, Matrix.one_mulVec]
  have e2 : ((rM η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      padIns M sort T a b = padIns M sort T (rM η *ᵥ a) b := by
    refine matrix_eq_of_mulVecs fun w => ?_
    rw [← Matrix.mulVec_mulVec, padIns_mulVec, padIns_mulVec, kron_mulVec_prodVec_l, kron_mulVec_prodVec,
      Matrix.one_mulVec, Matrix.one_mulVec]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, h0, Matrix.mul_assoc, e2]

theorem padIns_right_act (T : List Bool) (η : Gs → ℂ) (a : Gm → ℂ) (b : Gh → ℂ) :
    padConc Ks sort T * padIns M sort T a b * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η =
      padConc Ks sort T * padIns M sort T a (lH η *ᵥ b) := by
  have h0 : padConc Ks sort T * (((1 : Matrix Gm Gm ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      padConc Ks sort T * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) :=
    padConc_bal_UH T η
  have e1 : padIns M sort T a b * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η =
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) ⊗ₖ
        (1 : Matrix Gh Gh ℂ)) * padIns M sort T a b := by
    refine matrix_eq_of_mulVecs fun w => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, padIns_mulVec, padIns_mulVec, kron_mulVec_prodVec_l,
      kron_mulVec_prodVec, Matrix.one_mulVec, Matrix.one_mulVec]
  have e2 : ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ lH η) *
      padIns M sort T a b = padIns M sort T a (lH η *ᵥ b) := by
    refine matrix_eq_of_mulVecs fun w => ?_
    rw [← Matrix.mulVec_mulVec, padIns_mulVec, padIns_mulVec, kron_mulVec_prodVec_l, Matrix.one_mulVec]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, h0, Matrix.mul_assoc, e2]

/-- **The inverse of the padding**:
`f = λ₀^{-2} ∑ κ_r κ_{r'} D_{h_r, x_{r'}} C_{T₂}^* F C_{T₁} (x_r ⊗ · ⊗ h_{r'})`, that is
`λ₀^{-2} (ev ⊗ 1 ⊗ ev)(1_H ⊗ F ⊗ 1_M)(ev^* ⊗ 1 ⊗ ev^*)` read on the paddings. -/
def unpad (lam : ℂ) (T₁ T₂ : List Bool) (F : Matrix (Gs × strType q (padded T₂)) (Gs × strType q (padded T₁)) ℂ) :
    Matrix (Gs × strType q T₂) (Gs × strType q T₁) ℂ :=
  (lam⁻¹ * lam⁻¹) • ∑ r : Gh × Gm, ∑ r' : Gh × Gm, (κ r * κ r') •
    (capBoth M sort pc T₂ (Pi.single r.1 1) (Pi.single r'.2 1) *
      ((padConc Ks sort T₂)ᴴ * F * padConc Ks sort T₁) * padIns M sort T₁ (Pi.single r.2 1) (Pi.single r'.1 1))

/-- **The two-sided cup on a padded product vector**: `∑ κ_r κ_{r'} [x, h_r] C(x_r ⊗ · ⊗ h_{r'}) [x_{r'}, y] = λ₀² C(P x ⊗ · ⊗ Q y)`. -/
theorem padConc_insL_eq (hpc : IsPlace M sort pc) {lam : ℂ} (hgram : ev * evᴴ = lam • 1) (hlam : lam ≠ 0)
    (T : List Bool) (x : Gm → ℂ) (y : Gh → ℂ) :
    padConc Ks sort T * padIns M sort T (Pm *ᵥ x) (Qh *ᵥ y) =
      (lam⁻¹ * lam⁻¹) • ∑ r : Gh × Gm, ∑ r' : Gh × Gm, (κ r * κ r') •
        (hostLR M sort pc T x (Pi.single r.1 1) (Pi.single r'.2 1) y * padConc Ks sort T *
          padIns M sort T (Pi.single r.2 1) (Pi.single r'.1 1)) := by
  have e : ∀ r r' : Gh × Gm, hostLR M sort pc T x (Pi.single r.1 1) (Pi.single r'.2 1) y * padConc Ks sort T *
      padIns M sort T (Pi.single r.2 1) (Pi.single r'.1 1) = padConc Ks sort T * padIns M sort T (Pm *ᵥ x) (Qh *ᵥ y) *
        (adjLeft (Y := strType q T) (shoreFamily M) sort
            (ev *ᵥ fun s => (Pi.single r.1 1 : Gh → ℂ) s.1 * (Pi.single r.2 1 : Gm → ℂ) s.2) *
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)
            (ev *ᵥ fun s => (Pi.single r'.1 1 : Gh → ℂ) s.1 * (Pi.single r'.2 1 : Gm → ℂ) s.2)) := by
    intro r r'
    rw [hostLR_padConc M sort pc hpc, Matrix.mul_assoc, capBoth_insL]
  simp only [e]
  set A := padConc Ks sort T * padIns M sort T (Pm *ᵥ x) (Qh *ᵥ y) with hA
  have hsum : ∀ (X : Gh × Gm → Gh × Gm → Matrix (Gs × strType q T) (Gs × strType q T) ℂ),
      ∑ r : Gh × Gm, ∑ r' : Gh × Gm, (κ r * κ r') • (A * X r r') =
        A * ∑ r : Gh × Gm, ∑ r' : Gh × Gm, (κ r * κ r') • X r r' := by
    intro X
    simp only [Matrix.mul_sum, Matrix.mul_smul]
  rw [hsum, kappa_lr_sum M sort pc hgram, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    show lam⁻¹ * lam⁻¹ * (lam * lam) = 1 by field_simp, one_smul]

/-- **A map that commutes with the actions of the host is the padding of its inverse, on the paddings**:
`F C_{T₁} = C_{T₂} (P ⊗ f ⊗ Q)` for `f = unpad F`. -/
theorem host_padConc_unpad (hpc : IsPlace M sort pc) {lam : ℂ} (hgram : ev * evᴴ = lam • 1) (hlam : lam ≠ 0)
    {T₁ T₂ : List Bool} {F : Matrix (Gs × strType q (padded T₂)) (Gs × strType q (padded T₁)) ℂ}
    (hF : HostBimodMap M sort pc T₁ T₂ F) :
    F * padConc Ks sort T₁ = padConc Ks sort T₂ * ((Pm ⊗ₖ unpad M sort pc lam T₁ T₂ F) ⊗ₖ Qh) := by
  obtain ⟨hp, hcent, hQh, hQ, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  have hRR := fun T : List Bool => returning_idem_of hpc (padded T)
  have hFp : F * returning Ks sort pc (padded T₁) = F := by
    conv_lhs => rw [← hF.1]
    rw [Matrix.mul_assoc, hRR, hF.1]
  have key : ∀ (x : Gm → ℂ) (y : Gh → ℂ), F * padConc Ks sort T₁ * padIns M sort T₁ x y =
      padConc Ks sort T₂ * padIns M sort T₂ (Pm *ᵥ x) (Qh *ᵥ y) * unpad M sort pc lam T₁ T₂ F := by
    intro x y
    have hL : (Pm ⊗ₖ (1 : Matrix (Gs × strType q T₁) (Gs × strType q T₁) ℂ)) ⊗ₖ Qh * padIns M sort T₁ x y =
        padIns M sort T₁ (Pm *ᵥ x) (Qh *ᵥ y) := by
      refine matrix_eq_of_mulVecs fun w => ?_
      rw [← Matrix.mulVec_mulVec, padIns_mulVec, padIns_mulVec, kron_mulVec_prodVec_l, kron_mulVec_prodVec,
        Matrix.one_mulVec]
    have h1 : F * padConc Ks sort T₁ * padIns M sort T₁ x y =
        F * (padConc Ks sort T₁ * padIns M sort T₁ (Pm *ᵥ x) (Qh *ᵥ y)) := by
      calc F * padConc Ks sort T₁ * padIns M sort T₁ x y
          = (F * returning Ks sort pc (padded T₁)) * padConc Ks sort T₁ * padIns M sort T₁ x y := by rw [hFp]
        _ = F * (padConc Ks sort T₁ * ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T₁) (Gs × strType q T₁) ℂ)) ⊗ₖ Qh *
              padIns M sort T₁ x y)) := by
            rw [Matrix.mul_assoc F, returning_padConc]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL]
    have hCC : padConc Ks sort T₂ * (padConc Ks sort T₂)ᴴ = 1 := padConc_coisometry_gen Ks sort T₂
    have h2 : ∀ r r' : Gh × Gm, F * (hostLR M sort pc T₁ x (Pi.single r.1 1) (Pi.single r'.2 1) y *
        padConc Ks sort T₁ * padIns M sort T₁ (Pi.single r.2 1) (Pi.single r'.1 1)) =
        padConc Ks sort T₂ * padIns M sort T₂ (Pm *ᵥ x) (Qh *ᵥ y) *
          (capBoth M sort pc T₂ (Pi.single r.1 1) (Pi.single r'.2 1) *
            ((padConc Ks sort T₂)ᴴ * F * padConc Ks sort T₁) * padIns M sort T₁ (Pi.single r.2 1) (Pi.single r'.1 1)) := by
      intro r r'
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hostLR_comm M sort pc hF]
      calc hostLR M sort pc T₂ x (Pi.single r.1 1) (Pi.single r'.2 1) y * F * padConc Ks sort T₁ *
            padIns M sort T₁ (Pi.single r.2 1) (Pi.single r'.1 1)
          = hostLR M sort pc T₂ x (Pi.single r.1 1) (Pi.single r'.2 1) y * (padConc Ks sort T₂ *
              (padConc Ks sort T₂)ᴴ) * F * padConc Ks sort T₁ * padIns M sort T₁ (Pi.single r.2 1) (Pi.single r'.1 1) := by
            rw [hCC, Matrix.mul_one]
        _ = (hostLR M sort pc T₂ x (Pi.single r.1 1) (Pi.single r'.2 1) y * padConc Ks sort T₂) *
              ((padConc Ks sort T₂)ᴴ * F * padConc Ks sort T₁) * padIns M sort T₁ (Pi.single r.2 1) (Pi.single r'.1 1) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hostLR_padConc M sort pc hpc]; simp only [Matrix.mul_assoc]
    rw [h1, padConc_insL_eq M sort pc hpc hgram hlam T₁ x y, Matrix.mul_smul, Matrix.mul_sum]
    simp only [Matrix.mul_sum, Matrix.mul_smul, h2]
    unfold unpad
    rw [Matrix.mul_smul, Matrix.mul_sum]
    simp only [Matrix.mul_sum, Matrix.mul_smul]
  refine matrix_ext_prod3l fun x u y => ?_
  have hv : (fun p : (Gm × (Gs × strType q T₁)) × Gh => (x p.1.1 * u p.1.2) * y p.2) = padIns M sort T₁ x y *ᵥ u :=
    (padIns_mulVec M sort T₁ x y u).symm
  have hR : (padConc Ks sort T₂ * ((Pm ⊗ₖ unpad M sort pc lam T₁ T₂ F) ⊗ₖ Qh)) *ᵥ
      (fun p : (Gm × (Gs × strType q T₁)) × Gh => (x p.1.1 * u p.1.2) * y p.2) =
      (padConc Ks sort T₂ * padIns M sort T₂ (Pm *ᵥ x) (Qh *ᵥ y) * unpad M sort pc lam T₁ T₂ F) *ᵥ u := by
    rw [← Matrix.mulVec_mulVec, kron_mulVec_prodVec_l, kron_mulVec_prodVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, padIns_mulVec]
  rw [hR, ← key, hv, Matrix.mulVec_mulVec]

/-- **The inverse of the padding commutes with the two actions of the list algebra.** -/
theorem unpad_nbimod (lam : ℂ) {T₁ T₂ : List Bool}
    (F : Matrix (Gs × strType q (padded T₂)) (Gs × strType q (padded T₁)) ℂ) :
    NBimodMap M sort T₁ T₂ (unpad M sort pc lam T₁ T₂ F) := by
  set W := (padConc Ks sort T₂)ᴴ * F with hW
  have hκ : ∀ η : Gs → ℂ, ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) *ᵥ κ = (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ κ := fun η => by
    rw [kappa_right, kappa_left]
  refine ⟨fun η => ?_, fun η => ?_⟩
  · -- the left action
    unfold unpad
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
    congr 1
    simp only [Matrix.sum_mul, Matrix.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    set Z : (Gh → ℂ) → (Gm → ℂ) → Matrix (Gs × strType q T₂) (Gs × strType q T₁) ℂ := fun h a =>
      capBoth M sort pc T₂ h (Pi.single r'.2 1) * W * (padConc Ks sort T₁ * padIns M sort T₁ a (Pi.single r'.1 1)) with hZ
    have hZ1 : ∀ h a, Z h a = ∑ g, h g • Z (Pi.single g 1) a := by
      intro h a
      simp only [hZ]
      rw [capBoth_lin_left M sort pc T₂ h]
      simp only [Matrix.sum_mul, Matrix.smul_mul]
    have hZ2 : ∀ h a, Z h a = ∑ g, a g • Z h (Pi.single g 1) := by
      intro h a
      simp only [hZ]
      rw [padIns_lin_left M sort T₁ a]
      simp only [Matrix.mul_sum, Matrix.mul_smul]
    have hs := (bilinear_slide_right Z hZ2 (rM η) κ).trans ((congrArg (fun ω => ∑ s : Gh × Gm, ω s •
      Z (Pi.single s.1 1) (Pi.single s.2 1)) (hκ η)).trans (bilinear_slide_left Z hZ1 (lH η) κ).symm)
    have e1 : ∀ r : Gh × Gm, ((κ r * κ r') • (capBoth M sort pc T₂ (Pi.single r.1 1) (Pi.single r'.2 1) *
        ((padConc Ks sort T₂)ᴴ * F * padConc Ks sort T₁) * padIns M sort T₁ (Pi.single r.2 1) (Pi.single r'.1 1))) *
          adjLeft (Y := strType q T₁) (shoreFamily M) sort η =
        κ r' • (κ r • Z (Pi.single r.1 1) (rM η *ᵥ Pi.single r.2 1)) := by
      intro r
      rw [Matrix.smul_mul, smul_smul, mul_comm (κ r)]
      congr 1
      simp only [hZ, hW]
      rw [← padIns_left_act M sort T₁ η]
      simp only [Matrix.mul_assoc]
    have e2 : ∀ r : Gh × Gm, adjLeft (Y := strType q T₂) (shoreFamily M) sort η *
        ((κ r * κ r') • (capBoth M sort pc T₂ (Pi.single r.1 1) (Pi.single r'.2 1) *
        ((padConc Ks sort T₂)ᴴ * F * padConc Ks sort T₁) * padIns M sort T₁ (Pi.single r.2 1) (Pi.single r'.1 1))) =
        κ r' • (κ r • Z (lH η *ᵥ Pi.single r.1 1) (Pi.single r.2 1)) := by
      intro r
      rw [Matrix.mul_smul, smul_smul, mul_comm (κ r)]
      congr 1
      simp only [hZ, hW]
      rw [capBoth_left_act]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun r _ => e1 r, Finset.sum_congr rfl fun r _ => e2 r, ← Finset.smul_sum,
      ← Finset.smul_sum, hs]
  · -- the right action
    unfold unpad
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    set Z : (Gh → ℂ) → (Gm → ℂ) → Matrix (Gs × strType q T₂) (Gs × strType q T₁) ℂ := fun b m =>
      capBoth M sort pc T₂ (Pi.single r.1 1) m * W * (padConc Ks sort T₁ * padIns M sort T₁ (Pi.single r.2 1) b) with hZ
    have hZ1 : ∀ b m, Z b m = ∑ g, b g • Z (Pi.single g 1) m := by
      intro b m
      simp only [hZ]
      rw [padIns_lin_right M sort T₁ _ b]
      simp only [Matrix.mul_sum, Matrix.mul_smul]
    have hZ2 : ∀ b m, Z b m = ∑ g, m g • Z b (Pi.single g 1) := by
      intro b m
      simp only [hZ]
      rw [capBoth_lin_right M sort pc T₂ _ m]
      simp only [Matrix.sum_mul, Matrix.smul_mul]
    have hs := (bilinear_slide_left Z hZ1 (lH η) κ).trans ((congrArg (fun ω => ∑ s : Gh × Gm, ω s •
      Z (Pi.single s.1 1) (Pi.single s.2 1)) (hκ η).symm).trans (bilinear_slide_right Z hZ2 (rM η) κ).symm)
    rw [Matrix.sum_mul, Matrix.mul_sum]
    have e1 : ∀ r' : Gh × Gm, ((κ r * κ r') • (capBoth M sort pc T₂ (Pi.single r.1 1) (Pi.single r'.2 1) *
        ((padConc Ks sort T₂)ᴴ * F * padConc Ks sort T₁) * padIns M sort T₁ (Pi.single r.2 1) (Pi.single r'.1 1))) *
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₁) η =
        κ r • (κ r' • Z (lH η *ᵥ Pi.single r'.1 1) (Pi.single r'.2 1)) := by
      intro r'
      rw [Matrix.smul_mul, smul_smul]
      congr 1
      simp only [hZ, hW]
      rw [← padIns_right_act M sort T₁ η]
      simp only [Matrix.mul_assoc]
    have e2 : ∀ r' : Gh × Gm, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T₂) η *
        ((κ r * κ r') • (capBoth M sort pc T₂ (Pi.single r.1 1) (Pi.single r'.2 1) *
        ((padConc Ks sort T₂)ᴴ * F * padConc Ks sort T₁) * padIns M sort T₁ (Pi.single r.2 1) (Pi.single r'.1 1))) =
        κ r • (κ r' • Z (Pi.single r'.1 1) (rM η *ᵥ Pi.single r'.2 1)) := by
      intro r'
      rw [Matrix.mul_smul, smul_smul]
      congr 1
      simp only [hZ, hW]
      rw [capBoth_right_act]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun r' _ => e1 r', Finset.sum_congr rfl fun r' _ => e2 r', ← Finset.smul_sum,
      ← Finset.smul_sum, hs]

end Inverse

namespace Corner

/-- **Lemma 15.43(iii).** At a place `c`, padding `f ↦ f⁺` is a bijection from the maps `𝒩 ⊗ T₁ → 𝒩 ⊗ T₂` between
strings that commute with the two actions of `𝒩` onto the maps `T₁⁺ → T₂⁺` between padded strings that commute with
the two actions of the host. -/
theorem paddingBijective (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) (T₁ T₂ : List Bool) :
    Function.Bijective (fun f : {f : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T₂)
        (CodeFamily.Tup (shoreFamily M) sort × strType q T₁) ℂ // NBimodMap M sort T₁ T₂ f} =>
      (⟨padMap (shoreKindCharts M) sort pc f.1, padMap_hostBimod M sort pc hpc f.2⟩ :
        {F : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T₂))
          (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T₁)) ℂ // HostBimodMap M sort pc T₁ T₂ F})) := by
  obtain ⟨lnum, rnum, hl, hr, -⟩ := id hpc
  have hN : 2 ≤ N := by
    have hne : lnum ≠ rnum := fun h => by rw [h] at hl; rw [hl] at hr; exact Bool.false_ne_true hr
    have := Fin.val_ne_of_ne hne
    omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hRR := fun T : List Bool => returning_idem_of hpc (padded T)
  constructor
  · rintro ⟨f, hf⟩ ⟨f', hf'⟩ h
    have h0 : padMap (shoreKindCharts M) sort pc f = padMap (shoreKindCharts M) sort pc f' := congrArg Subtype.val h
    have hd : NBimodMap M sort T₁ T₂ (f - f') :=
      ⟨fun η => by rw [Matrix.sub_mul, Matrix.mul_sub, hf.1 η, hf'.1 η],
        fun η => by rw [Matrix.sub_mul, Matrix.mul_sub, hf.2 η, hf'.2 η]⟩
    have hz : padMap (shoreKindCharts M) sort pc (f - f') = 0 := by
      have hk : (legMs (q := q) sort pc ⊗ₖ (f - f')) ⊗ₖ legHs (shoreKindCharts M) sort pc =
          (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs (shoreKindCharts M) sort pc -
            (legMs (q := q) sort pc ⊗ₖ f') ⊗ₖ legHs (shoreKindCharts M) sort pc := by
        ext i j
        simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
        ring
      rw [padMap_eq_padConc (shoreKindCharts M) pc (f - f') hd.1 hd.2 (hRR T₁), hk, Matrix.mul_sub, Matrix.sub_mul,
        ← padMap_eq_padConc (shoreKindCharts M) pc f hf.1 hf.2 (hRR T₁),
        ← padMap_eq_padConc (shoreKindCharts M) pc f' hf'.1 hf'.2 (hRR T₁), h0, sub_self]
    have := paddingFaithful_place M hpc T₁ T₂ (f - f') hd.1 hd.2 hz
    exact Subtype.ext (sub_eq_zero.1 this)
  · rintro ⟨F, hF⟩
    obtain ⟨hgram, hpos⟩ := legCap_gram_of_isPlace hpc
    have hlam : (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hpos.ne'
    set lamC : ℂ := (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ) with hlamC
    set f₀ := unpad M sort pc lamC T₁ T₂ F with hf₀
    have hu : NBimodMap M sort T₁ T₂ f₀ := unpad_nbimod M sort pc lamC F
    refine ⟨⟨f₀, hu⟩, Subtype.ext ?_⟩
    show padMap (shoreKindCharts M) sort pc f₀ = F
    have hP := host_padConc_unpad M sort pc hpc hgram hlam hF
    have hC := padConc_coisometry_gen (shoreKindCharts M) sort T₁
    calc padMap (shoreKindCharts M) sort pc f₀
        = padMap (shoreKindCharts M) sort pc f₀ * (padConc (shoreKindCharts M) sort T₁ *
            (padConc (shoreKindCharts M) sort T₁)ᴴ) := by rw [hC, Matrix.mul_one]
      _ = (padMap (shoreKindCharts M) sort pc f₀ * padConc (shoreKindCharts M) sort T₁) *
            (padConc (shoreKindCharts M) sort T₁)ᴴ := by rw [Matrix.mul_assoc]
      _ = F * (padConc (shoreKindCharts M) sort T₁ * (padConc (shoreKindCharts M) sort T₁)ᴴ) := by
          rw [padMap_mul_padConc M sort pc hpc hu, ← hP, Matrix.mul_assoc]
      _ = F := by rw [hC, Matrix.mul_one]

end Corner

end SymPlGH.Paper.Section15Steps
