module

public import SymPlGH.Paper.Section15StepsLiftsStringLiftMaps
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyCoords

/-!
# Section 15.11, Lemma 15.43(iv): the insertion and the contraction through `T⁺` against the host

With `λ_T = c^{-1/2} hostLeft T`, `ρ_T = c^{-1/2} hostRight T` the normalised actions of the host on `T⁺`:

* `StrLiftLaws T`: the module identities of `ι_T`, `β_T` against `ι`, `β`, `λ_T`, `ρ_T` (the analogue of (64a)
  for the string `T`): cuts, the two Frobenius laws, coassociativity, associativity, the coisometries
  `λ_T λ_T^* = E_T = ρ_T ρ_T^*`, and the two contractions of the padding;
* `strLiftLaws`: they hold at an idempotent Hermitian place.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The reordering `((E ⊗ M) ⊗ U) ⊗ H ≃ E ⊗ ((M ⊗ U) ⊗ H)`. -/
def padInsEquiv (E₀ Mm Uu Hh : Type) : ((E₀ × Mm) × Uu) × Hh ≃ E₀ × ((Mm × Uu) × Hh) where
  toFun p := (p.1.1.1, ((p.1.1.2, p.1.2), p.2))
  invFun q := (((q.1, q.2.1.1), q.2.1.2), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl


/-- Two maps on `(A₁ ⊗ A₂) ⊗ ((A₃ ⊗ A₄) ⊗ A₅)` that agree on the product vectors agree. -/
theorem matrix_ext_prod5l {R A₁ A₂ A₃ A₄ A₅ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype A₃] [DecidableEq A₃] [Fintype A₄] [DecidableEq A₄] [Fintype A₅] [DecidableEq A₅]
    {X Y : Matrix R ((A₁ × A₂) × ((A₃ × A₄) × A₅)) ℂ}
    (h : ∀ (x₁ : A₁ → ℂ) (x₂ : A₂ → ℂ) (x₃ : A₃ → ℂ) (x₄ : A₄ → ℂ) (x₅ : A₅ → ℂ),
      X *ᵥ (fun p => (x₁ p.1.1 * x₂ p.1.2) * ((x₃ p.2.1.1 * x₄ p.2.1.2) * x₅ p.2.2)) =
        Y *ᵥ (fun p => (x₁ p.1.1 * x₂ p.1.2) * ((x₃ p.2.1.1 * x₄ p.2.1.2) * x₅ p.2.2))) : X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1.1 1) (Pi.single j.1.2 1) (Pi.single j.2.1.1 1) (Pi.single j.2.1.2 1)
    (Pi.single j.2.2 1)) r
  have hs : (fun p : (A₁ × A₂) × ((A₃ × A₄) × A₅) => ((Pi.single j.1.1 (1 : ℂ) : A₁ → ℂ) p.1.1 *
      (Pi.single j.1.2 (1 : ℂ) : A₂ → ℂ) p.1.2) * (((Pi.single j.2.1.1 (1 : ℂ) : A₃ → ℂ) p.2.1.1 *
      (Pi.single j.2.1.2 (1 : ℂ) : A₄ → ℂ) p.2.1.2) * (Pi.single j.2.2 (1 : ℂ) : A₅ → ℂ) p.2.2)) = Pi.single j 1 := by
    funext p
    obtain ⟨⟨a, b⟩, ⟨d, e⟩, f⟩ := p
    obtain ⟨⟨a', b'⟩, ⟨d', e'⟩, f'⟩ := j
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e


/-- Two maps on `((A₁ ⊗ A₂) ⊗ A₃) ⊗ (A₄ ⊗ A₅)` that agree on the product vectors agree. -/
theorem matrix_ext_prod5r {R A₁ A₂ A₃ A₄ A₅ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype A₃] [DecidableEq A₃] [Fintype A₄] [DecidableEq A₄] [Fintype A₅] [DecidableEq A₅]
    {X Y : Matrix R (((A₁ × A₂) × A₃) × (A₄ × A₅)) ℂ}
    (h : ∀ (x₁ : A₁ → ℂ) (x₂ : A₂ → ℂ) (x₃ : A₃ → ℂ) (x₄ : A₄ → ℂ) (x₅ : A₅ → ℂ),
      X *ᵥ (fun p => ((x₁ p.1.1.1 * x₂ p.1.1.2) * x₃ p.1.2) * (x₄ p.2.1 * x₅ p.2.2)) =
        Y *ᵥ (fun p => ((x₁ p.1.1.1 * x₂ p.1.1.2) * x₃ p.1.2) * (x₄ p.2.1 * x₅ p.2.2))) : X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1.1.1 1) (Pi.single j.1.1.2 1) (Pi.single j.1.2 1) (Pi.single j.2.1 1)
    (Pi.single j.2.2 1)) r
  have hs : (fun p : ((A₁ × A₂) × A₃) × (A₄ × A₅) => (((Pi.single j.1.1.1 (1 : ℂ) : A₁ → ℂ) p.1.1.1 *
      (Pi.single j.1.1.2 (1 : ℂ) : A₂ → ℂ) p.1.1.2) * (Pi.single j.1.2 (1 : ℂ) : A₃ → ℂ) p.1.2) *
      ((Pi.single j.2.1 (1 : ℂ) : A₄ → ℂ) p.2.1 * (Pi.single j.2.2 (1 : ℂ) : A₅ → ℂ) p.2.2)) = Pi.single j 1 := by
    funext p
    obtain ⟨⟨⟨a, b⟩, d⟩, e, f⟩ := p
    obtain ⟨⟨⟨a', b'⟩, d'⟩, e', f'⟩ := j
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ιN" => cupIns M sort pc c
local notation "βN" => capCon M sort pc c
local notation "rtci" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))

variable (M sort pc c) in
/-- **The normalised left action of the host on `T⁺`**, `λ_T = c^{-1/2} ε_{V, T Vᵛ}`. -/
def strLam (T : List Bool) : Matrix (Gs × strType q (padded T)) (Eh × (Gs × strType q (padded T))) ℂ :=
  rtci • hostLeft M sort pc T

variable (M sort pc c) in
/-- **The normalised right action of the host on `T⁺`**, `ρ_T = c^{-1/2} ε_{V T, Vᵛ}`. -/
def strRho (T : List Bool) : Matrix (Gs × strType q (padded T)) ((Gs × strType q (padded T)) × Eh) ℂ :=
  rtci • hostRight M sort pc T

variable (M sort pc c) in
/-- **The module identities of the insertion and the contraction through `T⁺`** (the analogue of (64a)). -/
structure StrLiftLaws (T : List Bool) : Prop where
  ins_cut : (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * strIns M sort pc c T =
    strIns M sort pc c T
  con_cut : strCon M sort pc c T * ((1 : Matrix Gh Gh ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T)) =
    strCon M sort pc c T
  ins_frob : strIns M sort pc c T * (strIns M sort pc c T)ᴴ *
      (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
    (strRho M sort pc c T ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc _ Eh Gm).symm *
      ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ ιN)
  con_frob : (strCon M sort pc c T)ᴴ * strCon M sort pc c T *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T)) =
    (βN ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)).submatrix id
        (Equiv.prodAssoc Gh Eh _).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (strLam M sort pc c T)ᴴ)
  ins_coassoc : ((strLam M sort pc c T)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * strIns M sort pc c T =
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ strIns M sort pc c T).submatrix (Equiv.prodAssoc Eh _ Gm) id *
      (ιN ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)).submatrix (Equiv.prodAssoc Eh Gm _).symm id *
      (Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ))
  con_assoc : ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ βN).submatrix id (Equiv.prodAssoc _ Gh Eh) *
      (strCon M sort pc c T ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh _ Eh).symm *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ E)) =
    strCon M sort pc c T * ((1 : Matrix Gh Gh ℂ) ⊗ₖ strRho M sort pc c T)
  lam_coiso : strLam M sort pc c T * (strLam M sort pc c T)ᴴ = returning (shoreKindCharts M) sort pc (padded T)
  rho_coiso : strRho M sort pc c T * (strRho M sort pc c T)ᴴ = returning (shoreKindCharts M) sort pc (padded T)
  lam_adj : (strLam M sort pc c T)ᴴ =
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)) *
      ((ιN ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix
        (padInsEquiv Eh Gm (Gs × strType q T) Gh).symm id *
      (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ
  rho_adj : (strRho M sort pc c T)ᴴ =
    ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) ⊗ₖ E) *
      ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ βNᴴ).submatrix
        (Equiv.prodAssoc _ Gh Eh) id *
      (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ
  con_contract : returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ strCon M sort pc c T).submatrix (Equiv.prodAssoc Gm _ Gh) (Equiv.prodAssoc Gm Gh _) *
      ((εEᴴ * E) ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)) = strLam M sort pc c T
  ins_contract : (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix Eh Eh ℂ)) *
      ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ (εEᴴ * E)ᴴ) *
      (strIns M sort pc c T ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc _ Gm Gh).symm id =
    (strRho M sort pc c T)ᴴ * (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)

local notation "aN" => normCapN M sort pc c
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "lcap" => legCap (shoreKindCharts M) sort pc

theorem normCapN_nil (w : Gh × Gm → ℂ) :
    (fun g => (aN *ᵥ w) (nilPt M sort g)) = rtci • (lcap *ᵥ w) := by
  funext g
  simp only [normCapN, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul,
    Pi.smul_apply, Finset.mul_sum, mul_assoc]

theorem legCap_cutP_vec (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (y : Gh → ℂ) (x : Gm → ℂ) :
    lcap *ᵥ (fun r : Gh × Gm => y r.1 * (Pm *ᵥ x) r.2) = lcap *ᵥ fun r => y r.1 * x r.2 := by
  have hP1 : lcap * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = lcap := by
    conv_lhs => rw [← legCap_cut M sort pc hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, legCap_cut M sort pc hQi hPi]
  rw [show (fun r : Gh × Gm => y r.1 * (Pm *ᵥ x) r.2) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) *ᵥ fun r => y r.1 * x r.2 by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec], Matrix.mulVec_mulVec, hP1]

theorem legCap_cutQ_vec (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (y : Gh → ℂ) (x : Gm → ℂ) :
    lcap *ᵥ (fun r : Gh × Gm => (Qh *ᵥ y) r.1 * x r.2) = lcap *ᵥ fun r => y r.1 * x r.2 := by
  have hQ1 : lcap * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = lcap := by
    conv_lhs => rw [← legCap_cut M sort pc hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, legCap_cut M sort pc hQi hPi]
  rw [show (fun r : Gh × Gm => (Qh *ᵥ y) r.1 * x r.2) = (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => y r.1 * x r.2 by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec], Matrix.mulVec_mulVec, hQ1]

/-- **The left action of the host on the padding**, on product vectors:
`λ_T (ε(x₁ ⊗ y₁) ⊗ E_T C_T (x₂ ⊗ u ⊗ y₂)) = E_T C_T (r(a(y₁ ⊗ x₂)) x₁ ⊗ u ⊗ y₂)`. -/
theorem strLam_mulVec (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (T : List Bool) (x₁ x₂ : Gm → ℂ) (y₁ y₂ : Gh → ℂ)
    (u : Gs × strType q T → ℂ) :
    strLam M sort pc c T *ᵥ (fun p => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 *
        ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *ᵥ
          fun r => (x₂ r.1.1 * u r.1.2) * y₂ r.2) p.2) =
      (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *ᵥ
        fun r => ((rM (fun g => (aN *ᵥ fun r' : Gh × Gm => y₁ r'.1 * x₂ r'.2) (nilPt M sort g)) *ᵥ x₁) r.1.1 *
          u r.1.2) * y₂ r.2 := by
  have hc : ∀ lam : Gs → ℂ, Pm * rM lam = rM lam * Pm := fun lam => adjLeft_adjRight_comm _ sort _ pc lam
  rw [← Matrix.mulVec_mulVec, returning_padConc_mulVec M sort pc T, strLam, Matrix.smul_mulVec,
    hostLeft_padConc_mulVec M sort pc T, ← Matrix.mulVec_mulVec, returning_padConc_mulVec M sort pc T,
    returning_padConc_mulVec M sort pc T, legCap_cutP_vec hQi hPi, normCapN_nil, adjRight_smul_vec]
  simp only [Matrix.mulVec_mulVec, hc, Matrix.mul_assoc, hPi, hQi, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Matrix.mulVec_smul]
  congr 1
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec]
  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hPi]
  ring


theorem conc_first_cols {X₀ W₀ : Type} [Fintype W₀] [DecidableEq W₀] (A B : Matrix X₀ (Eh × W₀) ℂ)
    (h : A * (εE ⊗ₖ (1 : Matrix W₀ W₀ ℂ)) = B * (εE ⊗ₖ (1 : Matrix W₀ W₀ ℂ))) : A = B := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have e1 : ∀ X : Matrix X₀ (Eh × W₀) ℂ,
      X = X * (εE ⊗ₖ (1 : Matrix W₀ W₀ ℂ)) * (εEᴴ ⊗ₖ (1 : Matrix W₀ W₀ ℂ)) := by
    intro X
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hco, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e1 A, h, ← e1]

/-- **The left action of the host on the padding**: `λ_T (E ⊗ E_T C_T) = E_T C_T (ι^* ⊗ U ⊗ H)`. -/
theorem strLam_padConc (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (T : List Bool) :
    strLam M sort pc c T * ((1 : Matrix Eh Eh ℂ) ⊗ₖ
        (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)) =
      (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *
        ((ιNᴴ ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id
          (padInsEquiv Eh Gm (Gs × strType q T) Gh).symm := by
  refine conc_first_cols _ _ (matrix_ext_prod5l fun x₁ y₁ x₂ u y₂ => ?_)
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  set W : (Gm × (Gs × strType q T)) × Gh → ℂ := fun r => (x₂ r.1.1 * u r.1.2) * y₂ r.2 with hW
  have hv : (fun p : (Gm × Gh) × ((Gm × (Gs × strType q T)) × Gh) => (x₁ p.1.1 * y₁ p.1.2) *
      ((x₂ p.2.1.1 * u p.2.1.2) * y₂ p.2.2)) = fun p => (fun r : Gm × Gh => x₁ r.1 * y₁ r.2) p.1 * W p.2 := rfl
  have hεv := kron_mulVec_prodVec εE (1 : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ)
    (fun r : Gm × Gh => x₁ r.1 * y₁ r.2) W
  rw [Matrix.one_mulVec] at hεv
  have h2 : (fun p : Eh × ((Gm × (Gs × strType q T)) × Gh) => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 * W p.2) ∘
      (padInsEquiv Eh Gm (Gs × strType q T) Gh).symm.symm =
      fun p => ((fun r : Eh × Gm => (εE *ᵥ fun r' => x₁ r'.1 * y₁ r'.2) r.1 * x₂ r.2) p.1.1 * u p.1.2) * y₂ p.2 := by
    funext p
    obtain ⟨⟨⟨e, m⟩, w⟩, h⟩ := p
    simp only [Function.comp, Equiv.symm_symm, padInsEquiv, Equiv.coe_fn_mk, hW]
    ring
  have hL : (strLam M sort pc c T * ((1 : Matrix Eh Eh ℂ) ⊗ₖ J) * (εE ⊗ₖ (1 : Matrix ((Gm × (Gs × strType q T)) × Gh)
      ((Gm × (Gs × strType q T)) × Gh) ℂ))) *ᵥ (fun p => (fun r : Gm × Gh => x₁ r.1 * y₁ r.2) p.1 * W p.2) =
      J *ᵥ fun r => ((rM (fun g => (aN *ᵥ fun r' : Gh × Gm => y₁ r'.1 * x₂ r'.2) (nilPt M sort g)) *ᵥ x₁) r.1.1 *
        u r.1.2) * y₂ r.2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hεv,
      kron_mulVec_prodVec (1 : Matrix Eh Eh ℂ) J (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) W, Matrix.one_mulVec, hW]
    exact strLam_mulVec hQi hPi T x₁ x₂ y₁ y₂ u
  have hR : (J * ((ιNᴴ ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id
      (padInsEquiv Eh Gm (Gs × strType q T) Gh).symm * (εE ⊗ₖ (1 : Matrix ((Gm × (Gs × strType q T)) × Gh)
      ((Gm × (Gs × strType q T)) × Gh) ℂ))) *ᵥ (fun p => (fun r : Gm × Gh => x₁ r.1 * y₁ r.2) p.1 * W p.2) =
      J *ᵥ fun r => ((rM (fun g => (aN *ᵥ fun r' : Gh × Gm => y₁ r'.1 * x₂ r'.2) (nilPt M sort g)) *ᵥ x₁) r.1.1 *
        u r.1.2) * y₂ r.2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hεv, Matrix.submatrix_mulVec_equiv, Function.comp_id, h2,
      kron_mulVec_prodVec (ιNᴴ ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) (1 : Matrix Gh Gh ℂ)
        (fun r : (Eh × Gm) × (Gs × strType q T) => (fun r' : Eh × Gm =>
          (εE *ᵥ fun r'' => x₁ r''.1 * y₁ r''.2) r'.1 * x₂ r'.2) r.1 * u r.2) y₂,
      kron_mulVec_prodVec ιNᴴ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)
        (fun r' : Eh × Gm => (εE *ᵥ fun r'' => x₁ r''.1 * y₁ r''.2) r'.1 * x₂ r'.2) u, Matrix.one_mulVec,
      Matrix.one_mulVec, cupIns_adj_mulVec]
  rw [hv, hL, hR]

theorem strJ_coiso (hp : (shoreFamily M).frameProd sort pc pc = pc) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *
      (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ =
      returning (shoreKindCharts M) sort pc (padded T) := by
  rw [conjTranspose_mul, hET, Matrix.mul_assoc, ← Matrix.mul_assoc (padConc (shoreKindCharts M) sort T),
    padConc_coisometry_gen (shoreKindCharts M) sort T, Matrix.one_mul,
    returning_idem (shoreKindCharts M) sort pc (padded T) hp]

theorem strLam_cut (hp : (shoreFamily M).frameProd sort pc pc = pc) (T : List Bool) :
    strLam M sort pc c T * ((1 : Matrix Eh Eh ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T)) =
      strLam M sort pc c T := by
  rw [strLam, hostLeft, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    returning_idem (shoreKindCharts M) sort pc (padded T) hp]

theorem strLam_coiso (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (h : lcap * lcapᴴ = (c : ℂ) • 1) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    strLam M sort pc c T * (strLam M sort pc c T)ᴴ = returning (shoreKindCharts M) sort pc (padded T) := by
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  have hJJ := strJ_coiso hp T hET
  have hK : ((ιNᴴ ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id
      (padInsEquiv Eh Gm (Gs × strType q T) Gh).symm *
      (((ιNᴴ ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id
      (padInsEquiv Eh Gm (Gs × strType q T) Gh).symm)ᴴ = 1 := by
    rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.bijective _), Matrix.submatrix_id_id,
      conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
      conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, cupIns_iso hc h,
      Matrix.one_mul, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hOJ : ((1 : Matrix Eh Eh ℂ) ⊗ₖ J) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ J)ᴴ =
      (1 : Matrix Eh Eh ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJJ]
  have hpc := strLam_padConc (c := c) hQi hPi T
  rw [← hJ] at hpc
  calc strLam M sort pc c T * (strLam M sort pc c T)ᴴ
      = (strLam M sort pc c T * ((1 : Matrix Eh Eh ℂ) ⊗ₖ J)) * (strLam M sort pc c T * ((1 : Matrix Eh Eh ℂ) ⊗ₖ J))ᴴ := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Eh Eh ℂ) ⊗ₖ J), hOJ,
          ← Matrix.mul_assoc, strLam_cut hp T]
    _ = J * ((((ιNᴴ ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id
          (padInsEquiv Eh Gm (Gs × strType q T) Gh).symm) * (((ιNᴴ ⊗ₖ (1 : Matrix (Gs × strType q T)
          (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id
          (padInsEquiv Eh Gm (Gs × strType q T) Gh).symm)ᴴ) * Jᴴ := by
        rw [hpc, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = returning (shoreKindCharts M) sort pc (padded T) := by rw [hK, Matrix.mul_one, hJJ]

theorem strLam_adj_form (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    (strLam M sort pc c T)ᴴ =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)) *
        ((ιN ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix
          (padInsEquiv Eh Gm (Gs × strType q T) Gh).symm id *
        (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ := by
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  have hJJ := strJ_coiso hp T hET
  have hOJ : ((1 : Matrix Eh Eh ℂ) ⊗ₖ J) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ J)ᴴ =
      (1 : Matrix Eh Eh ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJJ]
  have hpc := strLam_padConc (c := c) hQi hPi T
  rw [← hJ] at hpc
  have hcut := congrArg conjTranspose (strLam_cut (c := c) hp T)
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hET] at hcut
  rw [← hcut, ← hOJ, Matrix.mul_assoc, ← conjTranspose_mul, hpc, conjTranspose_mul, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem conc_second_cols {X₀ W₀ : Type} [Fintype W₀] [DecidableEq W₀] (A B : Matrix X₀ (W₀ × Eh) ℂ)
    (h : A * ((1 : Matrix W₀ W₀ ℂ) ⊗ₖ εE) = B * ((1 : Matrix W₀ W₀ ℂ) ⊗ₖ εE)) : A = B := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have e1 : ∀ X : Matrix X₀ (W₀ × Eh) ℂ,
      X = X * ((1 : Matrix W₀ W₀ ℂ) ⊗ₖ εE) * ((1 : Matrix W₀ W₀ ℂ) ⊗ₖ εEᴴ) := by
    intro X
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hco, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e1 A, h, ← e1]

/-- **The right action of the host on the padding**, on product vectors:
`ρ_T (E_T C_T (x₁ ⊗ u ⊗ y₁) ⊗ ε(x₂ ⊗ y₂)) = E_T C_T (x₁ ⊗ u ⊗ l(a(y₁ ⊗ x₂)) y₂)`. -/
theorem strRho_mulVec (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (T : List Bool) (x₁ x₂ : Gm → ℂ) (y₁ y₂ : Gh → ℂ)
    (u : Gs × strType q T → ℂ) :
    strRho M sort pc c T *ᵥ (fun p => ((returning (shoreKindCharts M) sort pc (padded T) *
        padConc (shoreKindCharts M) sort T) *ᵥ fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2) p.1 *
        (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.2) =
      (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *ᵥ
        fun r => (x₁ r.1.1 * u r.1.2) *
          (lH (fun g => (aN *ᵥ fun r' : Gh × Gm => y₁ r'.1 * x₂ r'.2) (nilPt M sort g)) *ᵥ y₂) r.2 := by
  have hc : ∀ lam : Gs → ℂ, lH lam * Qh = Qh * lH lam := fun lam => adjLeft_adjRight_comm _ sort _ lam pc
  rw [← Matrix.mulVec_mulVec, returning_padConc_mulVec M sort pc T, strRho, Matrix.smul_mulVec,
    hostRight_padConc_mulVec M sort pc T, ← Matrix.mulVec_mulVec, returning_padConc_mulVec M sort pc T,
    returning_padConc_mulVec M sort pc T, legCap_cutQ_vec hQi hPi, normCapN_nil, adjLeft_smul_vec]
  simp only [Matrix.mulVec_mulVec, hPi, hQi, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Matrix.mulVec_smul]
  congr 1
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec]
  rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, hQi, hc]
  ring

/-- **The right action of the host on the padding**: `ρ_T (E_T C_T ⊗ E) = E_T C_T (M ⊗ U ⊗ β)`. -/
theorem strRho_padConc (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (T : List Bool) :
    strRho M sort pc c T * ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) ⊗ₖ
        (1 : Matrix Eh Eh ℂ)) =
      (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *
        ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ βN).submatrix id
          (Equiv.prodAssoc _ Gh Eh) := by
  refine conc_second_cols _ _ (matrix_ext_prod5r fun x₁ u y₁ x₂ y₂ => ?_)
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  set W : (Gm × (Gs × strType q T)) × Gh → ℂ := fun r => (x₁ r.1.1 * u r.1.2) * y₁ r.2 with hW
  have hv : (fun p : ((Gm × (Gs × strType q T)) × Gh) × (Gm × Gh) => ((x₁ p.1.1.1 * u p.1.1.2) * y₁ p.1.2) *
      (x₂ p.2.1 * y₂ p.2.2)) = fun p => W p.1 * (fun r : Gm × Gh => x₂ r.1 * y₂ r.2) p.2 := rfl
  have hεv := kron_mulVec_prodVec (1 : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ) εE
    W (fun r : Gm × Gh => x₂ r.1 * y₂ r.2)
  rw [Matrix.one_mulVec] at hεv
  have hL : (strRho M sort pc c T * (J ⊗ₖ (1 : Matrix Eh Eh ℂ)) * ((1 : Matrix ((Gm × (Gs × strType q T)) × Gh)
      ((Gm × (Gs × strType q T)) × Gh) ℂ) ⊗ₖ εE)) *ᵥ (fun p => W p.1 * (fun r : Gm × Gh => x₂ r.1 * y₂ r.2) p.2) =
      J *ᵥ fun r => (x₁ r.1.1 * u r.1.2) *
        (lH (fun g => (aN *ᵥ fun r' : Gh × Gm => y₁ r'.1 * x₂ r'.2) (nilPt M sort g)) *ᵥ y₂) r.2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hεv,
      kron_mulVec_prodVec J (1 : Matrix Eh Eh ℂ) W (εE *ᵥ fun r => x₂ r.1 * y₂ r.2), Matrix.one_mulVec, hW]
    exact strRho_mulVec hQi hPi T x₁ x₂ y₁ y₂ u
  have h2 : (fun p : ((Gm × (Gs × strType q T)) × Gh) × Eh => W p.1 * (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.2) ∘
      (Equiv.prodAssoc (Gm × (Gs × strType q T)) Gh Eh).symm =
      fun p => (fun r : Gm × (Gs × strType q T) => x₁ r.1 * u r.2) p.1 *
        (fun r : Gh × Eh => y₁ r.1 * (εE *ᵥ fun r' => x₂ r'.1 * y₂ r'.2) r.2) p.2 := by
    funext p
    obtain ⟨⟨m, w⟩, h, e⟩ := p
    simp only [Function.comp, Equiv.prodAssoc_symm_apply, hW]
    ring
  have hR : (J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ βN).submatrix id
      (Equiv.prodAssoc _ Gh Eh) * ((1 : Matrix ((Gm × (Gs × strType q T)) × Gh)
      ((Gm × (Gs × strType q T)) × Gh) ℂ) ⊗ₖ εE)) *ᵥ (fun p => W p.1 * (fun r : Gm × Gh => x₂ r.1 * y₂ r.2) p.2) =
      J *ᵥ fun r => (x₁ r.1.1 * u r.1.2) *
        (lH (fun g => (aN *ᵥ fun r' : Gh × Gm => y₁ r'.1 * x₂ r'.2) (nilPt M sort g)) *ᵥ y₂) r.2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hεv, Matrix.submatrix_mulVec_equiv, Function.comp_id]
    have e2 := h2
    simp only [Equiv.symm_symm] at e2 ⊢
    rw [show (fun p : ((Gm × (Gs × strType q T)) × Gh) × Eh => W p.1 * (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.2) ∘
      ⇑(Equiv.prodAssoc (Gm × (Gs × strType q T)) Gh Eh).symm = _ from e2,
      kron_mulVec_prodVec (1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) βN
        (fun r : Gm × (Gs × strType q T) => x₁ r.1 * u r.2)
        (fun r : Gh × Eh => y₁ r.1 * (εE *ᵥ fun r' => x₂ r'.1 * y₂ r'.2) r.2), Matrix.one_mulVec,
      capCon_mulVec]
  rw [hv, hL, hR]

theorem strRho_cut (hp : (shoreFamily M).frameProd sort pc pc = pc) (T : List Bool) :
    strRho M sort pc c T * (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ E) = strRho M sort pc c T := by
  rw [strRho, hostRight, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    returning_idem (shoreKindCharts M) sort pc (padded T) hp, returning_idem (shoreKindCharts M) sort pc (padded []) hp]

theorem strRho_adj_form (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hEh : Eᴴ = E) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    (strRho M sort pc c T)ᴴ =
      ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) ⊗ₖ E) *
        ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ βNᴴ).submatrix
          (Equiv.prodAssoc _ Gh Eh) id *
        (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ := by
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  have hJJ := strJ_coiso hp T hET
  have hpc := strRho_padConc (c := c) hQi hPi T
  rw [← hJ] at hpc
  have hcut := congrArg conjTranspose (strRho_cut (c := c) hp T)
  rw [conjTranspose_mul, conjTranspose_kronecker, hEh, hET] at hcut
  have hEJ : returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ E = (J ⊗ₖ E) * (Jᴴ ⊗ₖ (1 : Matrix Eh Eh ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, hJJ, Matrix.mul_one]
  have hJ1 : (Jᴴ ⊗ₖ (1 : Matrix Eh Eh ℂ)) = (J ⊗ₖ (1 : Matrix Eh Eh ℂ))ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  rw [← hcut, hEJ, Matrix.mul_assoc, hJ1, ← conjTranspose_mul, hpc, conjTranspose_mul, conjTranspose_submatrix,
    conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]

theorem strRho_coiso (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (h : lcap * lcapᴴ = (c : ℂ) • 1) (hEh : Eᴴ = E) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    strRho M sort pc c T * (strRho M sort pc c T)ᴴ = returning (shoreKindCharts M) sort pc (padded T) := by
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  have hJJ := strJ_coiso hp T hET
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hpc := strRho_padConc (c := c) hQi hPi T
  rw [← hJ] at hpc
  have hJQ : J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ Qh) = J := by
    rw [hJ, returning_padConc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hQi]
  have hβ : βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * (((1 : Matrix Gh Gh ℂ) ⊗ₖ E)ᴴ * βNᴴ) = Qh := by
    rw [← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one, hEh, Matrix.mul_assoc βN,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]
    exact capCon_gram hc h hQi hPi
  have hJE : strRho M sort pc c T * (J ⊗ₖ E) = J * ((1 : Matrix (Gm × (Gs × strType q T))
      (Gm × (Gs × strType q T)) ℂ) ⊗ₖ (βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E))).submatrix id (Equiv.prodAssoc _ Gh Eh) := by
    rw [show J ⊗ₖ E = (J ⊗ₖ (1 : Matrix Eh Eh ℂ)) * ((1 : Matrix ((Gm × (Gs × strType q T)) × Gh)
        ((Gm × (Gs × strType q T)) × Gh) ℂ) ⊗ₖ E) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, hpc, Matrix.mul_assoc]
    congr 1
    ext ⟨⟨m, w⟩, h₀⟩ ⟨⟨⟨m', w'⟩, h'⟩, e'⟩
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Prod.mk.injEq, ite_and]
  calc strRho M sort pc c T * (strRho M sort pc c T)ᴴ
      = (strRho M sort pc c T * (J ⊗ₖ E)) * (strRho M sort pc c T * (J ⊗ₖ E))ᴴ := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (J ⊗ₖ E), conjTranspose_kronecker, hEh,
          ← Matrix.mul_kronecker_mul, hJJ, hEE, ← Matrix.mul_assoc, strRho_cut hp T]
    _ = J * ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ Qh) * Jᴴ := by
        rw [hJE, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Jᴴ, conjTranspose_submatrix,
          ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.bijective _), Matrix.submatrix_id_id, conjTranspose_kronecker,
          conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, conjTranspose_mul, ← Matrix.mul_assoc, hβ]
    _ = returning (shoreKindCharts M) sort pc (padded T) := by rw [hJQ, hJJ]

theorem strIns_cut (hp : (shoreFamily M).frameProd sort pc pc = pc) (T : List Bool) :
    (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * strIns M sort pc c T =
      strIns M sort pc c T := by
  rw [strIns, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, returning_idem (shoreKindCharts M) sort pc (padded T) hp]

theorem strCon_cut (hp : (shoreFamily M).frameProd sort pc pc = pc) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    strCon M sort pc c T * ((1 : Matrix Gh Gh ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T)) =
      strCon M sort pc c T := by
  have h := congrArg conjTranspose (show ((1 : Matrix Gh Gh ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T)) *
      strInsL M sort pc c T = strInsL M sort pc c T by
    rw [strInsL, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.mul_assoc, returning_idem (shoreKindCharts M) sort pc (padded T) hp])
  rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hET] at h

end Shores

end SymPlGH.Paper.Section15Steps
