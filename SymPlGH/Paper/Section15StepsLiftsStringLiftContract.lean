module

public import SymPlGH.Paper.Section15StepsLiftsStringLiftHost

/-!
# Section 15.11, Lemma 15.43(iv): associativity and the two contractions of the padding through `T⁺`

With `J = E_T C_T` the padding cut to the place, `λ_T`, `ρ_T` the normalised actions of the host on `T⁺`, `ι_T`, `β_T`
the insertion and the contraction through `T⁺`, and `ι`, `β`, `e = ε^* E` those of the host:

* `strRho_adj_padJ`: `ρ_T^* J = (J ⊗ E)(M ⊗ U ⊗ β^*)`, the balance `J^* J` absorbed;
* `strCon_assoc`: `(U ⊗ β)(β_T ⊗ E)(H ⊗ T⁺ ⊗ E) = β_T (H ⊗ ρ_T)`;
* `strCon_contract`: `J (M ⊗ β_T)(e ⊗ T⁺) = λ_T`;
* `strIns_contract`: `(E_T ⊗ E)(T⁺ ⊗ e^*)(ι_T ⊗ H) = ρ_T^* J`.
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

section ContractGeneric

variable {Z Hh Mm V E' T₀ R R' : Type} [Fintype Z] [DecidableEq Z] [Fintype Hh] [DecidableEq Hh] [Fintype Mm]
  [DecidableEq Mm] [Fintype V] [DecidableEq V] [Fintype E'] [DecidableEq E'] [Fintype T₀] [DecidableEq T₀]
  [Fintype R]

theorem one_kron_assoc_mul (F : Matrix E' E' ℂ) (X : Matrix (Hh × E') Hh ℂ) :
    ((1 : Matrix (Z × Hh) (Z × Hh) ℂ) ⊗ₖ F) * ((1 : Matrix Z Z ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc Z Hh E') id =
      ((1 : Matrix Z Z ℂ) ⊗ₖ (((1 : Matrix Hh Hh ℂ) ⊗ₖ F) * X)).submatrix (Equiv.prodAssoc Z Hh E') id := by
  ext ⟨⟨z, h⟩, e⟩ ⟨z', h'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, Prod.mk.injEq, ite_and, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem one_kron_assoc_comm (Y : Matrix (Hh × E') Hh ℂ) (A : Matrix Z Z ℂ) (L : Matrix Hh Hh ℂ)
    (hY : Y * L = (L ⊗ₖ (1 : Matrix E' E' ℂ)) * Y) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ Y).submatrix (Equiv.prodAssoc Z Hh E') id * (A ⊗ₖ L) =
      ((A ⊗ₖ L) ⊗ₖ (1 : Matrix E' E' ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ Y).submatrix (Equiv.prodAssoc Z Hh E') id := by
  ext ⟨⟨z, h⟩, e⟩ ⟨z', h'⟩
  have e1 := congrFun (congrFun hY (h, e)) h'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_one,
    mul_zero] at e1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [show (∑ x, Y (h, e) x * (A z z' * L x h')) = A z z' * ∑ x, Y (h, e) x * L x h' by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, e1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kron_kapInsL_reassoc (A : Matrix E' (Mm × Hh) ℂ) (J : Matrix T₀ ((Mm × V) × Hh) ℂ) (κ : Hh × Mm → ℂ) :
    (A ⊗ₖ (1 : Matrix T₀ T₀ ℂ)) * ((1 : Matrix Mm Mm ℂ) ⊗ₖ (((1 : Matrix Hh Hh ℂ) ⊗ₖ J) *
        kapInsL (V := V) (H' := Hh) κ)).submatrix (Equiv.prodAssoc Mm Hh T₀) (Equiv.prodAssoc Mm V Hh) =
      ((1 : Matrix E' E' ℂ) ⊗ₖ J) * ((((A ⊗ₖ (1 : Matrix Mm Mm ℂ)) * kapIns κ) ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ
        (1 : Matrix Hh Hh ℂ)).submatrix (padInsEquiv E' Mm V Hh).symm id := by
  ext ⟨e, t⟩ ⟨⟨m, v⟩, h⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, kapInsL, kapIns, Matrix.of_apply, padInsEquiv,
    Equiv.coe_fn_symm_mk, ite_and, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kron_kapInsW_reassoc (A : Matrix E' (Mm × Hh) ℂ) (J : Matrix T₀ (Z × Hh) ℂ) (κ : Hh × Mm → ℂ) :
    ((1 : Matrix T₀ T₀ ℂ) ⊗ₖ A) * (((J ⊗ₖ (1 : Matrix Mm Mm ℂ)) * kapInsW (Z := Z) κ) ⊗ₖ
        (1 : Matrix Hh Hh ℂ)).submatrix (Equiv.prodAssoc T₀ Mm Hh).symm id =
      (J ⊗ₖ (1 : Matrix E' E' ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ (((1 : Matrix Hh Hh ℂ) ⊗ₖ A) *
        (kapCap κ)ᴴ)).submatrix (Equiv.prodAssoc Z Hh E') id := by
  ext ⟨t, e⟩ ⟨z, h⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, kapInsW, kapCap, Matrix.of_apply,
    Matrix.conjTranspose_apply, apply_ite star, star_star, star_zero, ite_and, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kapInsL_beside_reassoc (J : Matrix T₀ ((Mm × V) × Hh) ℂ) (F : Matrix E' E' ℂ) (X : Matrix (Hh × E') Hh ℂ)
    (κ : Hh × Mm → ℂ) :
    ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((1 : Matrix T₀ T₀ ℂ) ⊗ₖ F)) * ((((1 : Matrix Hh Hh ℂ) ⊗ₖ J) *
        kapInsL (V := V) (H' := Hh) κ) ⊗ₖ (1 : Matrix E' E' ℂ)).submatrix (Equiv.prodAssoc Hh T₀ E').symm id *
        ((1 : Matrix V V ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc V Hh E') id =
      ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((J ⊗ₖ F) * ((1 : Matrix (Mm × V) (Mm × V) ℂ) ⊗ₖ X).submatrix
        (Equiv.prodAssoc (Mm × V) Hh E') id)) * kapInsL (V := V) (H' := Hh) κ := by
  ext ⟨h, t, e⟩ ⟨v, h'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, kapInsL, Matrix.of_apply,
    ite_and, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2, x.1, x.2.1)
      invFun := fun x => (x.2.1, x.2.2, x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun x => by simp only [Equiv.coe_fn_mk]; ring)

theorem kron_one_one_submatrix_mul (K : Matrix R Mm ℂ) (P : Matrix Mm Mm ℂ) (σ : R' → (R × V) × Hh) :
    ((K ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix σ id *
        ((P ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)) =
      (((K * P) ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)).submatrix σ id := by
  rw [show ((K * P) ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ) =
      ((K ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)) * ((P ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Hh Hh ℂ)) by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ σ id id Function.bijective_id, Matrix.submatrix_id_id]

end ContractGeneric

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
local notation "κ" => legKappa M sort pc
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "rtci" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))
local notation "rtc" => ((Real.sqrt c : ℝ) : ℂ)

theorem rtci_mul_rtc (hc : 0 < c) : rtci * rtc = 1 := by
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 hc).ne', Complex.ofReal_one]

/-- The adjoint of the `ω`-formula of the contraction: `(H ⊗ e^*)(κ ⊗ H) = √c (H ⊗ E) β^*`. -/
theorem capCon_kappa_adj (hc : 0 < c) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hEh : Eᴴ = E) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (kapCap κ)ᴴ = rtc • (((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * βNᴴ) := by
  have h := congrArg conjTranspose (capCon_kappa (M := M) (c := c) hc hQi hPi)
  rw [conjTranspose_mul (kapCap κ), conjTranspose_kronecker, conjTranspose_one, conjTranspose_smul,
    conjTranspose_mul βN, conjTranspose_kronecker, conjTranspose_one, hEh, Complex.star_def,
    Complex.conj_ofReal] at h
  exact h

/-- The padding cut to the place absorbs the cut of `M`: `J (P ⊗ U ⊗ H) = J`. -/
theorem strPadJ_cutP (hp : (shoreFamily M).frameProd sort pc pc = pc) (hPi : Pm * Pm = Pm) (T : List Bool) :
    (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *
        ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T := by
  set ET := returning (shoreKindCharts M) sort pc (padded T) with hETd
  set Cc := padConc (shoreKindCharts M) sort T with hCc
  have hEE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) hp
  have hEC : ET * Cc = Cc * ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh) :=
    returning_padConc (shoreKindCharts M) sort pc T
  calc ET * Cc * ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ))
      = ET * (Cc * ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh)) *
          ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
        rw [← hEC, ← Matrix.mul_assoc, hEE]
    _ = ET * (Cc * ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc]
        simp only [← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one]
    _ = ET * Cc := by rw [← hEC, ← Matrix.mul_assoc, hEE]

/-- The Gram matrix of the padding cut to the place: `J^* J = C_T^* C_T (P ⊗ U ⊗ Q)`. -/
theorem strPadJ_gram (hp : (shoreFamily M).frameProd sort pc pc = pc) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ *
        (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) =
      (padConc (shoreKindCharts M) sort T)ᴴ * padConc (shoreKindCharts M) sort T *
        ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh) := by
  rw [conjTranspose_mul, hET, Matrix.mul_assoc, ← Matrix.mul_assoc (returning (shoreKindCharts M) sort pc (padded T)),
    returning_idem (shoreKindCharts M) sort pc (padded T) hp, returning_padConc (shoreKindCharts M) sort pc T,
    ← Matrix.mul_assoc]

theorem strPadJ_absorb (hp : (shoreFamily M).frameProd sort pc pc = pc) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) *
        ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ *
          (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)) =
      returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T := by
  rw [← Matrix.mul_assoc, strJ_coiso hp T hET, ← Matrix.mul_assoc,
    returning_idem (shoreKindCharts M) sort pc (padded T) hp]

/-- `(J ⊗ E)(M ⊗ U ⊗ β^*) = (J ⊗ E)(M ⊗ U ⊗ (H ⊗ E) β^*)`. -/
theorem strPadJ_E_split (T : List Bool) :
    ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) ⊗ₖ E) *
        ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ βNᴴ).submatrix
          (Equiv.prodAssoc _ Gh Eh) id =
      ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) ⊗ₖ
          (1 : Matrix Eh Eh ℂ)) *
        ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ
          (((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * βNᴴ)).submatrix (Equiv.prodAssoc _ Gh Eh) id := by
  rw [show (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) ⊗ₖ E =
      ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) ⊗ₖ
        (1 : Matrix Eh Eh ℂ)) * ((1 : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ) ⊗ₖ
          E) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    Matrix.mul_assoc, one_kron_assoc_mul]

/-- **The adjoint right action of the host against the padding**: `ρ_T^* J = (J ⊗ E)(M ⊗ U ⊗ β^*)`. -/
theorem strRho_adj_padJ (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hEh : Eᴴ = E) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    (strRho M sort pc c T)ᴴ * (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) =
      ((returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) ⊗ₖ E) *
        ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ βNᴴ).submatrix
          (Equiv.prodAssoc _ Gh Eh) id := by
  have hG := strPadJ_gram hp T hET
  have hA := strPadJ_absorb hp T hET
  rw [strRho_adj_form (c := c) hp hQi hPi hEh T hET, Matrix.mul_assoc _ _ (returning (shoreKindCharts M) sort pc
    (padded T) * padConc (shoreKindCharts M) sort T), strPadJ_E_split]
  set J := returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T with hJ
  set Cc := padConc (shoreKindCharts M) sort T with hCc
  set Y : Matrix (Gh × Eh) Gh ℂ := ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * βNᴴ with hYd
  set Ψ := ((1 : Matrix (Gm × (Gs × strType q T)) (Gm × (Gs × strType q T)) ℂ) ⊗ₖ Y).submatrix
    (Equiv.prodAssoc (Gm × (Gs × strType q T)) Gh Eh) id with hΨ
  have hY : Y = βNᴴ * Qh := capCon_adj_cut (M := M) (c := c) hQi hPi hQh hEh
  have hYQ : Y * Qh = (Qh ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Y := by
    rw [hY, Matrix.mul_assoc, hQi, ← Matrix.mul_assoc, capCon_adj_Qcut (M := M) (c := c) hQi hPi hQh]
  have hYl : ∀ η : Gs → ℂ, Y * lH η = (lH η ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Y := by
    intro η
    rw [hY, Matrix.mul_assoc, ← adjLeft_adjRight_comm _ sort _ η pc, ← Matrix.mul_assoc,
      capCon_adj_left M sort pc c η, Matrix.mul_assoc]
  have hY1 : Y * (1 : Matrix Gh Gh ℂ) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Y := by
    rw [Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mul]
  have hmul : ∀ X X' : Matrix ((Gm × (Gs × strType q T)) × Gh) ((Gm × (Gs × strType q T)) × Gh) ℂ,
      Ψ * X = (X ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Ψ → Ψ * X' = (X' ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Ψ →
        Ψ * (X * X') = ((X * X') ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Ψ := by
    intro X X' h1 h2
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hB : Ψ * (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
      (adjLeft (shoreFamily M) sort) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      ((balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (shoreFamily M) sort) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Ψ :=
    one_kron_assoc_comm Y _ _ hY1
  have hS : Ψ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort
      ((shoreKindCharts M).strCarrier T)) lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort
      ((shoreKindCharts M).strCarrier T)) lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ⊗ₖ
        (1 : Matrix Eh Eh ℂ)) * Ψ := by
    rw [one_kron_balance_assoc_str, Matrix.mul_sum, kron_sum_factor_left, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, one_kron_assoc_comm Y _ _ (hYl _), Matrix.smul_kronecker, Matrix.smul_mul]
  have hPQ : Ψ * ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh) =
      (((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ Qh) ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Ψ :=
    one_kron_assoc_comm Y _ _ hYQ
  have hΨG : Ψ * (Jᴴ * J) = ((Jᴴ * J) ⊗ₖ (1 : Matrix Eh Eh ℂ)) * Ψ := by
    rw [hG, hCc, padConc_gram (shoreKindCharts M) sort T]
    exact hmul _ _ (hmul _ _ hB hS) hPQ
  rw [Matrix.mul_assoc, hΨG, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hA]

/-- **The contraction of the padding through the insertion** (the analogue of (64a)):
`(E_T ⊗ E)(T⁺ ⊗ e^*)(ι_T ⊗ H) = ρ_T^* J`. -/
theorem strIns_contract (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hEh : Eᴴ = E) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix Eh Eh ℂ)) *
        ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ (εEᴴ * E)ᴴ) *
        (strIns M sort pc c T ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc _ Gm Gh).symm id =
      (strRho M sort pc c T)ᴴ * (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T) := by
  rw [strRho_adj_padJ hp hQi hPi hQh hEh T hET, strPadJ_E_split, strIns, Matrix.smul_mul, Matrix.smul_kronecker,
    submatrix_smul', Matrix.mul_smul, Matrix.mul_assoc, kron_kapInsW_reassoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc (returning (shoreKindCharts M) sort pc (padded T)),
    returning_idem (shoreKindCharts M) sort pc (padded T) hp, capCon_kappa_adj hc hQi hPi hEh, Matrix.kronecker_smul,
    submatrix_smul', Matrix.mul_smul, smul_smul, rtci_mul_rtc hc, one_smul]

/-- **The contraction of the padding through the contraction** (the analogue of (64a)): `J (M ⊗ β_T)(e ⊗ T⁺) = λ_T`. -/
theorem strCon_contract (hc : 0 < c) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (hPh : Pmᴴ = Pm) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ strCon M sort pc c T).submatrix (Equiv.prodAssoc Gm _ Gh) (Equiv.prodAssoc Gm Gh _) *
        ((εEᴴ * E) ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)) =
      strLam M sort pc c T := by
  have hJP := strPadJ_cutP hp hPi T
  have hJPh : (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ =
      ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T)ᴴ := by
    conv_lhs => rw [← hJP]
    rw [conjTranspose_mul _ ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)),
      conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, hPh]
  rw [← Matrix.conjTranspose_inj, strLam_adj_form (c := c) hp hQi hPi T hET,
    conjTranspose_mul _ ((εEᴴ * E) ⊗ₖ (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)),
    conjTranspose_mul (returning (shoreKindCharts M) sort pc (padded T) * padConc (shoreKindCharts M) sort T),
    conjTranspose_kronecker, conjTranspose_one, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
    strCon, conjTranspose_conjTranspose, strInsL, Matrix.smul_mul, Matrix.kronecker_smul, submatrix_smul',
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc ((εEᴴ * E)ᴴ ⊗ₖ
      (1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ)), kron_kapInsL_reassoc, hJPh,
    ← Matrix.mul_assoc _ ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)),
    Matrix.mul_assoc _ _ ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)),
    kron_one_one_submatrix_mul, cupIns_kappa hc hQi hPi hPh, Matrix.smul_kronecker, Matrix.smul_kronecker,
    submatrix_smul', Matrix.mul_smul, Matrix.smul_mul, smul_smul, rtci_mul_rtc hc, one_smul,
    ← kron_one_one_submatrix_mul]
  simp only [Matrix.mul_assoc]

/-- **Associativity of the contraction through `T⁺`** (the analogue of (64a)):
`(U ⊗ β)(β_T ⊗ E)(H ⊗ T⁺ ⊗ E) = β_T (H ⊗ ρ_T)`. -/
theorem strCon_assoc (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hEh : Eᴴ = E) (T : List Bool)
    (hET : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)) :
    ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ βN).submatrix id (Equiv.prodAssoc _ Gh Eh) *
        (strCon M sort pc c T ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh _ Eh).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix (Gs × strType q (padded T)) (Gs × strType q (padded T)) ℂ) ⊗ₖ E)) =
      strCon M sort pc c T * ((1 : Matrix Gh Gh ℂ) ⊗ₖ strRho M sort pc c T) := by
  rw [← Matrix.conjTranspose_inj]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_submatrix, hEh, strCon,
    conjTranspose_conjTranspose]
  rw [strInsL, Matrix.smul_mul, Matrix.smul_kronecker, submatrix_smul', Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul]
  congr 1
  rw [← Matrix.mul_assoc, kapInsL_beside_reassoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    strRho_adj_padJ hp hQi hPi hQh hEh T hET]

end Shores

end SymPlGH.Paper.Section15Steps
