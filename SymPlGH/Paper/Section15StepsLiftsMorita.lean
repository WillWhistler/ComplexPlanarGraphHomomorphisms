module

public import SymPlGH.Paper.Section15StepsLiftsCap
public import SymPlGH.Paper.Section15StepsLegCaps
public import SymPlGH.Paper.Section15StepsLiftsHostLaws

/-!
# Section 15.11, Lemma 15.43: the cap of the leg as a map of bimodules

At a place of the distinguished classes the cap `ev : H ⊗ M → 𝒩` of the leg (`legCap`) is a map of
bimodules that balances the middle: `ev (l(η) ⊗ 1) = L_η ev`, `ev (1 ⊗ r(η)) = R_η ev`,
`ev (r(η) ⊗ 1) = ev (1 ⊗ l(η))`; it is cut by the legs, `ev (Q ⊗ P) = ev`. The string `V Vᵛ`
returning to the place is the concatenation of the two cut legs: `E ε = ε (P ⊗ Q)`.

* `strConcat_single_apply`, `strConcat_single_adjRight`: the concatenation with one letter commutes
  with the right action.
* `cupMap_conj_eq`: the adjoint of the cup is the cap `1 ⊗ legCapVec`.
* `legCap_left`, `legCap_right`, `legCap_balance`, `legCap_cut`.
* `returning_host_concat`: `E ε_{V,Vᵛ} = ε_{V,Vᵛ} (P ⊗ Q)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Concat

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- The entries of the concatenation with one letter. -/
theorem strConcat_single_apply (b : Bool) (T : List Bool) (g : G) (x : Fin q) (t : strType q T) (n : G)
    (x₀ : Fin q) (u₀ : strType q []) (n' : G) (t' : strType q T) :
    strConcatTo K sort [b] T (b :: T) rfl (g, (x, t)) ((n, (x₀, u₀)), (n', t')) =
      adjRight F sort (K.legCarrier b) (Pi.single n' 1) (g, x) (n, x₀) * (if t = t' then 1 else 0) := by
  change strConcat K sort [b] T (g, (x, t)) ((n, (x₀, u₀)), (n', t')) = _
  rw [strConcat_eq_submatrix, Matrix.submatrix_apply, concatSplit_apply]
  exact congrArg₂ (· * ·) (adjRight_single K sort b _ g x () n x₀ u₀) rfl

/-- **The concatenation with one letter commutes with the right action**:
`ε_{b,T} (1 ⊗ r_T(η)) = r_{b T}(η) ε_{b,T}`. -/
theorem strConcat_single_adjRight (b : Bool) (T : List Bool) (η : G → ℂ) :
    strConcatTo K sort [b] T (b :: T) rfl * ((1 : Matrix (G × strType q [b]) (G × strType q [b]) ℂ) ⊗ₖ
      adjRight F sort (K.strCarrier T) η) =
    adjRight F sort (K.strCarrier (b :: T)) η * strConcatTo K sort [b] T (b :: T) rfl := by
  have hr := isRightActionOf_adjRight (Y := Fin q) (sort := sort) (K.legCarrier b)
  ext ⟨g, y⟩ ⟨⟨n, s⟩, ⟨n', t'⟩⟩
  obtain ⟨x, t⟩ := y
  obtain ⟨x₀, u₀⟩ := s
  set rV := adjRight F sort (K.legCarrier b) with hrV
  set β := backThrough K sort T t t' η with hβ
  set γ := F.frameProd sort (Pi.single n' 1) β with hγ
  have hT : ∀ n₂, adjRight F sort (K.strCarrier T) η (n₂, t) (n', t') = γ n₂ := by
    intro n₂
    simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, hγ, hβ, backThrough,
      CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have lhs : (strConcatTo K sort [b] T (b :: T) rfl * ((1 : Matrix (G × strType q [b]) (G × strType q [b]) ℂ) ⊗ₖ
      adjRight F sort (K.strCarrier T) η)) (g, (x, t)) ((n, (x₀, u₀)), (n', t')) =
      ∑ c, rV (Pi.single c 1) (g, x) (n, x₀) * γ c := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((n, (x₀, u₀)) : G × strType q [b]) (fun a _ ha => Finset.sum_eq_zero fun _ _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha]) (by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single t (fun t₂ _ ht => by
      rw [Matrix.kroneckerMap_apply]; erw [strConcat_single_apply]; simp [Ne.symm ht]) (by simp)]
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    erw [strConcat_single_apply]
    rw [if_pos rfl, mul_one, hT]
  have rhs : (adjRight F sort (K.strCarrier (b :: T)) η * strConcatTo K sort [b] T (b :: T) rfl)
      (g, (x, t)) ((n, (x₀, u₀)), (n', t')) = (rV β * rV (Pi.single n' 1)) (g, x) (n, x₀) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    rw [sum_strCons b T]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_eq_single t' (fun t₂ _ ht => by simp [strConcat_single_apply, ht]) (by simp)]
    rw [strConcat_single_apply, if_pos rfl, mul_one]
    exact congrArg₂ (· * ·) (adjRight_cons_apply K sort b T η g x t g₂ x₂ t') rfl
  rw [lhs, rhs, ← hr.mul, ← hγ]
  conv_rhs => rw [hr.expand γ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Concat

section Shores

open SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)

local notation "Fo" => shoreFamily M
local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- The adjoint of the cup of `Vᵛ V` is the cap `1 ⊗ legCapVec`. -/
theorem cupMap_conj_eq :
    (cupMap Fo (q := q) sort)ᴴ =
      ((1 : Matrix G G ℂ) ⊗ₖ legCapVec q : Matrix (G × Unit) (G × strType q [false, true]) ℂ).submatrix
        (fun g : G => (g, ())) id := by
  ext g ⟨h, t⟩
  simp only [Matrix.conjTranspose_apply, cupMap, insertVec, legCupVec, Matrix.of_apply]
  by_cases hg : h = g
  · subst hg
    simp only [if_true]
    change star (if t.1 = t.2.1 then (1 : ℂ) else 0) = (1 : Matrix G G ℂ) h h * (if t.1 = t.2.1 then 1 else 0)
    split_ifs <;> simp
  · simp only [hg, if_false, star_zero]
    change (0 : ℂ) = (1 : Matrix G G ℂ) g h * _
    rw [Matrix.one_apply_ne (Ne.symm hg), zero_mul]

/-- The cap of `Vᵛ V` commutes with the right action: `cup^* r_{Vᵛ V}(η) = R_η cup^*`. -/
theorem cupMap_conj_adjRight (η : G → ℂ) :
    (cupMap Fo (q := q) sort)ᴴ * adjRight Fo sort ((shoreKindCharts M).strCarrier [false, true]) η =
      listRight Fo sort η * (cupMap Fo (q := q) sort)ᴴ := by
  have h := adjRight_carrierHom sort _ _ _ (legCap_hom M) η
  rw [show adjRight Fo sort ((shoreKindCharts M).strCarrier []) η = listRight Fo sort η ⊗ₖ (1 : Matrix Unit Unit ℂ)
    from adjRight_unitC sort η] at h
  rw [cupMap_conj_eq]
  set X : Matrix (G × Unit) (G × strType q [false, true]) ℂ := (1 : Matrix G G ℂ) ⊗ₖ legCapVec q with hX
  have e1 : X.submatrix (fun g : G => (g, ())) id * adjRight Fo sort ((shoreKindCharts M).strCarrier [false, true]) η =
      (X * adjRight Fo sort ((shoreKindCharts M).strCarrier [false, true]) η).submatrix (fun g : G => (g, ())) id := by
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  have h' : X * adjRight Fo sort ((shoreKindCharts M).strCarrier [false, true]) η =
      (listRight Fo sort η ⊗ₖ (1 : Matrix Unit Unit ℂ)) * X := h
  rw [e1, h']
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Fintype.sum_unique, Matrix.one_apply_eq, mul_one]

/-- The cap of `Vᵛ V` commutes with the left action: `cup^* l(η) = L_η cup^*`. -/
theorem cupMap_conj_adjLeft (η : G → ℂ) :
    (cupMap Fo (q := q) sort)ᴴ * adjLeft (Y := strType q [false, true]) Fo sort η =
      listLeft Fo sort η * (cupMap Fo (q := q) sort)ᴴ := by
  have h := adjLeft_kron_comm sort (legCapVec q : Matrix Unit (strType q [false, true]) ℂ) η (F := Fo)
  rw [cupMap_conj_eq]
  set X : Matrix (G × Unit) (G × strType q [false, true]) ℂ := (1 : Matrix G G ℂ) ⊗ₖ legCapVec q with hX
  have h' : X * adjLeft (Y := strType q [false, true]) Fo sort η =
      (listLeft Fo sort η ⊗ₖ (1 : Matrix Unit Unit ℂ)) * X := h
  have e1 : X.submatrix (fun g : G => (g, ())) id * adjLeft (Y := strType q [false, true]) Fo sort η =
      (X * adjLeft (Y := strType q [false, true]) Fo sort η).submatrix (fun g : G => (g, ())) id := by
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [e1, h']
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Fintype.sum_unique, Matrix.one_apply_eq, mul_one]

variable (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)


/-- **The cap is right linear**: `ev (1 ⊗ r(η)) = R_η ev`. -/
theorem legCap_right (η : G → ℂ) :
    (legCap (shoreKindCharts M) sort pc) * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      adjRight Fo sort ((shoreKindCharts M).strCarrier [true]) η) = listRight Fo sort η * (legCap (shoreKindCharts M) sort pc) := by
  have hc : ((legHs (shoreKindCharts M) sort pc) ⊗ₖ (legMs (q := q) sort pc)) * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      adjRight Fo sort ((shoreKindCharts M).strCarrier [true]) η) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        adjRight Fo sort ((shoreKindCharts M).strCarrier [true]) η) * ((legHs (shoreKindCharts M) sort pc) ⊗ₖ (legMs (q := q) sort pc)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, legMs,
      adjLeft_adjRight_comm]
  unfold legCap
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, Matrix.mul_assoc (cupMap Fo (q := q) sort)ᴴ,
    strConcat_single_adjRight, ← Matrix.mul_assoc, cupMap_conj_adjRight]
  simp only [Matrix.mul_assoc]

/-- **The cap is left linear**: `ev (l(η) ⊗ 1) = L_η ev`. -/
theorem legCap_left (η : G → ℂ) :
    (legCap (shoreKindCharts M) sort pc) * (adjLeft (Y := strType q [false]) Fo sort η ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) = listLeft Fo sort η * (legCap (shoreKindCharts M) sort pc) := by
  have hc : ((legHs (shoreKindCharts M) sort pc) ⊗ₖ (legMs (q := q) sort pc)) * (adjLeft (Y := strType q [false]) Fo sort η ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (adjLeft (Y := strType q [false]) Fo sort η ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * ((legHs (shoreKindCharts M) sort pc) ⊗ₖ (legMs (q := q) sort pc)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, legHs,
      adjLeft_adjRight_comm]
  have hl : strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl *
      (adjLeft (Y := strType q [false]) Fo sort η ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      adjLeft (Y := strType q [false, true]) Fo sort η *
        strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl := by
    have h := strConcat_adjLeft (K := shoreKindCharts M) (sort := sort) [false] [true] η
    exact h
  unfold legCap
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, Matrix.mul_assoc (cupMap Fo (q := q) sort)ᴴ, hl,
    ← Matrix.mul_assoc, cupMap_conj_adjLeft]
  simp only [Matrix.mul_assoc]

/-- **The cap balances the middle**: `ev (r(η) ⊗ 1) = ev (1 ⊗ l(η))`, at a central place. -/
theorem legCap_balance (hy : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc) (η : G → ℂ) :
    (legCap (shoreKindCharts M) sort pc) * (adjRight Fo sort ((shoreKindCharts M).strCarrier [false]) η ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
    (legCap (shoreKindCharts M) sort pc) * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      adjLeft (Y := strType q [true]) Fo sort η) := by
  have hr := isRightActionOf_adjRight (Y := strType q [false]) (sort := sort) ((shoreKindCharts M).strCarrier [false])
  have hl := isLeftActionOf_adjLeft (Y := strType q [true]) (sort := sort) (F := Fo)
  have hQ : (legHs (shoreKindCharts M) sort pc) * adjRight Fo sort ((shoreKindCharts M).strCarrier [false]) η =
      adjRight Fo sort ((shoreKindCharts M).strCarrier [false]) η * (legHs (shoreKindCharts M) sort pc) := by
    rw [legHs, ← hr.mul, ← hr.mul, hy]
  have hP : (legMs (q := q) sort pc) * adjLeft (Y := strType q [true]) Fo sort η = adjLeft Fo sort η * (legMs (q := q) sort pc) := by
    rw [legMs, ← hl.mul, ← hl.mul, hy]
  have hb : strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl *
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ adjLeft (Y := strType q [true]) Fo sort η) =
      strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl *
        (adjRight Fo sort ((shoreKindCharts M).strCarrier [false]) η ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) := by
    have h := strConcat_balance (K := shoreKindCharts M) (sort := sort) [false] [true] η
    exact h
  have c1 : ((legHs (shoreKindCharts M) sort pc) ⊗ₖ (legMs (q := q) sort pc)) * (adjRight Fo sort ((shoreKindCharts M).strCarrier [false]) η ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (adjRight Fo sort ((shoreKindCharts M).strCarrier [false]) η ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * ((legHs (shoreKindCharts M) sort pc) ⊗ₖ (legMs (q := q) sort pc)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hQ]
  have c2 : ((legHs (shoreKindCharts M) sort pc) ⊗ₖ (legMs (q := q) sort pc)) * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      adjLeft (Y := strType q [true]) Fo sort η) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
        adjLeft (Y := strType q [true]) Fo sort η) * ((legHs (shoreKindCharts M) sort pc) ⊗ₖ (legMs (q := q) sort pc)) := by
    rw [← Matrix.mul_kronecker_mul (legHs (shoreKindCharts M) sort pc) 1 (legMs (q := q) sort pc)
        (adjLeft (Y := strType q [true]) Fo sort η),
      ← Matrix.mul_kronecker_mul 1 (legHs (shoreKindCharts M) sort pc) (adjLeft (Y := strType q [true]) Fo sort η)
        (legMs (q := q) sort pc), Matrix.mul_one, Matrix.one_mul, hP]
  unfold legCap
  simp only [Matrix.mul_assoc]
  rw [c1, c2, ← Matrix.mul_assoc (strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl),
    ← Matrix.mul_assoc (strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl), hb]

/-- **The cap is cut by the legs**: `ev (Q ⊗ P) = ev`. -/
theorem legCap_cut (hQ : (legHs (shoreKindCharts M) sort pc) * (legHs (shoreKindCharts M) sort pc) = (legHs (shoreKindCharts M) sort pc)) (hP : (legMs (q := q) sort pc) * (legMs (q := q) sort pc) = (legMs (q := q) sort pc)) : (legCap (shoreKindCharts M) sort pc) * ((legHs (shoreKindCharts M) sort pc) ⊗ₖ (legMs (q := q) sort pc)) = (legCap (shoreKindCharts M) sort pc) := by
  unfold legCap
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQ, hP]

/-- **The host is the concatenation of the two cut legs**: `E ε_{V,Vᵛ} = ε_{V,Vᵛ} (P ⊗ Q)`. -/
theorem returning_host_concat :
    returning (shoreKindCharts M) sort pc (padded []) *
        strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl =
      strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl * ((legMs (q := q) sort pc) ⊗ₖ (legHs (shoreKindCharts M) sort pc)) := by
  have hl : adjLeft (Y := strType q (padded [])) Fo sort pc *
      strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl =
      strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl *
        (adjLeft (Y := strType q [true]) Fo sort pc ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
    have h := strConcat_adjLeft (K := shoreKindCharts M) (sort := sort) [true] [false] pc
    exact h.symm
  have hr : strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl *
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        adjRight Fo sort ((shoreKindCharts M).strCarrier [false]) pc) =
      adjRight Fo sort ((shoreKindCharts M).strCarrier (padded [])) pc *
        strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl :=
    strConcat_single_adjRight (shoreKindCharts M) sort true [false] pc
  unfold returning returnProj
  rw [Matrix.mul_assoc, ← hr, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]


/-- **The normalised cap `a = c^{-1/2} ev` is a coisometry**, `a a^* = 1`, when `ev ev^* = c` with `c > 0`. -/
theorem normCap_coiso (c : ℝ) (hc : 0 < c) (h : (legCap (shoreKindCharts M) sort pc) * (legCap (shoreKindCharts M) sort pc)ᴴ = (c : ℂ) • 1) :
    ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • (legCap (shoreKindCharts M) sort pc)) * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • (legCap (shoreKindCharts M) sort pc))ᴴ = 1 := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  have key : (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have e : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
    rw [e]; simp
  rw [key, one_smul]

end Shores

end SymPlGH.Paper.Section15Steps
