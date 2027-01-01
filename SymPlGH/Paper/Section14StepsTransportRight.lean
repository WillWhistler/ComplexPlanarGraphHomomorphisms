module

public import SymPlGH.Paper.Section14StepsTransportLeft
public import SymPlGH.Paper.Section14StepsBaseVectorMap

/-!
# The transport commutes with the passages of the other colour (Section 14.6, "Carrying a base vector past a
wire", `The right colour')

Let the string `𝕏` run from `1` to `1` with the passages `L` of the left and `R` of the right colour (14.yb).

* `ybvar1`, `ybvar` (14.ybvar1), (14.ybvar): two further forms of (14.yb), each obtained by absorbing projections by
  the orthogonality in a row and the sum over a column;
* `cK_unit`, `cK` (14.cK): on all matrices, `∑_{y'} (κ_{y'y} ⊗ R_{ŷy'}) π = π ∑_{y'} (R_{y'y} ⊗ κ_{ŷy'})`;
* `transR_right`: if `κ` carries `𝕄` and `𝕹` into themselves, the restriction commutes with the passages of the
  other colour formed with the exponents `1, 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsTransport

open Matrix SymPlGH.Paper.StepsChannelBridge SymPlGH.Paper.StepsRuns
open scoped Matrix Kronecker ComplexConjugate

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]
  {L R : ι → ι → Matrix X X ℂ} {C : Matrix ι ι ℂ}

/-- **(14.ybvar1)**: `∑_{z,ŷ'} ⟨z, ŷ | ŷ', z''⟩ L_{zx''} R_{ŷ'y} = ∑_{y',x} ⟨x'', y' | y, x⟩ R_{ŷy'} L_{z''x}`. -/
theorem ybvar1 (hL : PassageBlocks L) (runs : RunsFrom C L R 1 1) (yh y z'' x'' : ι) :
    ∑ z, ∑ yh', coef C 1 z yh yh' z'' • (L z x'' * R yh' y) = ∑ y', ∑ x, coef C 1 x'' y' y x • (R yh y' * L z'' x) := by
  have key : ∀ z x, L z x'' * (∑ x', ∑ y', coef C 1 x' y' y x • (L z x' * R yh y')) * L z'' x =
      L z x'' * (∑ z', ∑ yh', coef C 1 z yh yh' z' • (R yh' y * L z' x)) * L z'' x := fun z x => by
    rw [runs z yh y x]
  have lhs : ∑ z, ∑ x, L z x'' * (∑ x', ∑ y', coef C 1 x' y' y x • (L z x' * R yh y')) * L z'' x =
      ∑ y', ∑ x, coef C 1 x'' y' y x • (R yh y' * L z'' x) := by
    have absorb : ∀ x x' y', ∑ z, L z x'' * (coef C 1 x' y' y x • (L z x' * R yh y')) * L z'' x =
        if x'' = x' then coef C 1 x'' y' y x • (R yh y' * L z'' x) else 0 := fun x x' y' => by
      have e : ∀ z, L z x'' * (coef C 1 x' y' y x • (L z x' * R yh y')) * L z'' x =
          coef C 1 x' y' y x • ((L z x'' * L z x') * (R yh y' * L z'' x)) := fun z => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      simp only [e, ← Finset.smul_sum, ← Finset.sum_mul, sum_row_mul hL]
      split_ifs with h
      · subst h; simp
      · simp
    calc ∑ z, ∑ x, L z x'' * (∑ x', ∑ y', coef C 1 x' y' y x • (L z x' * R yh y')) * L z'' x
        = ∑ x, ∑ x', ∑ y', ∑ z, L z x'' * (coef C 1 x' y' y x • (L z x' * R yh y')) * L z'' x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ x, ∑ y', coef C 1 x'' y' y x • (R yh y' * L z'' x) := by
          simp only [absorb]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x'' (fun b _ hb => Finset.sum_eq_zero fun y' _ => if_neg (Ne.symm hb)) (by simp)]
          simp
      _ = _ := Finset.sum_comm
  have rhs : ∑ z, ∑ x, L z x'' * (∑ z', ∑ yh', coef C 1 z yh yh' z' • (R yh' y * L z' x)) * L z'' x =
      ∑ z, ∑ yh', coef C 1 z yh yh' z'' • (L z x'' * R yh' y) := by
    have absorb : ∀ z z' yh', ∑ x, L z x'' * (coef C 1 z yh yh' z' • (R yh' y * L z' x)) * L z'' x =
        if z' = z'' then coef C 1 z yh yh' z'' • (L z x'' * R yh' y) else 0 := fun z z' yh' => by
      have e : ∀ x, L z x'' * (coef C 1 z yh yh' z' • (R yh' y * L z' x)) * L z'' x =
          coef C 1 z yh yh' z' • ((L z x'' * R yh' y) * (L z' x * L z'' x)) := fun x => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      simp only [e, ← Finset.smul_sum, ← Finset.mul_sum, sum_col_mul hL]
      split_ifs with h
      · subst h; simp
      · simp
    refine Finset.sum_congr rfl fun z _ => ?_
    calc ∑ x, L z x'' * (∑ z', ∑ yh', coef C 1 z yh yh' z' • (R yh' y * L z' x)) * L z'' x
        = ∑ z', ∑ yh', ∑ x, L z x'' * (coef C 1 z yh yh' z' • (R yh' y * L z' x)) * L z'' x := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          simp only [absorb]
          rw [Finset.sum_eq_single z'' (fun b _ hb => Finset.sum_eq_zero fun y' _ => if_neg hb) (by simp)]
          simp
  have := Finset.sum_congr rfl fun z (_ : z ∈ Finset.univ) => Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => key z x
  rw [lhs, rhs] at this
  exact this.symm

/-- **(14.ybvar)**: `∑_{z,ŷ} ⟨z, ŷ | ŷ'', z''⟩ R_{ŷy''} L_{zx''} = ∑_{x,y} ⟨x'', y'' | y, x⟩ L_{z''x} R_{ŷ''y}`. -/
theorem ybvar (hL : PassageBlocks L) (hR : PassageBlocks R) (runs : RunsFrom C L R 1 1) (yh'' y'' z'' x'' : ι) :
    ∑ yh, ∑ z, coef C 1 z yh yh'' z'' • (R yh y'' * L z x'') = ∑ y, ∑ x, coef C 1 x'' y'' y x • (L z'' x * R yh'' y) := by
  have key : ∀ yh y, R yh y'' * (∑ z, ∑ yh', coef C 1 z yh yh' z'' • (L z x'' * R yh' y)) * R yh'' y =
      R yh y'' * (∑ y', ∑ x, coef C 1 x'' y' y x • (R yh y' * L z'' x)) * R yh'' y := fun yh y => by
    rw [ybvar1 hL runs yh y z'' x'']
  have lhs : ∑ yh, ∑ y, R yh y'' * (∑ z, ∑ yh', coef C 1 z yh yh' z'' • (L z x'' * R yh' y)) * R yh'' y =
      ∑ yh, ∑ z, coef C 1 z yh yh'' z'' • (R yh y'' * L z x'') := by
    refine Finset.sum_congr rfl fun yh _ => ?_
    have absorb : ∀ z yh', ∑ y, R yh y'' * (coef C 1 z yh yh' z'' • (L z x'' * R yh' y)) * R yh'' y =
        if yh' = yh'' then coef C 1 z yh yh'' z'' • (R yh y'' * L z x'') else 0 := fun z yh' => by
      have e : ∀ y, R yh y'' * (coef C 1 z yh yh' z'' • (L z x'' * R yh' y)) * R yh'' y =
          coef C 1 z yh yh' z'' • ((R yh y'' * L z x'') * (R yh' y * R yh'' y)) := fun y => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      simp only [e, ← Finset.smul_sum, ← Finset.mul_sum, sum_col_mul hR]
      split_ifs with h
      · subst h; simp
      · simp
    calc ∑ y, R yh y'' * (∑ z, ∑ yh', coef C 1 z yh yh' z'' • (L z x'' * R yh' y)) * R yh'' y
        = ∑ z, ∑ yh', ∑ y, R yh y'' * (coef C 1 z yh yh' z'' • (L z x'' * R yh' y)) * R yh'' y := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          simp only [absorb]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single yh'' (fun b _ hb => if_neg hb) (by simp)]
          simp
  have rhs : ∑ yh, ∑ y, R yh y'' * (∑ y', ∑ x, coef C 1 x'' y' y x • (R yh y' * L z'' x)) * R yh'' y =
      ∑ y, ∑ x, coef C 1 x'' y'' y x • (L z'' x * R yh'' y) := by
    have absorb : ∀ y y' x, ∑ yh, R yh y'' * (coef C 1 x'' y' y x • (R yh y' * L z'' x)) * R yh'' y =
        if y'' = y' then coef C 1 x'' y'' y x • (L z'' x * R yh'' y) else 0 := fun y y' x => by
      have e : ∀ yh, R yh y'' * (coef C 1 x'' y' y x • (R yh y' * L z'' x)) * R yh'' y =
          coef C 1 x'' y' y x • ((R yh y'' * R yh y') * (L z'' x * R yh'' y)) := fun yh => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      simp only [e, ← Finset.smul_sum, ← Finset.sum_mul, sum_row_mul hR]
      split_ifs with h
      · subst h; simp
      · simp
    calc ∑ yh, ∑ y, R yh y'' * (∑ y', ∑ x, coef C 1 x'' y' y x • (R yh y' * L z'' x)) * R yh'' y
        = ∑ y, ∑ y', ∑ x, ∑ yh, R yh y'' * (coef C 1 x'' y' y x • (R yh y' * L z'' x)) * R yh'' y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          simp only [absorb]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single y'' (fun b _ hb => Finset.sum_eq_zero fun x _ => if_neg (Ne.symm hb)) (by simp)]
          simp
  have := Finset.sum_congr rfl fun yh (_ : yh ∈ Finset.univ) => Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) =>
    key yh y
  rw [lhs, rhs] at this
  exact this

/-- **The adjoint of (14.ybvar)**:
`∑_{z,ŷ} conj ⟨z, ŷ | ŷ'', z''⟩ L_{zx''} R_{ŷy''} = ∑_{x,y} conj ⟨x'', y'' | y, x⟩ R_{ŷ''y} L_{z''x}`. -/
theorem ybvar_adj (hL : PassageBlocks L) (hR : PassageBlocks R) (runs : RunsFrom C L R 1 1) (yh'' y'' z'' x'' : ι) :
    ∑ yh, ∑ z, conj (coef C 1 z yh yh'' z'') • (L z x'' * R yh y'') =
      ∑ y, ∑ x, conj (coef C 1 x'' y'' y x) • (R yh'' y * L z'' x) := by
  have h := congrArg Matrix.conjTranspose (ybvar hL hR runs yh'' y'' z'' x'')
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, hL.herm, hR.herm] at h
  exact h

theorem kap_single (yh y z z' a b : ι) :
    StepsOtherColour.kap C 1 1 yh y (Matrix.single a b 1) z z' =
      ∑ y'', coef C 1 z y'' y a * conj (coef C 1 z' y'' yh b) := by
  rw [StepsBaseVectorMap.kap_apply_coef]
  rw [Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => by
    simp [Matrix.single_apply, Ne.symm hc]) (by simp)]
  rw [Finset.sum_eq_single b (fun c _ hc => Finset.sum_eq_zero fun e _ => by
    simp [Matrix.single_apply, Ne.symm hc]) (by simp)]
  simp [Matrix.single_apply]

/-- **(14.cK) on a matrix unit**. -/
theorem cK_unit (hL : PassageBlocks L) (hR : PassageBlocks R) (runs : RunsFrom C L R 1 1) (x x' y yh z z' : ι) :
    ∑ y', ∑ a, ∑ b, StepsOtherColour.kap C 1 1 y' y (Matrix.single a b 1) z z' • (R yh y' * (L x' b * L x a)) =
      ∑ y', pastC L (StepsOtherColour.kap C 1 1 yh y' (Matrix.single x x' 1)) z z' * R y' y := by
  -- the right side, step by step
  have s1 : ∑ y', pastC L (StepsOtherColour.kap C 1 1 yh y' (Matrix.single x x' 1)) z z' * R y' y =
      ∑ z₂, ∑ y'', conj (coef C 1 z₂ y'' yh x') •
        (L z₂ z' * ∑ z₁, ∑ y', coef C 1 z₁ y'' y' x • (L z₁ z * R y' y)) := by
    simp only [pastC, kap_single, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [sum4_swap (fun y' z₁ z₂ y'' => (coef C 1 z₁ y'' y' x * conj (coef C 1 z₂ y'' yh x')) •
      (L z₂ z' * (L z₁ z * R y' y)))]
    refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun y'' _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have s3 : ∑ z₂, ∑ y'', conj (coef C 1 z₂ y'' yh x') •
        (L z₂ z' * ∑ z₁, ∑ y', coef C 1 z₁ y'' y' x • (L z₁ z * R y' y)) =
      ∑ y₀, ∑ x₁, coef C 1 z y₀ y x₁ •
        ((∑ y'', ∑ z₂, conj (coef C 1 z₂ y'' yh x') • (L z₂ z' * R y'' y₀)) * L x x₁) := by
    have hy : ∀ y'', ∑ z₁, ∑ y', coef C 1 z₁ y'' y' x • (L z₁ z * R y' y) =
        ∑ y₀, ∑ x₁, coef C 1 z y₀ y x₁ • (R y'' y₀ * L x x₁) := fun y'' => ybvar1 hL runs y'' y x z
    simp only [hy]
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    rw [sum4_swap (fun z₂ y'' y₀ x₁ => (conj (coef C 1 z₂ y'' yh x') * coef C 1 z y₀ y x₁) •
      (L z₂ z' * (R y'' y₀ * L x x₁)))]
    refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have s4 : ∀ y₀, ∑ y'', ∑ z₂, conj (coef C 1 z₂ y'' yh x') • (L z₂ z' * R y'' y₀) =
      ∑ y', ∑ x₂, conj (coef C 1 z' y₀ y' x₂) • (R yh y' * L x' x₂) := fun y₀ =>
    ybvar_adj hL hR runs yh y₀ x' z'
  rw [s1, s3]
  simp only [s4]
  simp only [kap_single, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Finset.sum_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  symm
  calc ∑ y₀, ∑ x₁, ∑ y', ∑ x₂, (coef C 1 z y₀ y x₁ * conj (coef C 1 z' y₀ y' x₂)) • (R yh y' * (L x' x₂ * L x x₁))
      = ∑ y', ∑ x₂, ∑ y₀, ∑ x₁, (coef C 1 z y₀ y x₁ * conj (coef C 1 z' y₀ y' x₂)) • (R yh y' * (L x' x₂ * L x x₁)) :=
        sum4_swap _
    _ = ∑ y', ∑ x₁, ∑ x₂, ∑ y₀, (coef C 1 z y₀ y x₁ * conj (coef C 1 z' y₀ y' x₂)) • (R yh y' * (L x' x₂ * L x x₁)) := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        calc ∑ x₂, ∑ y₀, ∑ x₁, (coef C 1 z y₀ y x₁ * conj (coef C 1 z' y₀ y' x₂)) • (R yh y' * (L x' x₂ * L x x₁))
            = ∑ x₂, ∑ x₁, ∑ y₀, (coef C 1 z y₀ y x₁ * conj (coef C 1 z' y₀ y' x₂)) • (R yh y' * (L x' x₂ * L x x₁)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

theorem kap_linear (yh y : ι) {κ : Type} [Fintype κ] (c : κ → ℂ) (Z : κ → Matrix ι ι ℂ) :
    StepsOtherColour.kap C 1 1 yh y (∑ i, c i • Z i) = ∑ i, c i • StepsOtherColour.kap C 1 1 yh y (Z i) := by
  simp only [StepsOtherColour.kap, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_comm

theorem kap11_sum (yh y : ι) {κ : Type} [Fintype κ] (Z : κ → Matrix ι ι ℂ) :
    StepsOtherColour.kap C 1 1 yh y (∑ i, Z i) = ∑ i, StepsOtherColour.kap C 1 1 yh y (Z i) := by
  have := kap_linear (C := C) yh y (fun _ => (1 : ℂ)) Z
  simpa using this

theorem kap11_smul (yh y : ι) (c : ℂ) (Z : Matrix ι ι ℂ) :
    StepsOtherColour.kap C 1 1 yh y (c • Z) = c • StepsOtherColour.kap C 1 1 yh y Z := by
  have := kap_linear (C := C) yh y (fun _ : Unit => c) (fun _ => Z)
  simpa using this

theorem pastC_smul (c : ℂ) (Z : Matrix ι ι ℂ) (a b : ι) : pastC L (c • Z) a b = c • pastC L Z a b := by
  have := pastC_linear (L := L) (fun _ : Unit => c) (fun _ => Z) a b
  simpa using this

theorem single_expand (Z : Matrix ι ι ℂ) : Z = ∑ x, ∑ x', Z x x' • Matrix.single x x' (1 : ℂ) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
  simp

theorem pastC_single (x x' a b : ι) : pastC L (Matrix.single x x' 1) a b = L x' b * L x a := by
  simp only [pastC, Matrix.single_apply]
  rw [Finset.sum_eq_single x (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hc]) (by simp),
    Finset.sum_eq_single x' (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
  simp

/-- **(14.cK) on all matrices**: `∑_{y'} (κ_{y'y} ⊗ R_{ŷy'}) π = π ∑_{y'} (R_{y'y} ⊗ κ_{ŷy'})`, in coefficients. -/
theorem cK (hL : PassageBlocks L) (hR : PassageBlocks R) (runs : RunsFrom C L R 1 1) (y yh : ι)
    (Z : Matrix ι ι ℂ) (z z' : ι) :
    ∑ y', ∑ a, ∑ b, StepsOtherColour.kap C 1 1 y' y (Matrix.single a b 1) z z' • (R yh y' * pastC L Z a b) =
      ∑ y', pastC L (StepsOtherColour.kap C 1 1 yh y' Z) z z' * R y' y := by
  have hZ := single_expand Z
  have lhsZ : ∀ a b, pastC L Z a b = ∑ x, ∑ x', Z x x' • (L x' b * L x a) := fun a b => rfl
  have rhsZ : ∀ y', pastC L (StepsOtherColour.kap C 1 1 yh y' Z) z z' =
      ∑ x, ∑ x', Z x x' • pastC L (StepsOtherColour.kap C 1 1 yh y' (Matrix.single x x' 1)) z z' := fun y' => by
    conv_lhs => rw [hZ]
    simp only [kap11_sum, kap11_smul, pastC_sumMat, pastC_smul]
  simp only [lhsZ, rhsZ, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  have u := fun x x' => cK_unit hL hR runs x x' y yh z z'
  calc ∑ y', ∑ a, ∑ b, ∑ x, ∑ x', (StepsOtherColour.kap C 1 1 y' y (Matrix.single a b 1) z z' * Z x x') •
          (R yh y' * (L x' b * L x a))
      = ∑ x, ∑ x', Z x x' • ∑ y', ∑ a, ∑ b, StepsOtherColour.kap C 1 1 y' y (Matrix.single a b 1) z z' •
          (R yh y' * (L x' b * L x a)) := by
        simp only [Finset.smul_sum, smul_smul]
        have e : ∀ y', ∑ a, ∑ b, ∑ x, ∑ x', (StepsOtherColour.kap C 1 1 y' y (Matrix.single a b 1) z z' * Z x x') •
            (R yh y' * (L x' b * L x a)) = ∑ x, ∑ x', ∑ a, ∑ b, (Z x x' * StepsOtherColour.kap C 1 1 y' y
              (Matrix.single a b 1) z z') • (R yh y' * (L x' b * L x a)) := fun y' => by
          rw [sum4_swap]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
        simp only [e]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ x, ∑ x', Z x x' • ∑ y', pastC L (StepsOtherColour.kap C 1 1 yh y' (Matrix.single x x' 1)) z z' * R y' y := by
        simp only [u]
    _ = _ := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        exact Finset.sum_comm

section Restrict

open SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsBaseVector SymPlGH.Paper.StepsOtherPassage
  SymPlGH.Paper.StepsDisplacementRuns

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

theorem elt_sum' (N : DisplacementWire A) {κ : Type} [Fintype κ] (v : κ → Fin r → ℂ) :
    elt N (∑ i, v i) = ∑ i, elt N (v i) := by
  have := elt_sum_smul N (fun _ => (1 : ℂ)) v
  simpa using this

theorem elt_smul' (N : DisplacementWire A) (c : ℂ) (v : Fin r → ℂ) : elt N (c • v) = c • elt N v := by
  have := elt_sum_smul N (fun _ : Unit => c) (fun _ => v)
  simpa using this

theorem ymat_linear {κ : Type} [Fintype κ] (c : κ → ℂ) (Z : κ → Matrix ι ι ℂ) (ν μ : X) :
    ymat L (∑ i, c i • Z i) ν μ = ∑ i, c i • ymat L (Z i) ν μ := by
  ext a b
  simp only [ymat, Matrix.of_apply, pastC_linear, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem kron_mul_apply' {P Q T : Type} [Fintype P] [Fintype Q] (B : Matrix P P ℂ) (B' : Matrix Q Q ℂ)
    (Y : Matrix (P × Q) T ℂ) (p : P) (q : Q) (t : T) :
    ((B ⊗ₖ B') * Y) (p, q) t = ∑ p', ∑ q', B p p' * B' q q' * Y (p', q') t := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]

theorem mul_kron_apply' {P Q T : Type} [Fintype P] [Fintype Q] (Y : Matrix T (P × Q) ℂ) (B : Matrix P P ℂ)
    (B' : Matrix Q Q ℂ) (t : T) (p : P) (q : Q) :
    (Y * (B ⊗ₖ B')) t (p, q) = ∑ p', ∑ q', Y t (p', q') * B p' p * B' q' q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, mul_assoc]

theorem kap_expand (yh y : ι) (W : Matrix ι ι ℂ) (z z' : ι) :
    StepsOtherColour.kap C 1 1 yh y W z z' =
      ∑ a, ∑ b, W a b * StepsOtherColour.kap C 1 1 yh y (Matrix.single a b 1) z z' := by
  conv_lhs => rw [single_expand W]
  simp only [kap11_sum, kap11_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **The transport commutes with the passages of the other colour**: with `κ` carrying `𝕄` and `𝕹` into
themselves, `(∑_{y'} R_{y'y}[𝕹] ⊗ R_{ŷy'}) π = π ∑_{y'} (R_{y'y} ⊗ R_{ŷy'}[𝕄])`. -/
theorem transR_right [Nonempty ι] (hL : PassageBlocks L) (hR : PassageBlocks R) (runs : RunsFrom C L R 1 1)
    {M N : DisplacementWire A} (hmaps : Maps L M N)
    (hM : ∀ yh y g, StepsOtherColour.kap C 1 1 yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)))
    (hN : ∀ yh y g, StepsOtherColour.kap C 1 1 yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N)))
    (y yh : ι) :
    (∑ y', compression N C 1 1 y' y ⊗ₖ R yh y') * transR L M N =
      transR L M N * ∑ y', R y' y ⊗ₖ compression M C 1 1 yh y' := by
  ext ⟨h, μ⟩ ⟨ν, g⟩
  set u : Fin r → ℂ := fun h => ((∑ y', compression N C 1 1 y' y ⊗ₖ R yh y') * transR L M N) (h, μ) (ν, g)
    with hu
  set u' : Fin r → ℂ := fun h => (transR L M N * ∑ y', R y' y ⊗ₖ compression M C 1 1 yh y') (h, μ) (ν, g)
    with hu'
  have hu2 : u = fun h => ∑ y', ∑ μ', R yh y' μ μ' *
      (compression N C 1 1 y' y *ᵥ fun h' => transR L M N (h', μ') (ν, g)) h := by
    funext h
    simp only [hu, Matrix.sum_mul, Matrix.sum_apply, kron_mul_apply', Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hu2' : u' = fun h => ∑ y', ∑ ν', R y' y ν' ν *
      ∑ g', compression M C 1 1 yh y' g' g * transR L M N (h, μ) (ν', g') := by
    funext h
    simp only [hu', Matrix.mul_sum, Matrix.sum_apply, mul_kron_apply', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have eU : elt N u = ∑ y', ∑ μ', R yh y' μ μ' • StepsOtherColour.kap C 1 1 y' y (ymat L (basis M g) ν μ') := by
    have e : (fun h => ∑ y', ∑ μ', R yh y' μ μ' *
        (compression N C 1 1 y' y *ᵥ fun h' => transR L M N (h', μ') (ν, g)) h) =
        ∑ y', ∑ μ', R yh y' μ μ' • (compression N C 1 1 y' y *ᵥ fun h' => transR L M N (h', μ') (ν, g)) := by
      funext h; simp [Finset.sum_apply]
    rw [hu2, e, elt_sum']
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [elt_sum']
    refine Finset.sum_congr rfl fun μ' _ => ?_
    rw [elt_smul', ← exists_compression N hN y' y, elt_transR hmaps]
  have eU' : elt N u' = ∑ y', ∑ ν', R y' y ν' ν • ymat L (StepsOtherColour.kap C 1 1 yh y' (basis M g)) ν' μ := by
    have e : u' = ∑ y', ∑ ν', R y' y ν' ν • ∑ g', compression M C 1 1 yh y' g' g •
        (fun h => transR L M N (h, μ) (ν', g')) := by
      rw [hu2']; funext h; simp [Finset.sum_apply, Finset.mul_sum]
    have elt_single : elt M (Pi.single g 1) = basis M g := by simp [elt, Pi.single_apply]
    have kapM : ∀ y', StepsOtherColour.kap C 1 1 yh y' (basis M g) =
        ∑ g', compression M C 1 1 yh y' g' g • basis M g' := fun y' => by
      rw [← elt_single, exists_compression M hM yh y']
      simp [elt, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e, elt_sum']
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [elt_sum']
    refine Finset.sum_congr rfl fun ν' _ => ?_
    rw [elt_smul', elt_sum_smul, kapM y', ymat_linear]
    simp only [elt_transR hmaps]
  have eq : elt N u = elt N u' := by
    rw [eU, eU']
    ext z z'
    have hc := congrFun (congrFun (cK hL hR runs y yh (basis M g) z z') μ) ν
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at hc ⊢
    calc ∑ y', ∑ μ', R yh y' μ μ' * StepsOtherColour.kap C 1 1 y' y (ymat L (basis M g) ν μ') z z'
        = ∑ y', ∑ a, ∑ b, StepsOtherColour.kap C 1 1 y' y (Matrix.single a b 1) z z' *
            ∑ j, R yh y' μ j * pastC L (basis M g) a b j ν := by
          refine Finset.sum_congr rfl fun y' _ => ?_
          have hk : ∀ μ', StepsOtherColour.kap C 1 1 y' y (ymat L (basis M g) ν μ') z z' =
              ∑ a, ∑ b, ymat L (basis M g) ν μ' a b * StepsOtherColour.kap C 1 1 y' y (Matrix.single a b 1) z z' :=
            fun μ' => kap_expand y' y _ z z'
          rw [Finset.sum_congr rfl fun μ' _ => by rw [hk μ']]
          simp only [ymat, Matrix.of_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ y', ∑ j, pastC L (StepsOtherColour.kap C 1 1 yh y' (basis M g)) z z' μ j * R y' y j ν := hc
      _ = _ := by
          simp only [ymat, Matrix.of_apply]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have : u = u' := by
    funext h
    rw [← tf_basis_elt N h u, ← tf_basis_elt N h u', eq]
  exact congrFun this h

end Restrict

end SymPlGH.Paper.StepsTransport
