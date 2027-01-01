module

public import SymPlGH.Paper.Section15StepsLiftsCrossLaws
public import SymPlGH.Paper.Section15StepsLiftsReadout
public import SymPlGH.Paper.Section15GradeZeroNeutralBank
public import SymPlGH.Paper.Section15StepsShoreChartsGluing
public import SymPlGH.Paper.Section15StepsLiftsPadBalanced
public import SymPlGH.Paper.Section15StepsStringPassagesProofFrobOne

/-!
# Section 15.11, group D8: the realisations are realisable, and so is `c_{X,Y}` (Lemmas 15.46, 15.47)

A lift of grade zero is read on strings of legs through its realisation `ρ_X`. A map between lifts is
realisable when it is realisable read through the realisations.

* `PassagesRealised`: the passages `R_{X,T}` of a lift, read through a realisation `ρ_X`, are realisable:
  `ν⁻¹ ε_{T,T_X} (1 ⊗ ρ_X) R_{X,T} (ρ_X^* ⊗ 1) ε_{T_X,T}^*` (Lemma 15.46, "`ρ_X` is realisable").
* `liftCrossRealised`: `c_{X,Y}` read through the two realisations,
  `(ν_Y ν_X)⁻¹ ε (ρ_Y ⊗ ρ_X) c_{X,Y} (ρ_X ⊗ ρ_Y)^* ε^*`.
* `liftCrossRealised_eq`: it is the passage of the first lift through `T_Y`, read through `ρ_X`, between
  the range projections of `ρ_Y` on the two sides.
* `strConcat_realisable`, `concat_one_realisable`, `concat_realisable_one`: at the charts of the shores,
  the concatenation of two strings with lists adjoined is realisable, and so are `ε (1 ⊗ f) ε^*` and
  `ε (f ⊗ 1) ε^*` for a realisable `f`.
* `stringWC`, `ReadoutRealisable`: a string of fine classes read on the boundary, and realisable readouts.
* `liftCross_realisable_statement`, `liftCross_realisable` (Lemma 15.47): `c_{X,Y}` is realisable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section General

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {L₁ S : Type} [Fintype L₁] [DecidableEq L₁]
  [Fintype S] [DecidableEq S]

/-- **The product over `𝒩` carried by a map on the first factor**: if `ρ a(y) = r(y) ρ`, then
`(ρ ⊗ 1) (∑ a(yᵢ) ⊗ l(y'ᵢ)) = (∑ r(yᵢ) ⊗ l(y'ᵢ)) (ρ ⊗ 1)`. -/
theorem balanceWith_intertwine_left {L₂ : Type} [Fintype L₂] [DecidableEq L₂]
    (a : (F.Tup sort → ℂ) → Matrix S S ℂ) (r : (F.Tup sort → ℂ) → Matrix L₁ L₁ ℂ)
    (l : (F.Tup sort → ℂ) → Matrix L₂ L₂ ℂ) (ρ : Matrix L₁ S ℂ)
    (h : ∀ g, ρ * a (Pi.single g 1) = r (Pi.single g 1) * ρ) :
    (ρ ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * balanceWith sort a l = balanceWith sort r l * (ρ ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h]

/-- **The concatenation of two strings with lists adjoined is the general concatenation** of `𝒩 ⊗ S` and
`𝒩 ⊗ S'`, read on `𝒩 ⊗ S S'`. -/
theorem strConcat_eq_concatGen {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {q : ℕ}
    (K : KindCharts R F q) (S S' : List Bool) :
    strConcat K sort S S' =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ coordRelabel (strAppendEquiv (q := q) S S')) *
        concatGen sort (K.strCarrier S) (Y := strType q S') := by
  ext ⟨g, t⟩ ⟨⟨g₁, s₁⟩, ⟨g₂, s₂⟩⟩
  simp only [strConcatTo, concatGen, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, coordRelabel_apply, Fintype.sum_prod_type, Equiv.cast_refl, Equiv.refl_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one,
    mul_zero, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split_ifs with h <;> simp [h]

/-- **`ε^* ε` is the product over `𝒩`**, for lists of any positive number of entries. -/
theorem strConcat_adjoint_mul_succ {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {q : ℕ}
    (K : KindCharts R F q) {N : ℕ} (sort : Fin (N + 1) → Bool) (S S' : List Bool) :
    (strConcat K sort S S')ᴴ * strConcat K sort S S' =
      balanceWith sort (adjRight F sort (K.strCarrier S)) (adjLeft (Y := strType q S') F sort) := by
  have hc : (coordRelabel (strAppendEquiv (q := q) S S'))ᴴ * coordRelabel (strAppendEquiv (q := q) S S') = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coordRelabel_apply, apply_ite star, star_one,
      star_zero, mul_ite, mul_one, mul_zero, Matrix.one_apply]
    rw [← (strAppendEquiv (q := q) S S').symm.sum_comp]
    simp [Equiv.apply_symm_apply, eq_comm]
  rw [strConcat_eq_concatGen, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (_ ⊗ₖ _),
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, hc,
    Matrix.one_kronecker_one, Matrix.one_mul]
  cases N with
  | zero => exact concatGen_adjoint_mul_one sort (K.strCarrier S)
  | succ n => exact concatGen_adjoint_mul sort (K.strCarrier S)

end General

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

section Shores

variable {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The passages of a lift, read through a realisation, are realisable** (Lemma 15.46): for every string `T`,
`ν⁻¹ ε_{T,T_X} (1 ⊗ ρ) R_{X,T} (ρ^* ⊗ 1) ε_{T_X,T}^*` is realisable. -/
def PassagesRealised {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) : Prop :=
  ∀ T : List Bool, (shoreKindCharts M).Realisable sort (realPow n ++ T) (T ++ realPow n)
    (((ν : ℂ)⁻¹) • (strConcat (shoreKindCharts M) sort T (realPow n) *
      (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T *
        (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
      (strConcat (shoreKindCharts M) sort (realPow n) T)ᴴ))

/-- **The passage `c_{X,Y}` read through the two realisations**:
`(ν_Y ν_X)⁻¹ ε_{T_Y,T_X} (ρ_Y ⊗ ρ_X) c_{X,Y} (ρ_X ⊗ ρ_Y)^* ε_{T_X,T_Y}^*`. -/
def liftCrossRealised {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (n₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow n₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ) :
    Matrix (G × strType q (realPow n ++ realPow n₁)) (G × strType q (realPow n₁ ++ realPow n)) ℂ :=
  (((ν * ν₁ : ℝ) : ℂ)⁻¹) • (strConcat (shoreKindCharts M) sort (realPow n) (realPow n₁) * (ρ ⊗ₖ ρ₁) *
    liftCross Y₁ Y₂ n ρ ν * (ρ₁ ⊗ₖ ρ)ᴴ * (strConcat (shoreKindCharts M) sort (realPow n₁) (realPow n))ᴴ)

end Shores

section ShoresTwo

variable {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **`c_{X,Y}` read through the realisations** is the passage of the first lift through `T_Y`, read through
`ρ_X`, between the range projections `E = ν_Y⁻¹ ρ_Y ρ_Y^*` on the two sides:
`(ε (E ⊗ 1) ε^*) (ν_X⁻¹ ε (1 ⊗ ρ_X) R_{X,T_Y} (ρ_X^* ⊗ 1) ε'^*) (ε' (1 ⊗ E) ε'^*)`. -/
theorem liftCrossRealised_eq {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo]
    [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (n₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow n₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ)
    (h₂ : IsRealisation Y₂ n ρ ν) (h₁ : IsRealisation Y₁ n₁ ρ₁ ν₁) :
    liftCrossRealised Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁ =
      (strConcat (shoreKindCharts M) sort (realPow n) (realPow n₁) *
          ((((ν : ℂ)⁻¹) • (ρ * ρᴴ)) ⊗ₖ (1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ)) *
          (strConcat (shoreKindCharts M) sort (realPow n) (realPow n₁))ᴴ) *
        (((ν₁ : ℂ)⁻¹) • (strConcat (shoreKindCharts M) sort (realPow n) (realPow n₁) *
          (((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ ρ₁) * Y₁.R (realPow n) *
            (ρ₁ᴴ ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ))) *
          (strConcat (shoreKindCharts M) sort (realPow n₁) (realPow n))ᴴ)) *
        (strConcat (shoreKindCharts M) sort (realPow n₁) (realPow n) *
          ((1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ) ⊗ₖ (((ν : ℂ)⁻¹) • (ρ * ρᴴ))) *
          (strConcat (shoreKindCharts M) sort (realPow n₁) (realPow n))ᴴ) := by
  set ε := strConcat (shoreKindCharts M) sort (realPow n) (realPow n₁) with hε
  set ε' := strConcat (shoreKindCharts M) sort (realPow n₁) (realPow n) with hε'
  set R := Y₁.R (realPow n) with hR
  set E : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ := ((ν : ℂ)⁻¹) • (ρ * ρᴴ) with hE
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h₂.1)
  have hρρ : ρ * ρᴴ = (ν : ℂ) • E := by rw [hE, smul_smul, mul_inv_cancel₀ hν, one_smul]
  obtain ⟨hRR, hRR', -, -, -⟩ := Y₁.isPass (realPow n)
  have hBidem := balanceWith_idem (sort := sort) Y₁.Λ.bim.isRightActionOf
    (isLeftActionOf_adjLeft (Y := strType q (realPow n)) (F := shoreFamily M) (sort := sort))
  have hRB : R * balanceWith sort Y₁.Λ.bim.r (adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort) = R :=
    mul_balance_of_gram R _ hRR hBidem
  -- `ε^* ε (1 ⊗ ρ₁) R = (1 ⊗ ρ₁) R`
  have f1 : εᴴ * ε * (((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ ρ₁) * R) =
      ((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ ρ₁) * R := by
    rw [hε, strConcat_adjoint_mul_succ, ← Matrix.mul_assoc,
      ← balanceWith_intertwine_right _ _ Y₁.Λ.bim.l ρ₁ (fun g => (h₁.2.2.1 _).1), Matrix.mul_assoc, ← hRR',
      Matrix.mul_assoc R, hRR, hRB]
  -- `R (ρ₁^* ⊗ 1) ε'^* ε' = R (ρ₁^* ⊗ 1)`
  have f2 : R * ((ρ₁ᴴ ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) * (ε'ᴴ * ε')) =
      R * (ρ₁ᴴ ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) := by
    rw [hε', strConcat_adjoint_mul_succ,
      balanceWith_intertwine_left _ Y₁.Λ.bim.r _ ρ₁ᴴ (fun g => (realisation_comm h₁ _).2.2.2), ← Matrix.mul_assoc,
      hRB]
  set Q := ((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ ρ₁) * R *
    (ρ₁ᴴ ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) with hQ
  have fQ : εᴴ * ε * Q * (ε'ᴴ * ε') = Q := by
    have e : εᴴ * ε * Q * (ε'ᴴ * ε') = (εᴴ * ε * (((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ ρ₁) * R)) *
        ((ρ₁ᴴ ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) * (ε'ᴴ * ε')) := by
      simp only [hQ, Matrix.mul_assoc]
    rw [e, f1, Matrix.mul_assoc, f2, hQ, Matrix.mul_assoc]
  -- the right side is `ν₁⁻¹ ε (E ⊗ 1) Q (1 ⊗ E) ε'^*`
  have rhs : (ε * (E ⊗ₖ (1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ)) * εᴴ) *
        (((ν₁ : ℂ)⁻¹) • (ε * Q * ε'ᴴ)) *
        (ε' * ((1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ) ⊗ₖ E) * ε'ᴴ) =
      ((ν₁ : ℂ)⁻¹) • (ε * (E ⊗ₖ (1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ)) * Q *
        ((1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ) ⊗ₖ E) * ε'ᴴ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc ε * (E ⊗ₖ (1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ)) * εᴴ * (ε * Q * ε'ᴴ) *
          (ε' * ((1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ) ⊗ₖ E) * ε'ᴴ)
        = ε * (E ⊗ₖ (1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ)) * (εᴴ * ε * Q * (ε'ᴴ * ε')) *
          ((1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ) ⊗ₖ E) * ε'ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [fQ]
  rw [rhs]
  -- the left side
  have k1 : (ρ ⊗ₖ ρ₁) * (ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) =
      (((ν : ℂ) • E) ⊗ₖ (1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ)) *
        ((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ ρ₁) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hρρ, Matrix.mul_one]
  have k2 : ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) * (ρ₁ ⊗ₖ ρ)ᴴ =
      (ρ₁ᴴ ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) *
        ((1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ) ⊗ₖ ((ν : ℂ) • E)) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, hρρ, Matrix.one_mul]
  have hν₁ : (ν₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h₁.1)
  unfold liftCrossRealised liftCross
  calc (((ν * ν₁ : ℝ) : ℂ)⁻¹) • (ε * (ρ ⊗ₖ ρ₁) *
        (((ν : ℂ)⁻¹) • ((ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * R * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ))) *
        (ρ₁ ⊗ₖ ρ)ᴴ * ε'ᴴ)
      = ((((ν * ν₁ : ℝ) : ℂ)⁻¹) * (ν : ℂ)⁻¹) • (ε * ((ρ ⊗ₖ ρ₁) * (ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ))) * R *
        (((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) * (ρ₁ ⊗ₖ ρ)ᴴ) * ε'ᴴ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
        simp only [Matrix.mul_assoc]
    _ = ((((ν * ν₁ : ℝ) : ℂ)⁻¹) * (ν : ℂ)⁻¹ * (ν : ℂ) * (ν : ℂ)) •
        (ε * (E ⊗ₖ (1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ)) * Q *
          ((1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ) ⊗ₖ E) * ε'ᴴ) := by
        rw [k1, k2, Matrix.smul_kronecker, Matrix.kronecker_smul]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ, Matrix.mul_assoc]
        ring_nf
    _ = _ := by
        congr 1
        push_cast
        field_simp

end ShoresTwo

section Charged

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (N : ℕ)

local notation "G" => CodeFamily.Tup (shoreFamily M) (listR (N + 1))
local notation "K" => shoreKindCharts M

include xfer roots conj keep in
/-- **The concatenation of two strings with lists adjoined is realisable**, at the charts of the shores. -/
theorem strConcat_realisable (positive : 0 < q) (T T' : List Bool) :
    ((((K).listChart (listR (N + 1))).tensor ((K).legString T)).tensor
        (((K).listChart (listR (N + 1))).tensor ((K).legString T'))).Realisable
      (((K).listChart (listR (N + 1))).tensor ((K).legString (T ++ T'))) (strConcat (K) (listR (N + 1)) T T') := by
  have h1 := listConcat_realisable M xfer roots conj keep positive N ((K).strCarrier T) ((K).legString T)
    ((K).legString T') (legString_wire (M := M) C positive T) (legString_wire (M := M) C positive T')
    (strCarrier_pass_mem_side M xfer C positive true T)
  have h2 := (listChart_wire (M := M) xfer positive (listR (N + 1))).tensor
    (legString_join_realisable M positive T T')
  refine (h1.comp h2).of_eq ?_
  rw [strConcat_eq_concatGen, Corner.listConcat_eq_concatGen]

include xfer roots conj keep in
/-- **A realisable map on the second string, inside the concatenation**: `ε (1 ⊗ f) ε^*` is realisable. -/
theorem concat_one_realisable (positive : 0 < q) (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T') ℂ)
    (hf : (K).Realisable (listR (N + 1)) T' T' f) :
    (K).Realisable (listR (N + 1)) (T ++ T') (T ++ T')
      (strConcat (K) (listR (N + 1)) T T' * ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ f) *
        (strConcat (K) (listR (N + 1)) T T')ᴴ) := by
  have hε := strConcat_realisable M xfer roots conj keep N positive T T'
  have hεa := hε.adjoint C conj keep
  have hm := (Realisable.tensor_one (listChart_wire (M := M) xfer positive (listR (N + 1)))
    (legString_wire (M := M) C positive T)).tensor hf
  exact ((hεa.comp hm).comp hε).of_eq (by simp only [Matrix.mul_assoc])

include xfer roots conj keep in
/-- **A realisable map on the first string, inside the concatenation**: `ε (f ⊗ 1) ε^*` is realisable. -/
theorem concat_realisable_one (positive : 0 < q) (T T' : List Bool) (f : Matrix (G × strType q T) (G × strType q T) ℂ)
    (hf : (K).Realisable (listR (N + 1)) T T f) :
    (K).Realisable (listR (N + 1)) (T ++ T') (T ++ T')
      (strConcat (K) (listR (N + 1)) T T' * (f ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)) *
        (strConcat (K) (listR (N + 1)) T T')ᴴ) := by
  have hε := strConcat_realisable M xfer roots conj keep N positive T T'
  have hεa := hε.adjoint C conj keep
  have hm := hf.tensor (Realisable.tensor_one (listChart_wire (M := M) xfer positive (listR (N + 1)))
    (legString_wire (M := M) C positive T'))
  exact ((hεa.comp hm).comp hε).of_eq (by simp only [Matrix.mul_assoc])

variable {d : FineCodeData M.X S.charts.right S.charts.left} {pc : CodeFamily.Tup (shoreFamily M) (listR (N + 1)) → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) (listR (N + 1)) (shoreFineWires M d) pc (padded T)}

include xfer roots conj keep in
/-- **Lemma 15.47, realisability: `c_{X,Y}` is realisable**: read through the realisations of the two lifts,
the passage of one lift of grade zero through another is realisable, when the passages of the first lift
read through its realisation are. -/
theorem liftCross_realisable (positive : 0 < q) {pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
    [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := listR (N + 1)) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := listR (N + 1)) (pc := pc') Yo cY)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (n₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow n₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ)
    (h₂ : IsRealisation Y₂ n ρ ν) (h₁ : IsRealisation Y₁ n₁ ρ₁ ν₁) (hp : PassagesRealised Y₁ n₁ ρ₁ ν₁) :
    (K).Realisable (listR (N + 1)) (realPow n₁ ++ realPow n) (realPow n ++ realPow n₁)
      (liftCrossRealised Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁) := by
  rw [liftCrossRealised_eq Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁ h₂ h₁]
  have hX1 := concat_realisable_one M xfer roots conj keep N positive (realPow n) (realPow n₁) _ h₂.2.2.2
  have hX2 := hp (realPow n)
  have hX3 := concat_one_realisable M xfer roots conj keep N positive (realPow n₁) (realPow n) _ h₂.2.2.2
  exact ((hX3.comp hX2).comp hX1).of_eq (by simp only [Matrix.mul_assoc])

/-- **Lemma 15.47, realisability, as printed**: at the charts of the shores, for objects `X`, `Y` of grade
zero lifted at `c` and at `c'` with realisations `ρ_X` (whose passages, read through it, are realisable)
and `ρ_Y`, the passage `c_{X,Y}` read through the two realisations is realisable. -/
def liftCross_realisable_statement {pc' : G → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (K) (listR (N + 1)) (shoreFineWires M d) pc' (padded T)}
    {X : GradeZeroRange M d (listR (N + 1)) pc FP} {X' : GradeZeroRange M d (listR (N + 1)) pc' FP'}
    (Y₁ : Lifted X) (Y₂ : Lifted X') (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (n₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow n₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ) : Prop :=
  ∀ {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder},
    FineToLocal D period M.X hl hr →
    (∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n) →
    ∀ (conj : D.presentation.field.K →+* D.presentation.field.K),
    (∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) →
    0 < q →
    IsUnitRealisation Y₂ (X'.inclᴴ *ᵥ fun _ => 1) n ρ ν → IsRealisation Y₁ n₁ ρ₁ ν₁ →
    PassagesRealised Y₁ n₁ ρ₁ ν₁ →
    (K).Realisable (listR (N + 1)) (realPow n₁ ++ realPow n) (realPow n ++ realPow n₁)
      (liftCrossRealised Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁)

/-- **Lemma 15.47, realisability**, proved. -/
theorem liftCross_realisable_holds {pc' : G → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (K) (listR (N + 1)) (shoreFineWires M d) pc' (padded T)}
    {X : GradeZeroRange M d (listR (N + 1)) pc FP} {X' : GradeZeroRange M d (listR (N + 1)) pc' FP'}
    (Y₁ : Lifted X) (Y₂ : Lifted X') (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (n₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow n₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ) :
    liftCross_realisable_statement M N Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁ :=
  fun xfer roots conj keep positive h₂ h₁ hp =>
    liftCross_realisable M xfer roots conj keep N positive Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁ h₂.1 h₁ hp

/-- **A string of fine classes as a wire read on the boundary** of the local palette, in its chart. -/
def stringWC (L : List FineLetter) : WordChart (FramedCyclicPresentation.localPalette D period) (stringWire d L) where
  k := stringLen L
  side := stringWord d L
  current := 0
  chart := stringChart d L
  iso := stringChart_isometry d L

/-- **The readouts are realisable**: `J_W` is realisable from `H ⊗ W ⊗ M` to `𝒩 ⊗ (Vᵛ V Vᵛ V)^N`. -/
def ReadoutRealisable (J : Readout M d (listR (N + 1))) : Prop :=
  ∀ L : List FineLetter,
    ((((K).listChart (listR (N + 1))).tensor ((K).legString [false])).tensor
        ((stringWC M (d := d) L).tensor (((K).listChart (listR (N + 1))).tensor ((K).legString [true])))).Realisable
      (((K).listChart (listR (N + 1))).tensor ((K).legString (realPow (wordLen L)))) (J L)

end Charged

end SymPlGH.Paper.Section15Steps
