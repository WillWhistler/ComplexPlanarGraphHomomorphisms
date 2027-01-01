module

public import SymPlGH.Paper.Section15StepsLiftsPassingRealisable
public import SymPlGH.Paper.Section15StepsLiftsCrossLawsGen
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, group D8: `c_{X,Y}` read through the realisations, for charts with either leg (Lemmas 15.46, 15.47)

For charts `K` over the coarse label wires of the shores (the charts of the shore and those with the legs
exchanged, Lemma 15.17(a)):

* `PassagesRealisedGen`: the passages `R_{X,T}` of a lift, read through a realisation `ρ_X`, are realisable.
* `liftCrossRealisedGen`: `c_{X,Y}` read through the two realisations.
* `liftCrossRealised_eqGen`: it is the passage of the first lift through `T_Y`, read through `ρ_X`, between
  the range projections of `ρ_Y` on the two sides.
* `liftCross_realisableGen` (Lemma 15.47): `c_{X,Y}` is realisable, when the legs obey the laws at the place.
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

section Shores

variable {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The passages of a lift, read through a realisation, are realisable** (Lemma 15.46): for every string `T`,
`ν⁻¹ ε_{T,T_X} (1 ⊗ ρ) R_{X,T} (ρ^* ⊗ 1) ε_{T_X,T}^*` is realisable. -/
def PassagesRealisedGen {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) : Prop :=
  ∀ T : List Bool, K.Realisable sort (realPow n ++ T) (T ++ realPow n)
    (((ν : ℂ)⁻¹) • (strConcat K sort T (realPow n) *
      (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ρ) * Y.R T *
        (ρᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
      (strConcat K sort (realPow n) T)ᴴ))

/-- **The passage `c_{X,Y}` read through the two realisations**:
`(ν_Y ν_X)⁻¹ ε_{T_Y,T_X} (ρ_Y ⊗ ρ_X) c_{X,Y} (ρ_X ⊗ ρ_Y)^* ε_{T_X,T_Y}^*`. -/
def liftCrossRealisedGen {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (Y₂ : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc') Yo cY)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (n₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow n₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ) :
    Matrix (G × strType q (realPow n ++ realPow n₁)) (G × strType q (realPow n₁ ++ realPow n)) ℂ :=
  (((ν * ν₁ : ℝ) : ℂ)⁻¹) • (strConcat K sort (realPow n) (realPow n₁) * (ρ ⊗ₖ ρ₁) *
    liftCrossGen (K := K) Y₁ Y₂ n ρ ν * (ρ₁ ⊗ₖ ρ)ᴴ * (strConcat K sort (realPow n₁) (realPow n))ᴴ)

end Shores

section ShoresTwo

variable {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin (N + 1) → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **`c_{X,Y}` read through the realisations** is the passage of the first lift through `T_Y`, read through
`ρ_X`, between the range projections `E = ν_Y⁻¹ ρ_Y ρ_Y^*` on the two sides:
`(ε (E ⊗ 1) ε^*) (ν_X⁻¹ ε (1 ⊗ ρ_X) R_{X,T_Y} (ρ_X^* ⊗ 1) ε'^*) (ε' (1 ⊗ E) ε'^*)`. -/
theorem liftCrossRealised_eqGen {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo]
    [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (Y₂ : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc') Yo cY)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (n₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow n₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ)
    (h₂ : IsRealisationGen (K := K) Y₂ n ρ ν) (h₁ : IsRealisationGen (K := K) Y₁ n₁ ρ₁ ν₁) :
    liftCrossRealisedGen (K := K) Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁ =
      (strConcat K sort (realPow n) (realPow n₁) *
          ((((ν : ℂ)⁻¹) • (ρ * ρᴴ)) ⊗ₖ (1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ)) *
          (strConcat K sort (realPow n) (realPow n₁))ᴴ) *
        (((ν₁ : ℂ)⁻¹) • (strConcat K sort (realPow n) (realPow n₁) *
          (((1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ) ⊗ₖ ρ₁) * Y₁.R (realPow n) *
            (ρ₁ᴴ ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ))) *
          (strConcat K sort (realPow n₁) (realPow n))ᴴ)) *
        (strConcat K sort (realPow n₁) (realPow n) *
          ((1 : Matrix (G × strType q (realPow n₁)) (G × strType q (realPow n₁)) ℂ) ⊗ₖ (((ν : ℂ)⁻¹) • (ρ * ρᴴ))) *
          (strConcat K sort (realPow n₁) (realPow n))ᴴ) := by
  set ε := strConcat K sort (realPow n) (realPow n₁) with hε
  set ε' := strConcat K sort (realPow n₁) (realPow n) with hε'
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
      balanceWith_intertwine_left _ Y₁.Λ.bim.r _ ρ₁ᴴ (fun g => (realisation_commGen h₁ _).2.2.2), ← Matrix.mul_assoc,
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
  unfold liftCrossRealisedGen liftCrossGen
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

/-- **Lemma 15.47, realisability: `c_{X,Y}` is realisable**: read through the realisations of the two lifts,
the passage of one lift of grade zero through another is realisable, for charts `K` whose legs obey the laws at the place, when the passages of the first lift
read through its realisation are. -/
theorem liftCross_realisableGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) {pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
    [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc') Yo cY)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ)
    (n₁ : ℕ) (ρ₁ : Matrix (G × strType q (realPow n₁)) Y₁.Λ.L ℂ) (ν₁ : ℝ)
    (h₂ : IsRealisationGen (K := K) Y₂ n ρ ν) (h₁ : IsRealisationGen (K := K) Y₁ n₁ ρ₁ ν₁) (hp : PassagesRealisedGen (K := K) Y₁ n₁ ρ₁ ν₁) :
    K.Realisable sort (realPow n₁ ++ realPow n) (realPow n ++ realPow n₁)
      (liftCrossRealisedGen (K := K) Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁) := by
  rw [liftCrossRealised_eqGen Y₁ Y₂ n ρ ν n₁ ρ₁ ν₁ h₂ h₁]
  have hX1 := L.concat_realisable_one (realPow n) (realPow n₁) _ h₂.2.2.2
  have hX2 := hp (realPow n)
  have hX3 := L.concat_one_realisable (realPow n₁) (realPow n) _ h₂.2.2.2
  exact ((hX3.comp hX2).comp hX1).of_eq (by simp only [Matrix.mul_assoc])

end ShoresTwo

end SymPlGH.Paper.Section15Steps
