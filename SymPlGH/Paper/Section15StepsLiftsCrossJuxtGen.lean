module

public import SymPlGH.Paper.Section15StepsLiftsCrossJuxt
public import SymPlGH.Paper.Section15StepsLiftsRealisationJuxtGen
public import SymPlGH.Paper.Section15StepsLiftsCrossLawsGen

/-!
# Section 15.11, Lemma 15.48 ((10d)): the passage through a juxtaposition, letter by letter

For a lift `Y^♮` with (L1) and the lift of a juxtaposition `W₁ W₂`, identified with `W₁^♮ ⊗_𝒩 W₂^♮` by `U`, with
the realisation `ρ = ε (ρ₁ ⊗ ρ₂) U` and `ν = ν₁ ν₂`, the passage of `Y^♮` through the realised `W₁ W₂` is made of
the passages through the two factors: `c_{Y,W₁W₂} = (U^* ⊗ 1)(1 ⊗ c_{Y,W₂})(c_{Y,W₁} ⊗ 1)(1 ⊗ U)`.

* `facPass u₁ u₂`: `(1 ⊗ u₂)(u₁ ⊗ 1) : Y ⊗ P₁ ⊗ P₂ → P₁ ⊗ Y ⊗ P₂ → P₁ ⊗ P₂ ⊗ Y`.
* `compress_regroup`: the passages through two strings one after the other, compressed by `ρ₁ ⊗ ρ₂`.
* `liftCross_appendGen`: the statement above.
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

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- The passage of a lift is fixed by its product over `𝒩` on the source. -/
theorem liftR_mul_balanceGen {Yo : Type} [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ} (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc') Yo cY) (T : List Bool) :
    Y.R T * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) = Y.R T :=
  mul_balance_of_gram _ _ (Y.isPass T).1
    (balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort)))

set_option maxHeartbeats 1600000 in
/-- **The core of the passage through a juxtaposition**: with (L1) for `Y`, the compression of `R_{Y, T₁ T₂}` by
`ε (ρ₁ ⊗ ρ₂) U` is `(U^* ⊗ 1)(1 ⊗ u₂)(u₁ ⊗ 1)(1 ⊗ U)`, `u_i` the compressions of `R_{Y,T_i}` by `ρ_i`. -/
theorem compress_append_coreGen {Yo Xo₁ Xo₂ Xo₁₂ : Type} [Fintype Yo] [DecidableEq Yo] [Fintype Xo₁]
    [DecidableEq Xo₁] [Fintype Xo₂] [DecidableEq Xo₂] [Fintype Xo₁₂] [DecidableEq Xo₁₂]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    {cX₁ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁) (Xo₁ × (G × strType q (padded T))) ℂ}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₂) (Xo₂ × (G × strType q (padded T))) ℂ}
    {cX₁₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁₂) (Xo₁₂ × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc') Yo cY) (hL1 : rule_L1Gen (K := K) Y)
    (P₁ : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo₁ cX₁) (P₂ : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo₂ cX₂)
    (P₁₂ : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo₁₂ cX₁₂) (j : Matrix (Xo₁ × Xo₂) Xo₁₂ ℂ)
    (U : Matrix (P₁.Λ.L × P₂.Λ.L) P₁₂.Λ.L ℂ) (hU : IsProductLiftGen (K := K) P₁ P₂ P₁₂ j U) {T₁ T₂ : List Bool}
    (ρ₁ : Matrix (G × strType q T₁) P₁.Λ.L ℂ) (ρ₂ : Matrix (G × strType q T₂) P₂.Λ.L ℂ)
    (hρ₁ : ∀ η, ρ₁ * P₁.Λ.bim.l η = adjLeft (shoreFamily M) sort η * ρ₁ ∧
      ρ₁ * P₁.Λ.bim.r η = adjRight (shoreFamily M) sort (K.strCarrier T₁) η * ρ₁)
    (hρ₂ : ∀ η, ρ₂ * P₂.Λ.bim.l η = adjLeft (shoreFamily M) sort η * ρ₂ ∧
      ρ₂ * P₂.Λ.bim.r η = adjRight (shoreFamily M) sort (K.strCarrier T₂) η * ρ₂) :
    ((strConcat K sort T₁ T₂ * ((ρ₁ ⊗ₖ ρ₂) * U))ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        Y.R (T₁ ++ T₂) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (strConcat K sort T₁ T₂ * ((ρ₁ ⊗ₖ ρ₂) * U))) =
      (Uᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        facPass ((ρ₁ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T₁ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁))
          ((ρ₂ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T₂ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₂)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) := by
  obtain ⟨hUU, hUb, hUl, -, -, -, -⟩ := hU
  set Cc := strConcat K sort T₁ T₂ with hCc
  set X := (ρ₁ ⊗ₖ ρ₂) * U with hX
  set Bp := balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier T₁))
    (adjLeft (Y := strType q T₂) (shoreFamily M) sort) with hBp
  set B₁ := balanceWith sort Y.Λ.bim.r
    (fun η => adjLeft (Y := strType q T₁) (shoreFamily M) sort η ⊗ₖ
      (1 : Matrix (G × strType q T₂) (G × strType q T₂) ℂ)) with hB₁
  -- the product over `𝒩` of the two strings fixes `X`
  have hBX : Bp * X = X := by
    have k : Bp * (ρ₁ ⊗ₖ ρ₂) = (ρ₁ ⊗ₖ ρ₂) * balanceWith sort P₁.Λ.bim.r P₂.Λ.bim.l := by
      simp only [hBp, balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_kronecker_mul, (hρ₁ _).2, (hρ₂ _).1]
    rw [hX, ← Matrix.mul_assoc, k, Matrix.mul_assoc, ← hUb, Matrix.mul_assoc, hUU, Matrix.mul_one]
  -- `X` carries the left action of the product to that on the first string
  have hXl : ∀ g, X * P₁₂.Λ.bim.l (Pi.single g 1) =
      (adjLeft (Y := strType q T₁) (shoreFamily M) sort (Pi.single g 1) ⊗ₖ
        (1 : Matrix (G × strType q T₂) (G × strType q T₂) ℂ)) * X := by
    intro g
    rw [hX, Matrix.mul_assoc, hUl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, (hρ₁ _).1, Matrix.mul_one, Matrix.one_mul]
  -- the domain of (L1)
  have hdom : liftDomGen (K := K) Y T₁ T₂ = B₁ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Bp) := by
    unfold liftDomGen
    rw [balanceWith_kron_one_assoc]
  -- the product over `𝒩` of `Y^♮` and the joined string, through the concatenation
  have hA : balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (T₁ ++ T₂)) (shoreFamily M) sort) *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Cc) = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Cc) * B₁ :=
    (balanceWith_intertwine_right Y.Λ.bim.r _ _ Cc fun g => strConcat_adjLeft T₁ T₂ _).symm
  have h5 : Y.R (T₁ ++ T₂) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Cc * X)) =
      Y.R (T₁ ++ T₂) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Cc) * liftDomGen (K := K) Y T₁ T₂ *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ X) := by
    rw [hdom]
    calc Y.R (T₁ ++ T₂) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Cc * X))
        = Y.R (T₁ ++ T₂) * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (T₁ ++ T₂)) (shoreFamily M) sort) *
            ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Cc) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Bp * X)) := by
          rw [liftR_mul_balanceGen, hBX, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = _ := by
          rw [Matrix.mul_assoc _ _ ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Cc), hA, ← Matrix.one_mul (1 : Matrix Y.Λ.L Y.Λ.L ℂ),
            Matrix.mul_kronecker_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  set Ca := (Cc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
    (Equiv.prodAssoc (G × strType q T₁) (G × strType q T₂) Y.Λ.L).symm with hCa
  set M₂ := ((1 : Matrix (G × strType q T₁) (G × strType q T₁) ℂ) ⊗ₖ Y.R T₂).submatrix id
    (Equiv.prodAssoc (G × strType q T₁) Y.Λ.L (G × strType q T₂)) with hM₂
  set M₁ := (Y.R T₁ ⊗ₖ (1 : Matrix (G × strType q T₂) (G × strType q T₂) ℂ)).submatrix id
    (Equiv.prodAssoc Y.Λ.L (G × strType q T₁) (G × strType q T₂)).symm with hM₁
  have h6 : Y.R (T₁ ++ T₂) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Cc) * liftDomGen (K := K) Y T₁ T₂ = Ca * M₂ * M₁ * liftDomGen (K := K) Y T₁ T₂ :=
    (hL1 T₁ T₂).symm
  have h7 : liftDomGen (K := K) Y T₁ T₂ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ X) =
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ X) * balanceWith sort Y.Λ.bim.r P₁₂.Λ.bim.l := by
    rw [hdom, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hBX]
    rw [hB₁]
    exact (balanceWith_intertwine_right Y.Λ.bim.r
      (fun η => adjLeft (Y := strType q T₁) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (G × strType q T₂) (G × strType q T₂) ℂ)) P₁₂.Λ.bim.l X hXl).symm
  have hgram : Ccᴴ * Cc = Bp := strConcat_adjoint_mul_succ K sort T₁ T₂
  have h8 : ((Cc * X)ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Ca =
      (Xᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
        (Equiv.prodAssoc (G × strType q T₁) (G × strType q T₂) Y.Λ.L).symm := by
    have hXB : Xᴴ * (Ccᴴ * Cc) = Xᴴ := by
      have k0 : (Ccᴴ * Cc) * X = X := by rw [hgram, hBX]
      have k := congrArg conjTranspose k0
      rw [Matrix.conjTranspose_mul (Ccᴴ * Cc) X, Matrix.conjTranspose_mul Ccᴴ Cc,
        conjTranspose_conjTranspose] at k
      exact k
    rw [hCa, kron_one_mul_submatrix, conjTranspose_mul, Matrix.mul_assoc, hXB]
  have h9 : (Xᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
        (Equiv.prodAssoc (G × strType q T₁) (G × strType q T₂) Y.Λ.L).symm =
      (Uᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (((ρ₁ ⊗ₖ ρ₂)ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
        (Equiv.prodAssoc (G × strType q T₁) (G × strType q T₂) Y.Λ.L).symm) := by
    rw [kron_one_mul_submatrix, hX, conjTranspose_mul]
  have h10 : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) * balanceWith sort Y.Λ.bim.r P₁₂.Λ.bim.l =
      balanceWith sort Y.Λ.bim.r (fun η => P₁.Λ.bim.l η ⊗ₖ (1 : Matrix P₂.Λ.L P₂.Λ.L ℂ)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) :=
    balanceWith_intertwine_right Y.Λ.bim.r _ _ U fun g => hUl _
  have hu₁ : ((ρ₁ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T₁ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁)) *
      balanceWith sort Y.Λ.bim.r P₁.Λ.bim.l =
      (ρ₁ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T₁ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁) := by
    rw [Matrix.mul_assoc _ ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁),
      balanceWith_intertwine_right Y.Λ.bim.r _ _ ρ₁ fun g => (hρ₁ _).1, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (Y.R T₁), liftR_mul_balanceGen (K := K)]
  have h11 : facPass ((ρ₁ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T₁ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁))
        ((ρ₂ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T₂ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₂)) *
      balanceWith sort Y.Λ.bim.r (fun η => P₁.Λ.bim.l η ⊗ₖ (1 : Matrix P₂.Λ.L P₂.Λ.L ℂ)) =
      facPass ((ρ₁ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T₁ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁))
        ((ρ₂ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T₂ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₂)) := by
    unfold facPass
    rw [← balanceWith_kron_one_assoc, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu₁]
  have hreg := compress_regroup (Y.R T₁) (Y.R T₂) ρ₁ ρ₂
  calc ((Cc * X)ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R (T₁ ++ T₂) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Cc * X))
      = ((Cc * X)ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Ca * M₂ * M₁ * (liftDomGen (K := K) Y T₁ T₂ *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ X))) := by
        rw [Matrix.mul_assoc _ (Y.R (T₁ ++ T₂))]
        refine congrArg (fun Z => ((Cc * X)ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Z) ?_
        exact h5.trans (by rw [h6, Matrix.mul_assoc])
    _ = (Uᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * ((((ρ₁ ⊗ₖ ρ₂)ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
          (Equiv.prodAssoc (G × strType q T₁) (G × strType q T₂) Y.Λ.L).symm) * M₂ * M₁ *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (ρ₁ ⊗ₖ ρ₂))) *
          (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) * balanceWith sort Y.Λ.bim.r P₁₂.Λ.bim.l) := by
        rw [h7, hX, ← Matrix.one_mul (1 : Matrix Y.Λ.L Y.Λ.L ℂ), Matrix.mul_kronecker_mul, Matrix.one_mul, ← hX]
        simp only [← Matrix.mul_assoc]
        rw [h8, h9]
    _ = _ := by
        rw [hreg, h10, ← Matrix.mul_assoc, Matrix.mul_assoc (Uᴴ ⊗ₖ _), h11]

/-- The core, onto any string `T = T₁ T₂`. -/
theorem compress_append_toGen {Yo Xo₁ Xo₂ Xo₁₂ : Type} [Fintype Yo] [DecidableEq Yo] [Fintype Xo₁]
    [DecidableEq Xo₁] [Fintype Xo₂] [DecidableEq Xo₂] [Fintype Xo₁₂] [DecidableEq Xo₁₂]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    {cX₁ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁) (Xo₁ × (G × strType q (padded T))) ℂ}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₂) (Xo₂ × (G × strType q (padded T))) ℂ}
    {cX₁₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁₂) (Xo₁₂ × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc') Yo cY) (hL1 : rule_L1Gen (K := K) Y)
    (P₁ : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo₁ cX₁) (P₂ : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo₂ cX₂)
    (P₁₂ : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc) Xo₁₂ cX₁₂) (j : Matrix (Xo₁ × Xo₂) Xo₁₂ ℂ)
    (U : Matrix (P₁.Λ.L × P₂.Λ.L) P₁₂.Λ.L ℂ) (hU : IsProductLiftGen (K := K) P₁ P₂ P₁₂ j U) {T₁ T₂ T : List Bool}
    (h : T₁ ++ T₂ = T) (ρ₁ : Matrix (G × strType q T₁) P₁.Λ.L ℂ) (ρ₂ : Matrix (G × strType q T₂) P₂.Λ.L ℂ)
    (hρ₁ : ∀ η, ρ₁ * P₁.Λ.bim.l η = adjLeft (shoreFamily M) sort η * ρ₁ ∧
      ρ₁ * P₁.Λ.bim.r η = adjRight (shoreFamily M) sort (K.strCarrier T₁) η * ρ₁)
    (hρ₂ : ∀ η, ρ₂ * P₂.Λ.bim.l η = adjLeft (shoreFamily M) sort η * ρ₂ ∧
      ρ₂ * P₂.Λ.bim.r η = adjRight (shoreFamily M) sort (K.strCarrier T₂) η * ρ₂) :
    ((strConcatTo K sort T₁ T₂ T h * ((ρ₁ ⊗ₖ ρ₂) * U))ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        Y.R T *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (strConcatTo K sort T₁ T₂ T h * ((ρ₁ ⊗ₖ ρ₂) * U))) =
      (Uᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        facPass ((ρ₁ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T₁ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₁))
          ((ρ₂ᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T₂ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ρ₂)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) := by
  subst h
  exact compress_append_coreGen (K := K) Y hL1 P₁ P₂ P₁₂ j U hU ρ₁ ρ₂ hρ₁ hρ₂

/-- **The passage through the realised juxtaposition is made of the passages through the two factors**:
`c_{Y,W₁W₂} = (U^* ⊗ 1)(1 ⊗ c_{Y,W₂})(c_{Y,W₁} ⊗ 1)(1 ⊗ U)`, the realisations read out of the strings. -/
theorem liftCross_appendGen (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T}
    {J : Readout M d sort} {ν : List FineLetter → ℝ} (hJ : StringReadoutGen (K := K) FPc J ν) {Yo : Type} [Fintype Yo] [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (M := M) (K := K) (sort := sort) (pc := pc') Yo cY) (hL1 : rule_L1Gen (K := K) Y) {L₁ L₂ : List FineLetter}
    (P₁ : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L₁)
    (P₂ : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) L₂)
    (P₁₂ : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) (L₁ ++ L₂))
    (U : Matrix (P₁.Λ.L × P₂.Λ.L) P₁₂.Λ.L ℂ) (hU : IsProductLiftGen (K := K) P₁ P₂ P₁₂ (stringJuxt d L₁ L₂) U) :
    liftCrossGen (K := K) Y P₁₂ (wordLen (L₁ ++ L₂)) (realOfStringGen (K := K) J P₁₂) (ν (L₁ ++ L₂)) =
      (Uᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        facPass (liftCrossGen (K := K) Y P₁ (wordLen L₁) (realOfStringGen (K := K) J P₁) (ν L₁))
          (liftCrossGen (K := K) Y P₂ (wordLen L₂) (realOfStringGen (K := K) J P₂) (ν L₂)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) := by
  have hρ₁ := ((hJ.1.1 L₁ P₁).1).2.2.1
  have hρ₂ := ((hJ.1.1 L₂ P₂).1).2.2.1
  unfold liftCrossGen
  rw [realOfString_appendGen hpc hJ P₁ P₂ P₁₂ U hU, (hJ.1.2 L₁ L₂).1, facPass_smul,
    compress_append_toGen (K := K) Y hL1 P₁ P₂ P₁₂ _ U hU _ _ _ hρ₁ hρ₂, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  push_cast
  rw [mul_inv]

end Shores

end SymPlGH.Paper.Section15Steps
