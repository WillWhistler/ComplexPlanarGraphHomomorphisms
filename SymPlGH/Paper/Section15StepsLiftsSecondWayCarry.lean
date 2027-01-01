module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayProj
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisable

/-!
# Section 15.11, Lemma 15.48 ((10d)): `Z` realised in the padded string

The realised padding `ρ⁺ = C (1 ⊗ ρ ⊗ 1)` of a realisation `ρ` of `Y^♮`, cut by the legs, is `√ν` times a partial
isometry with initial projection `Π_Z`: `(ρ⁺ (M ⊗ 1 ⊗ H))^* (ρ⁺ (M ⊗ 1 ⊗ H)) = ν Π_Z`.

* `realPad_gram`: `ρ⁺* ρ⁺ = ν (r_M ⊗_𝒩 l_Y ⊗ 1)(1 ⊗ r_Y ⊗_𝒩 l_H)`.
* `realPadLegs_gram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The Gram matrix of the realised padding**: `ρ⁺* ρ⁺ = ν (r_M ⊗_𝒩 l_Y ⊗ 1)(1 ⊗ r_Y ⊗_𝒩 l_H)`, at a place. -/
theorem realPad_gram (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y n ρ ν) :
    (realPad M sort (realPow n) ρ)ᴴ * realPad M sort (realPow n) ρ =
      (ν : ℂ) • ((balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.l ⊗ₖ
          (1 : Matrix Gh Gh ℂ)) *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ
          balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))) := by
  obtain ⟨lnum, rnum, hl, hr, -, -, -, -, -⟩ := hpc
  have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := by
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  have hgram := padConc_gram (shoreKindCharts M) sort (realPow n)
  unfold realPad
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padConc _ _ _)ᴴ, hgram]
  -- the second product over `𝒩` passes `1 ⊗ ρ ⊗ 1`
  have h1 : ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n)))
          (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      (((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ρ) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) =
      (((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ρ) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) *
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ
        balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [kron_one_kron_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← balanceWith_intertwine_left _ _ _ ρ (fun g => (hρ.2.2.1 _).2)]
  have h2 : (((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ρ) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ))ᴴ *
      (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (adjLeft (Y := strType q (realPow n)) (shoreFamily M) sort) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) *
      (((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ρ) ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) =
      (ν : ℂ) • (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.l ⊗ₖ
        (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      balanceWith_compress_right _ _ _ ρ (ν : ℂ) (fun g => by
        rw [Matrix.mul_assoc, ← (hρ.2.2.1 _).1, ← Matrix.mul_assoc, hρ.2.1, Matrix.smul_mul, Matrix.one_mul]),
      Matrix.smul_kronecker]
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.smul_mul]

/-- **The realised padding cut by the legs is `√ν` times a partial isometry with initial projection `Π_Z`.** -/
theorem realPadLegs_gram (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y n ρ ν) :
    (realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L)ᴴ * (realPad M sort (realPow n) ρ * zLegs M sort pc Y.Λ.L) =
      (ν : ℂ) • zOp M sort pc Y.Λ.bim := by
  obtain ⟨iL1, iL2, c12, c34, c13, c14, c24⟩ := zOp_legs_facts hpc Y.Λ.bim
  set L1 := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) ⊗ₖ (1 : Matrix Gh Gh ℂ) with hL1
  set B1 := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.l ⊗ₖ
    (1 : Matrix Gh Gh ℂ) with hB1
  set S2 := ((1 : Matrix Gm Gm ℂ) ⊗ₖ
    balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) with hS2
  set L2 := ((1 : Matrix Gm Gm ℂ) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc with hL2
  have hLg : zLegs M sort pc Y.Λ.L = L1 * L2 := by
    rw [hL1, hL2, zLegs]; simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hz : zOp M sort pc Y.Λ.bim = L1 * B1 * S2 * L2 := rfl
  rw [conjTranspose_mul, zLegs_herm hpc, Matrix.mul_assoc, ← Matrix.mul_assoc (realPad _ _ _ _)ᴴ,
    realPad_gram hpc Y n ρ ν hρ, hLg, hz, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc L1 * L2 * (B1 * S2 * (L1 * L2)) = L1 * (L2 * B1) * S2 * L1 * L2 := by simp only [Matrix.mul_assoc]
    _ = L1 * B1 * (L2 * S2) * L1 * L2 := by rw [← c24]; simp only [Matrix.mul_assoc]
    _ = L1 * B1 * S2 * (L2 * L1) * L2 := by rw [← c34]; simp only [Matrix.mul_assoc]
    _ = L1 * B1 * (S2 * L1) * (L2 * L2) := by rw [← c14]; simp only [Matrix.mul_assoc]
    _ = L1 * (B1 * L1) * S2 * L2 := by rw [iL2, ← c13]; simp only [Matrix.mul_assoc]
    _ = L1 * B1 * S2 * L2 := by rw [← c12, ← Matrix.mul_assoc L1 L1, iL1]

end SymPlGH.Paper.Section15Steps
