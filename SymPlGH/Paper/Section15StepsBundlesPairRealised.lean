module

public import SymPlGH.Paper.Section15StepsBundlesPairCross
public import SymPlGH.Paper.Section15StepsBundlesPairTriple
public import SymPlGH.Paper.Section15StepsBundlesWireLemma
public import SymPlGH.Paper.Section15StepsBundlesLongerJoinRealisation
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRealisable
public import SymPlGH.Paper.Section15StepsLiftsStringReadoutProducts

/-!
# Section 15.11, Lemma 15.57: the passage of one bundle through another is realisable

For two bundles `X̲`, `Y̲` (`BundleData` `B`, `B'`) with their realisations `ρ̲_X = a`, `ρ̲_Y = b` read out of their
strings at the place of `𝒪` (Lemma 15.46, `bundleReal`), the passage `R̲_{X,Y} = J_{Y,X}^* c_{X,Y} J_{X,Y}` read through
them, `(ν_X ν_Y)⁻¹ (b ⊗ a) R̲_{X,Y} (a ⊗ b)^*`, is a realisable map from `𝒞_L 𝒞_R T_X ⊗ 𝒞_L 𝒞_R T_Y` to
`𝒞_L 𝒞_R T_Y ⊗ 𝒞_L 𝒞_R T_X` (proof of Lemma 15.57). Over `𝒪 ⊗ 𝒪'` the passage `c_{X,Y}` read through the realisations of
the two lifts is realisable (Lemma 15.47); the realisation of the lift at the first numbers is `Γ^* (a ⊗ 1)` (Lemma
15.56), that at the second numbers is its renumbering; on the inserted units the two realisations are `E (a)` and
`W E (b)`, `E = Γ^* (1 ⊗ 𝟙)`, and the realisable range projections of `a ⊗ b` and `b ⊗ a` cut the realised passage back
to the bundles.

* `compress_realised`, `balance_kron_intertwine`, `kron_range_proj`, `pair_realised_core`: the compression, as algebra;
* `bundleRealExt`: `E_T = Γ_T^* (1 ⊗ 𝟙)`, and `bundleRealExt_realisable`;
* `Corner.bundleCross_realisable`: **Lemma 15.57, `R̲_{X,Y}` is a realisable unitary**.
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open WordChart
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Compress

variable {Ai Ao Zi Zo Li Lo Si So : Type} [Fintype Ai] [DecidableEq Ai] [Fintype Ao] [DecidableEq Ao] [Fintype Zi]
  [DecidableEq Zi] [Fintype Zo] [DecidableEq Zo] [Fintype Li] [DecidableEq Li] [Fintype Lo] [DecidableEq Lo]
  [Fintype Si] [DecidableEq Si] [Fintype So] [DecidableEq So]

/-- **The realised passage cut back by the range projections**: if `Z_i = F_i A_i` with `Z_i^* Z_i = σ`, then
`(σ⁻¹ A_o A_o^*) F_o^* (σ⁻¹ Z_o R Z_i^*) F_i (σ⁻¹ A_i A_i^*) = σ⁻¹ A_o R A_i^*`. -/
theorem compress_realised (σ : ℂ) (hσ : σ ≠ 0) (Fin : Matrix Zi Si ℂ) (Fout : Matrix Zo So ℂ) (Ain : Matrix Si Li ℂ)
    (Aout : Matrix So Lo ℂ) (Rm : Matrix Lo Li ℂ)
    (hi : (Fin * Ain)ᴴ * (Fin * Ain) = σ • 1) (ho : (Fout * Aout)ᴴ * (Fout * Aout) = σ • 1) :
    (σ⁻¹ • (Aout * Aoutᴴ)) * Foutᴴ * (σ⁻¹ • ((Fout * Aout) * Rm * (Fin * Ain)ᴴ)) * Fin * (σ⁻¹ • (Ain * Ainᴴ)) =
      σ⁻¹ • (Aout * Rm * Ainᴴ) := by
  have ho' : Aoutᴴ * Foutᴴ * (Fout * Aout) = σ • 1 := by
    rw [← conjTranspose_mul]; exact ho
  have hi' : (Fin * Ain)ᴴ * Fin * Ain = σ • 1 := by
    rw [Matrix.mul_assoc]; exact hi
  calc (σ⁻¹ • (Aout * Aoutᴴ)) * Foutᴴ * (σ⁻¹ • ((Fout * Aout) * Rm * (Fin * Ain)ᴴ)) * Fin * (σ⁻¹ • (Ain * Ainᴴ))
      = (σ⁻¹ * σ⁻¹ * σ⁻¹) • (Aout * (Aoutᴴ * Foutᴴ * (Fout * Aout)) * Rm * ((Fin * Ain)ᴴ * Fin * Ain) * Ainᴴ) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_assoc]
    _ = σ⁻¹ • (Aout * Rm * Ainᴴ) := by
        rw [ho', hi']
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
        congr 1
        field_simp

/-- **The product over the lists moves through a tensor of two intertwiners.** -/
theorem balance_kron_intertwine {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)
    (aR : (F.Tup sort → ℂ) → Matrix Si Si ℂ) (aL : (F.Tup sort → ℂ) → Matrix So So ℂ)
    (r : (F.Tup sort → ℂ) → Matrix Li Li ℂ) (l : (F.Tup sort → ℂ) → Matrix Lo Lo ℂ) (ρ₁ : Matrix Si Li ℂ)
    (ρ₂ : Matrix So Lo ℂ) (h₁ : ∀ η, ρ₁ * r η = aR η * ρ₁) (h₂ : ∀ η, ρ₂ * l η = aL η * ρ₂) :
    balanceWith sort aR aL * (ρ₁ ⊗ₖ ρ₂) = (ρ₁ ⊗ₖ ρ₂) * balanceWith sort r l := by
  simp only [balanceWith, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, h₁, h₂]

/-- The tensor of two range projections. -/
theorem kron_range_proj {Sx Sy Lx Ly : Type} [Fintype Sx] [DecidableEq Sx] [Fintype Sy] [DecidableEq Sy]
    [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly] (a : Matrix Sx Lx ℂ) (b : Matrix Sy Ly ℂ)
    (νX νY : ℝ) (c : ℂ) (hc : c = (νX : ℂ)⁻¹ * (νY : ℂ)⁻¹) :
    (((νX : ℂ)⁻¹) • (a * aᴴ)) ⊗ₖ (((νY : ℂ)⁻¹) • (b * bᴴ)) = c • ((a ⊗ₖ b) * (a ⊗ₖ b)ᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, smul_kronecker, kronecker_smul, smul_smul, hc]

end Compress

section Core

variable {Sx Sy Lx Ly Ux Uy Wx Wy Z12 Z21 : Type} [Fintype Sx] [DecidableEq Sx] [Fintype Sy] [DecidableEq Sy]
  [Fintype Lx] [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly] [Fintype Ux] [DecidableEq Ux] [Fintype Uy]
  [DecidableEq Uy] [Fintype Wx] [DecidableEq Wx] [Fintype Wy] [DecidableEq Wy] [Fintype Z12] [DecidableEq Z12]
  [Fintype Z21] [DecidableEq Z21]

/-- **The realised passage of two lifts, cut back to the two bundles** (proof of Lemma 15.57, as algebra): with
`c = K R J^*`, `J = B (I_X ⊗ I_Y)`, `K = B' (I_Y ⊗ I_X)`, the balances moving through the realisations `α`, `δ` and
absorbed by the concatenations, and `α I_X = E_X a`, `δ I_Y = E_Y b`, the realised passage cut by the range
projections of `a ⊗ b` and `b ⊗ a` is `σ⁻¹ (b ⊗ a) R (a ⊗ b)^*`. -/
theorem pair_realised_core (ε12 : Matrix Z12 (Wx × Wy) ℂ) (ε21 : Matrix Z21 (Wy × Wx) ℂ) (α : Matrix Wx Ux ℂ)
    (δ : Matrix Wy Uy ℂ) (J : Matrix (Ux × Uy) (Lx × Ly) ℂ) (K : Matrix (Uy × Ux) (Ly × Lx) ℂ)
    (Cm : Matrix (Uy × Ux) (Ux × Uy) ℂ) (Rm : Matrix (Ly × Lx) (Lx × Ly) ℂ) (bal : Matrix (Ux × Uy) (Ux × Uy) ℂ)
    (bal' : Matrix (Uy × Ux) (Uy × Ux) ℂ) (bS12 : Matrix (Wx × Wy) (Wx × Wy) ℂ) (bS21 : Matrix (Wy × Wx) (Wy × Wx) ℂ)
    (IX : Matrix Ux Lx ℂ) (IY : Matrix Uy Ly ℂ) (EX : Matrix Wx Sx ℂ) (EY : Matrix Wy Sy ℂ) (a : Matrix Sx Lx ℂ)
    (b : Matrix Sy Ly ℂ) (νX νY : ℝ) (hνX : 0 < νX) (hνY : 0 < νY)
    (hC : Cm = K * Rm * Jᴴ) (hJb : J = bal * (IX ⊗ₖ IY)) (hKb : K = bal' * (IY ⊗ₖ IX))
    (hJ : Jᴴ * J = 1) (hJJ : J * Jᴴ = bal) (hK : Kᴴ * K = 1) (hKK : K * Kᴴ = bal')
    (hb12 : bS12 * (α ⊗ₖ δ) = (α ⊗ₖ δ) * bal) (hb21 : bS21 * (δ ⊗ₖ α) = (δ ⊗ₖ α) * bal')
    (he12 : ε12ᴴ * ε12 = bS12) (he21 : ε21ᴴ * ε21 = bS21) (hc12 : ε12 * ε12ᴴ = 1) (hc21 : ε21 * ε21ᴴ = 1)
    (hgα : αᴴ * α = (νX : ℂ) • 1) (hgδ : δᴴ * δ = (νY : ℂ) • 1)
    (hαI : α * IX = EX * a) (hδI : δ * IY = EY * b) :
    ((((νY * νX : ℝ) : ℂ))⁻¹ • ((b ⊗ₖ a) * (b ⊗ₖ a)ᴴ)) * ((ε21 * (EY ⊗ₖ EX))ᴴ *
        (((((νY * νX : ℝ) : ℂ))⁻¹ • (ε21 * (δ ⊗ₖ α) * Cm * (α ⊗ₖ δ)ᴴ * ε12ᴴ)) *
          ((ε12 * (EX ⊗ₖ EY)) * ((((νY * νX : ℝ) : ℂ))⁻¹ • ((a ⊗ₖ b) * (a ⊗ₖ b)ᴴ))))) =
      ((((νX * νY : ℝ) : ℂ))⁻¹) • ((b ⊗ₖ a) * Rm * (a ⊗ₖ b)ᴴ) := by
  set σ : ℂ := ((νY * νX : ℝ) : ℂ) with hσdef
  have hσ : σ ≠ 0 := by rw [hσdef]; exact_mod_cast mul_ne_zero (ne_of_gt hνY) (ne_of_gt hνX)
  have hεε12 : ε12 * bS12 = ε12 := by rw [← he12, ← Matrix.mul_assoc, hc12, Matrix.one_mul]
  have hεε21 : ε21 * bS21 = ε21 := by rw [← he21, ← Matrix.mul_assoc, hc21, Matrix.one_mul]
  have hZin : ε12 * (α ⊗ₖ δ) * J = (ε12 * (EX ⊗ₖ EY)) * (a ⊗ₖ b) := by
    rw [hJb, ← Matrix.mul_assoc, Matrix.mul_assoc ε12, ← hb12, ← Matrix.mul_assoc, hεε12, Matrix.mul_assoc,
      ← mul_kronecker_mul, hαI, hδI, Matrix.mul_assoc, ← mul_kronecker_mul]
  have hZout : ε21 * (δ ⊗ₖ α) * K = (ε21 * (EY ⊗ₖ EX)) * (b ⊗ₖ a) := by
    rw [hKb, ← Matrix.mul_assoc, Matrix.mul_assoc ε21, ← hb21, ← Matrix.mul_assoc, hεε21, Matrix.mul_assoc,
      ← mul_kronecker_mul, hαI, hδI, Matrix.mul_assoc, ← mul_kronecker_mul]
  have hgi : ((ε12 * (EX ⊗ₖ EY)) * (a ⊗ₖ b))ᴴ * ((ε12 * (EX ⊗ₖ EY)) * (a ⊗ₖ b)) = σ • 1 := by
    rw [← hZin]
    have hbJ : bal * J = J := by rw [← hJJ, Matrix.mul_assoc, hJ, Matrix.mul_one]
    calc (ε12 * (α ⊗ₖ δ) * J)ᴴ * (ε12 * (α ⊗ₖ δ) * J)
        = Jᴴ * (α ⊗ₖ δ)ᴴ * ((ε12ᴴ * ε12) * (α ⊗ₖ δ)) * J := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Jᴴ * ((α ⊗ₖ δ)ᴴ * (α ⊗ₖ δ)) * (bal * J) := by
          rw [he12, hb12]; simp only [Matrix.mul_assoc]
      _ = σ • 1 := by
          rw [hbJ, conjTranspose_kronecker, ← mul_kronecker_mul, hgα, hgδ, smul_kronecker, kronecker_smul,
            one_kronecker_one, smul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hJ, hσdef]
          congr 1; push_cast; ring
  have hgo : ((ε21 * (EY ⊗ₖ EX)) * (b ⊗ₖ a))ᴴ * ((ε21 * (EY ⊗ₖ EX)) * (b ⊗ₖ a)) = σ • 1 := by
    rw [← hZout]
    have hbK : bal' * K = K := by rw [← hKK, Matrix.mul_assoc, hK, Matrix.mul_one]
    calc (ε21 * (δ ⊗ₖ α) * K)ᴴ * (ε21 * (δ ⊗ₖ α) * K)
        = Kᴴ * (δ ⊗ₖ α)ᴴ * ((ε21ᴴ * ε21) * (δ ⊗ₖ α)) * K := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Kᴴ * ((δ ⊗ₖ α)ᴴ * (δ ⊗ₖ α)) * (bal' * K) := by
          rw [he21, hb21]; simp only [Matrix.mul_assoc]
      _ = σ • 1 := by
          rw [hbK, conjTranspose_kronecker, ← mul_kronecker_mul, hgα, hgδ, smul_kronecker, kronecker_smul,
            one_kronecker_one, smul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hK, hσdef]
          push_cast; rfl
  have hL : ε21 * (δ ⊗ₖ α) * Cm * (α ⊗ₖ δ)ᴴ * ε12ᴴ =
      ((ε21 * (EY ⊗ₖ EX)) * (b ⊗ₖ a)) * Rm * ((ε12 * (EX ⊗ₖ EY)) * (a ⊗ₖ b))ᴴ := by
    rw [← hZin, ← hZout, hC]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hcomp := compress_realised σ hσ (ε12 * (EX ⊗ₖ EY)) (ε21 * (EY ⊗ₖ EX)) (a ⊗ₖ b) (b ⊗ₖ a) Rm hgi hgo
  rw [hL]
  rw [show (((νX * νY : ℝ) : ℂ))⁻¹ = σ⁻¹ by rw [hσdef, mul_comm]]
  rw [← hcomp]
  simp only [Matrix.mul_assoc]

end Core

section Bundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "K" => shoreKindCharts M
local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "G4" => CodeFamily.Tup (shoreFamily M) bundleSort4
local notation "Γ[" T "]" => longOut (shoreFamily M) bundleSort bundleSort (KindCharts.strCarrier (shoreKindCharts M) T)
local notation "chart[" T "]" => WordChart.tensor (KindCharts.listChart (shoreKindCharts M) bundleSort)
  (KindCharts.legString (shoreKindCharts M) T)
local notation "chart4[" T "]" => WordChart.tensor (KindCharts.listChart (shoreKindCharts M) bundleSort4)
  (KindCharts.legString (shoreKindCharts M) T)

/-- **The realisation of a string with lists `𝒪`, read over `𝒪 ⊗ 𝒪'` with the unit at the further numbers**:
`E_T = Γ_T^* (1 ⊗ 𝟙)`. -/
abbrev bundleRealExt (T : List Bool) : Matrix (G4 × strType q T) (G × strType q T) ℂ :=
  (Γ[T])ᴴ * unitJoin G (G × strType q T)

include xfer roots conj keep positive in
/-- **`E_T` is realisable**, from `𝒪 ⊗ T` to `(𝒪 ⊗ 𝒪') ⊗ T`. -/
theorem bundleRealExt_realisable (T : List Bool) : chart[T].Realisable chart4[T] (bundleRealExt M T) := by
  have hT : chart[T].Realisable chart[T] 1 :=
    (Realisable.tensor (listChart_wire (M := M) xfer positive bundleSort) (legString_wire (M := M) C positive T)).of_eq
      Matrix.one_kronecker_one
  have h1 := WordChart.Realisable.unitRight C conj keep hT
  have h2 := hT.tensor (kindList_unit_realisable M xfer roots bundleSort)
  have h3 := (longOut_realisable M xfer positive bundleSort bundleSort T).adjoint C conj keep
  refine ((h1.comp h2).comp h3).of_eq ?_
  unfold bundleRealExt
  congr 1
  ext ⟨⟨g, u⟩, r⟩ ⟨g', u'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, coordRelabel_apply, Matrix.one_apply,
    Equiv.prodPUnit_apply, of_apply, CodeFamily.frameUnit, unitJoin_apply, mul_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique, Prod.mk.injEq]

include xfer conj keep positive in
/-- The renumbering by the block braid beside a string is realisable. -/
theorem renumW_pairBraid_realisable (T : List Bool) :
    chart4[T].Realisable chart4[T] (renumW (pairBraid M) (strType q T)) :=
  (bundleBraid_realisable M xfer conj keep).tensor (legString_wire (M := M) C positive T)

end Bundles

namespace Corner

section Final

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

local notation "K" => shoreKindCharts M
local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "G4" => CodeFamily.Tup (shoreFamily M) bundleSort4
local notation "Γ[" T "]" => longOut (shoreFamily M) bundleSort bundleSort (KindCharts.strCarrier (shoreKindCharts M) T)
local notation "chart[" T "]" => WordChart.tensor (KindCharts.listChart (shoreKindCharts M) bundleSort)
  (KindCharts.legString (shoreKindCharts M) T)
local notation "chart4[" T "]" => WordChart.tensor (KindCharts.listChart (shoreKindCharts M) bundleSort4)
  (KindCharts.legString (shoreKindCharts M) T)

/-- The insertion of the missing unit after a realisation. -/
theorem kron_one_mul_pairOnesIns_unitJoin {Y L : Type} [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L]
    (A : Matrix Y L ℂ) :
    (A ⊗ₖ (1 : Matrix G G ℂ)) * pairOnesIns bundleSort L = unitJoin G Y * A := by
  ext ⟨y, r⟩ x
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, pairOnesIns, of_apply,
    unitJoin_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

set_option maxHeartbeats 2000000 in
include xfer roots conj keep positive in
/-- **Lemma 15.57, one bundle passes another by a realisable unitary**: `R̲_{X,Y}` is unitary, and read through the
realisations `ρ̲_X`, `ρ̲_Y` of the two bundles, `(ν_X ν_Y)⁻¹ (ρ̲_Y ⊗ ρ̲_X) R̲_{X,Y} (ρ̲_X ⊗ ρ̲_Y)^*` is a realisable map
from `𝒞_L 𝒞_R T_X ⊗ 𝒞_L 𝒞_R T_Y` to `𝒞_L 𝒞_R T_Y ⊗ 𝒞_L 𝒞_R T_X`. -/
theorem bundleCross_realisable (lxfer : LocalToFine D period M.X hl hr) :
    ((bundleCross M xfer roots conj keep positive d B B')ᴴ * bundleCross M xfer roots conj keep positive d B B' = 1 ∧
      bundleCross M xfer roots conj keep positive d B B' * (bundleCross M xfer roots conj keep positive d B B')ᴴ = 1) ∧
    (WordChart.tensor chart[realPow (wordLen B.X.word)] chart[realPow (wordLen B'.X.word)]).Realisable
      (WordChart.tensor chart[realPow (wordLen B'.X.word)] chart[realPow (wordLen B.X.word)])
      ((((placeScale pair B.X.word * placeScale pair B'.X.word : ℝ) : ℂ)⁻¹) •
        ((bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii ⊗ₖ
            bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii) *
          bundleCross M xfer roots conj keep positive d B B' *
          (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii ⊗ₖ
            bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii)ᴴ)) := by
  refine ⟨bundleCross_unitary M xfer roots conj keep positive d B B' lxfer, ?_⟩
  set TX := realPow (wordLen B.X.word) with hTX
  set TY := realPow (wordLen B'.X.word) with hTY
  set a := bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii with ha
  set b := bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii with hb
  set νX := placeScale pair B.X.word with hνX
  set νY := placeScale pair B'.X.word with hνY
  set α := longerReal M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.i B.hi B.hii with hα
  set δ := realOf (placeReadout M d bundleSort4 (pairBraid M *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort pc)
    (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort4 (pairPlace₂ M hpc))) B'.second with hδ
  set J := bundlePairIso M xfer roots conj keep positive d B B' with hJdef
  set Kk := bundlePairIso M xfer roots conj keep positive d B' B with hKdef
  set Cc := bundleLiftCross M xfer roots conj keep positive d B B' with hCdef
  set Rr := bundleCross M xfer roots conj keep positive d B B' with hRdef
  set ε12 := strConcat K bundleSort4 TX TY with hε12
  set ε21 := strConcat K bundleSort4 TY TX with hε21
  -- the realisations of the two lifts over `𝒪 ⊗ 𝒪'`, and of the bundles
  obtain ⟨h1, hp1⟩ := longer_realisations M xfer roots conj keep positive d (n := 0) (Pt := 1) bundleSort bundleSort hpc
    B.X B.i B.hi B.hii
  have h1' : IsRealisation B.first (wordLen B.X.word) α νX := h1
  have hp1' : PassagesRealised B.first (wordLen B.X.word) α νX := hp1
  have h2 : IsRealisation B'.second (wordLen B'.X.word) δ νY :=
    pair_placeRealisation M xfer roots conj keep positive d (pairPlace₂ M hpc) B'.second
  have hbX := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii).1
  have hbY := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B'.X B'.i B'.hi B'.hii).1
  have hreal := liftCross_realisable_kinds M xfer roots conj keep bundleSort4 positive B.first B'.second _ δ νY _ α νX
    h2 h1' hp1'
  -- `c_{X,Y} = J_{Y,X} R̲_{X,Y} J_{X,Y}^*`
  obtain ⟨hJ, hJJ⟩ := bundlePairIso_spec M xfer roots conj keep positive d B B'
  obtain ⟨hK, hKK⟩ := bundlePairIso_spec M xfer roots conj keep positive d B' B
  obtain ⟨hc1, hc2⟩ := bundleLiftCross_laws M xfer roots conj keep positive d B B' lxfer
  have hswap := bundle_balance_swap M xfer roots conj keep positive d B B'
  rw [hswap, ← hKK] at hc2
  rw [← hJJ] at hc1
  have hCJ : Cc * (J * Jᴴ) = Cc := partialIso_mul_source J Cc hJ hc1
  have hKC : (Kk * Kkᴴ) * Cc = Cc := by
    have e := partialIso_mul_source Kk Ccᴴ hK (by rw [conjTranspose_conjTranspose]; exact hc2)
    have e2 := congrArg conjTranspose e
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at e2
  have hC : Cc = Kk * Rr * Jᴴ := by
    calc Cc = (Kk * Kkᴴ) * Cc * (J * Jᴴ) := by rw [hKC, hCJ]
      _ = Kk * Rr * Jᴴ := by simp only [hRdef, bundleCross, Matrix.mul_assoc]; rfl
  -- the balances at the concatenations
  have hr1 := fun η => (h1'.2.2.1 η).2
  have hl2 := fun η => (h2.2.2.1 η).1
  have hr2 := fun η => (h2.2.2.1 η).2
  have hl1 := fun η => (h1'.2.2.1 η).1
  have hεε12 : ε12 * balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier TX))
      (adjLeft (Y := strType q TY) (shoreFamily M) bundleSort4) = ε12 := by
    rw [← strConcat_adjoint_mul_succ, ← Matrix.mul_assoc,
      show ε12 * ε12ᴴ = 1 from strConcatTo_coisometry K bundleSort4 TX TY (TX ++ TY) rfl, Matrix.one_mul]
  have hεε21 : ε21 * balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier TY))
      (adjLeft (Y := strType q TX) (shoreFamily M) bundleSort4) = ε21 := by
    rw [← strConcat_adjoint_mul_succ, ← Matrix.mul_assoc,
      show ε21 * ε21ᴴ = 1 from strConcatTo_coisometry K bundleSort4 TY TX (TY ++ TX) rfl, Matrix.one_mul]
  have hb12 := balance_kron_intertwine bundleSort4 _ _ _ _ α δ hr1 hl2
  have hb21 := balance_kron_intertwine bundleSort4 _ _ _ _ δ α hr2 hl1
  have hJb := bundlePairIso_eq_balance (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (B := B) (B' := B')
  have hKb := bundlePairIso_eq_balance (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (B := B') (B' := B)
  -- the realisations on the inserted units
  have hαI : α * pairOnesIns bundleSort B.L = bundleRealExt M TX * a := by
    rw [hα, longerReal, Matrix.mul_assoc, kron_one_mul_pairOnesIns_unitJoin, ← Matrix.mul_assoc]
  have hren := realOf_renumber M xfer roots conj keep positive d (blockBraid_listIso (shoreFamily M) bundleSort bundleSort)
    (blockBraid_listPassNatural (shoreFamily M) bundleSort bundleSort) (pairPlace₁ M hpc) (pairPlace₂ M hpc)
    (bundleBraid_realisable M xfer conj keep) (bundleBraid_adjoint_realisable M xfer conj keep)
    (pairLonger M xfer roots conj keep positive d hpc B'.X) B'.first
  have hlong := realOf_longer M xfer roots conj keep positive d (n := 0) (Pt := 1) bundleSort bundleSort hpc B'.X B'.i
    B'.hi B'.hii
  set δ' : Matrix (G4 × strType q TY) (B'.L × G) ℂ := δ with hδ'
  have hδI : δ' * pairOnesIns bundleSort B'.L =
      renumW (pairBraid M) (strType q TY) * bundleRealExt M TY * b := by
    have e : δ' = renumW (pairBraid M) (strType q TY) *
        longerReal M xfer roots conj keep positive d bundleSort bundleSort hpc B'.X B'.i B'.hi B'.hii :=
      hren.trans (congrArg (fun Z : Matrix (G4 × strType q TY) (B'.L × G) ℂ => renumW (pairBraid M) (strType q TY) * Z) hlong)
    rw [e, longerReal, Matrix.mul_assoc, Matrix.mul_assoc, kron_one_mul_pairOnesIns_unitJoin, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    simp only [bundleRealExt, Matrix.mul_assoc]
    rfl
  -- the realisable pieces
  have hEX := bundleRealExt_realisable M xfer roots conj keep positive TX
  have hEY := (bundleRealExt_realisable M xfer roots conj keep positive TY).comp
    (renumW_pairBraid_realisable M xfer conj keep positive TY)
  have hFin := (hEX.tensor hEY).comp (kindList_strConcat_realisable M xfer roots conj keep bundleSort4 positive TX TY)
  have hFout := (hEY.tensor hEX).comp (kindList_strConcat_realisable M xfer roots conj keep bundleSort4 positive TY TX)
  have hFoutH := hFout.adjoint C conj keep
  have hPin := (hbX.2.2.2.tensor hbY.2.2.2).of_eq (kron_range_proj a b νX νY ((((νY * νX : ℝ) : ℂ))⁻¹)
    (by push_cast; rw [mul_inv, mul_comm]))
  have hPout := (hbY.2.2.2.tensor hbX.2.2.2).of_eq (kron_range_proj b a νY νX ((((νY * νX : ℝ) : ℂ))⁻¹)
    (by push_cast; rw [mul_inv]))
  have total := (((hPin.comp hFin).comp hreal).comp hFoutH).comp hPout
  exact total.of_eq (pair_realised_core ε12 ε21 α δ' J Kk Cc Rr
    (balanceWith bundleSort4 B.first.Λ.bim.r B'.second.Λ.bim.l)
    (balanceWith bundleSort4 B'.second.Λ.bim.r B.first.Λ.bim.l)
    (balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier TX))
      (adjLeft (Y := strType q TY) (shoreFamily M) bundleSort4))
    (balanceWith bundleSort4 (adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier TY))
      (adjLeft (Y := strType q TX) (shoreFamily M) bundleSort4))
    (pairOnesIns bundleSort B.L) (pairOnesIns bundleSort B'.L) (bundleRealExt M TX)
    (renumW (pairBraid M) (strType q TY) * bundleRealExt M TY) a b νX νY h1'.1 h2.1 hC hJb
    (hKb.trans (congrArg (fun Z : Matrix ((B'.L × G) × (B.L × G)) ((B'.L × G) × (B.L × G)) ℂ =>
      Z * (pairOnesIns bundleSort B'.L ⊗ₖ pairOnesIns bundleSort B.L)) hswap.symm)) hJ hJJ hK (hKK.trans hswap.symm) hb12 hb21
    (strConcat_adjoint_mul_succ K bundleSort4 TX TY) (strConcat_adjoint_mul_succ K bundleSort4 TY TX)
    (strConcatTo_coisometry K bundleSort4 TX TY (TX ++ TY) rfl)
    (strConcatTo_coisometry K bundleSort4 TY TX (TY ++ TX) rfl) h1'.2.1 h2.2.1 hαI hδI)

end Final

end Corner

end SymPlGH.Paper.Section15Steps
