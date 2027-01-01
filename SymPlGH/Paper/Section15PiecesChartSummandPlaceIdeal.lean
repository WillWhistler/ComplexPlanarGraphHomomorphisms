module

public import SymPlGH.Paper.Section15PiecesChartSummandPlaceBalance
public import SymPlGH.Paper.Section15PiecesChartSignedFibreJWord
public import SymPlGH.Paper.Section15PiecesChartSummandDimCalc
public import SymPlGH.Paper.Section15PiecesChartSignedProduct
public import SymPlGH.Paper.Section15PiecesChartSingleProd

/-!
# The lifts at the places are ideals for the bundled product (Lemma 15.72, Step 8)

With the numbering adjoined, the bundle of the grade-zero algebra is the sum over the places `c` of the lifts
`Θ′_c (𝒩 ⊗ 𝔄̲)`, `Θ′_c = Σ_(a,b) R′_(a,b) ⊗ l(e_(a,b))` (Lemma 15.67; (15.bundlesum)). The bundled product
`m̲ = m^♮ U^*` commutes with the left action of `𝒪` on the first factor, `m̲ (l(α) ⊗ 1) = l(α) m̲` ((11c): `U` carries
the left action of the bundle of `𝔄 ⊗ 𝔄` to that on the first factor, and the lifted product is a map of bimodules);
so `μ (Θ′_c ⊗ 1) = Θ′_c μ`. On the other side, over `𝒩` the numbers of `c` act on the lift at `c` through the two
actions of `𝒪` on the bundle, and balancing two lifts at `c` over them is `π_=` ((11d)): the product over `𝒩` of the
lift at `c′` with the lift at `c` is killed by the balance for `c′ ≠ c`, so `μ (1 ⊗_𝒩 Θ′_c) = μ (Θ′_c ⊗ 1) = Θ′_c μ`.
Cut by a central projection `e` whose two actions agree on the lifts, the lifts are ideals for the product
`μ = L_e (1 ⊗ m̲)` on both sides.

* `zeroAlgMul_bimL`: **`m̲ (l(α) ⊗ 1) = l(α) m̲`**;
* `oneKron_mul_kron_one`, `oneKron_zeroAlgMul_theta`: the product beside the identity of `𝒩` commutes with `X ⊗ 1`
  for `X = Σ Q ⊗ l` (`Θ′_c`, `L_e ⊗ 1`);
* `oneKron_zeroAlgMul_afterTheta`: **`(1 ⊗ m̲) (1 ⊗_𝒩 Θ′_c) = Θ′_c (1 ⊗ m̲)`**;
* `zeroAlgThetaCut_ideal_holds`: **the lifts cut by `e` are ideals for the bundled product**:
  `μ ((L_e Θ′_c) ⊗_𝒩 L_e) = (L_e Θ′_c) μ = μ (L_e ⊗_𝒩 (L_e Θ′_c))`, `μ = L_e (1 ⊗ m̲)`.

Paper: Lemma 15.72 (Step 8: the lifts are ideals for the bundled product; over `𝒩 = 𝒪 ⊗ ℛ` the numbers of `c` act on
the lift at `c` through the two actions of `𝒪`, and balancing two lifts at `c` over them is `π_=`); Lemma 15.58
(11c); Lemma 15.59 (11d); Lemma 15.67; (15.bundlesum).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker

/-! ### The product beside the identity, abstractly -/

section Abstract

variable {N H : Type} [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H]

theorem submatrix_finsetSum_place {A B A' B' ι : Type} (s : Finset ι) (X : ι → Matrix A B ℂ) (e : A' → A)
    (f : B' → B) : (∑ i ∈ s, X i).submatrix e f = ∑ i ∈ s, (X i).submatrix e f := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]

/-- `((Q ⊗ L) ⊗ 1)` regrouped on `N ⊗ (H ⊗ H)` is `Q ⊗ (L ⊗ 1)`. -/
theorem kron_kron_one_regroup (Q : Matrix N N ℂ) (L : Matrix H H ℂ) :
    ((Q ⊗ₖ L) ⊗ₖ (1 : Matrix H H ℂ)).submatrix (Equiv.prodAssoc N H H).symm (Equiv.prodAssoc N H H).symm =
      Q ⊗ₖ (L ⊗ₖ (1 : Matrix H H ℂ)) := by
  ext ⟨a, x, y⟩ ⟨b, x', y'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, mul_assoc]

/-- **The product beside the identity commutes with `X ⊗ 1`** for `X = Σ_i Q_i ⊗ L_i` with `m (L_i ⊗ 1) = L_i m`. -/
theorem oneKron_mul_kron_one {ι : Type} (m : Matrix H (H × H) ℂ) (s : Finset ι) (Q : ι → Matrix N N ℂ)
    (L : ι → Matrix H H ℂ) (hL : ∀ i ∈ s, m * (L i ⊗ₖ (1 : Matrix H H ℂ)) = L i * m) :
    ((1 : Matrix N N ℂ) ⊗ₖ m) *
        ((∑ i ∈ s, Q i ⊗ₖ L i) ⊗ₖ (1 : Matrix H H ℂ)).submatrix (Equiv.prodAssoc N H H).symm
          (Equiv.prodAssoc N H H).symm =
      (∑ i ∈ s, Q i ⊗ₖ L i) * ((1 : Matrix N N ℂ) ⊗ₖ m) := by
  rw [SymPlGH.Evaluation.Odd.Codes.sum_kronecker_place, submatrix_finsetSum_place, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [kron_kron_one_regroup, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hL i hi, Matrix.one_mul,
    Matrix.mul_one]

/-- **A product `m^♮ U^*` commutes with a left action on the first factor** when `U` is an isometry carrying `L''` to
`L ⊗ 1`, `L ⊗ 1` commutes with the balance `U U^*`, and `m^♮ L'' = L m^♮`. -/
theorem prodMap_comm_left {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (U : Matrix (X × X) Y ℂ) (ml : Matrix X Y ℂ) (L : Matrix X X ℂ) (L'' : Matrix Y Y ℂ) (h1 : Uᴴ * U = 1)
    (hb : (L ⊗ₖ (1 : Matrix X X ℂ)) * (U * Uᴴ) = U * Uᴴ * (L ⊗ₖ (1 : Matrix X X ℂ)))
    (h3 : U * L'' = (L ⊗ₖ (1 : Matrix X X ℂ)) * U) (h4 : ml * L'' = L * ml) :
    ml * Uᴴ * (L ⊗ₖ (1 : Matrix X X ℂ)) = L * (ml * Uᴴ) := by
  have hU : Uᴴ * (L ⊗ₖ (1 : Matrix X X ℂ)) = L'' * Uᴴ := by
    calc Uᴴ * (L ⊗ₖ (1 : Matrix X X ℂ))
        = Uᴴ * (U * Uᴴ * (L ⊗ₖ (1 : Matrix X X ℂ))) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = Uᴴ * ((L ⊗ₖ (1 : Matrix X X ℂ)) * U) * Uᴴ := by
          rw [← hb]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← h3]; simp only [← Matrix.mul_assoc]; rw [h1, Matrix.one_mul]
  rw [Matrix.mul_assoc, hU, ← Matrix.mul_assoc, h4, Matrix.mul_assoc]

end Abstract

/-! ### At the printed family -/

section Bundle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "mA" => (zeroAlgCode M xfer roots conj keep positive d hpc).m

set_option quotPrecheck false in
set_option hygiene false in
local notation "lA" => zeroAlgBimL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option maxHeartbeats 1600000 in
/-- **The bundled product commutes with the left action of `𝒪` on the first factor** ((11c)):
`m̲ (l(α) ⊗ 1) = l(α) m̲`, `m̲ = m^♮ U^*`: the identification `U` carries the left action of the bundle of `𝔄 ⊗ 𝔄` to
that on the first factor and commutes with the balance, and the lift `m^♮` is a map of bimodules. -/
theorem zeroAlgMul_bimL (α : (shoreFamily M).Tup bundleSort → ℂ) :
    mA * (lA α ⊗ₖ (1 : Matrix HA HA ℂ)) = lA α * mA := by
  have hs := zeroAlgU_spec M xfer roots conj keep positive d hpc
  have h4 := ((zeroAlgMl_spec M xfer roots conj keep positive d hpc).1 α).1
  have hb : (lA α ⊗ₖ (1 : Matrix HA HA ℂ)) *
      (zeroAlgU M xfer roots conj keep positive d hpc * (zeroAlgU M xfer roots conj keep positive d hpc)ᴴ) =
      zeroAlgU M xfer roots conj keep positive d hpc * (zeroAlgU M xfer roots conj keep positive d hpc)ᴴ *
        (lA α ⊗ₖ (1 : Matrix HA HA ℂ)) := by
    rw [hs.2.1]
    unfold balanceWith zeroAlgBimL
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [(BA).base.Λ.bim.comm]
  exact prodMap_comm_left _ _ _ _ hs.1 hb (hs.2.2.1 α) h4

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ΘA" => zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgU M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => zeroAlgPairSplit M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "MO" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (zeroAlgCode M xfer roots conj keep positive d hpc).m)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LeA" => zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1600000 in
/-- **The product beside the identity of `𝒩` commutes with the lift at a place on the first factor**:
`(1 ⊗ m̲) (Θ′_c ⊗ 1) = Θ′_c (1 ⊗ m̲)`, read on `𝒩 ⊗ (𝔄̲ ⊗ 𝔄̲)`. -/
theorem oneKron_zeroAlgMul_theta (O : OuterOpening (shoreFamily M)) (l r : Fin (O.n + 2)) :
    MO * ((ΘA O l r) ⊗ₖ (1 : Matrix HA HA ℂ)).submatrix SP SP = ΘA O l r * MO := by
  rw [zeroAlgTheta_eq_sum_pairs M xfer roots conj keep positive d lxfer hpc R O l r]
  exact oneKron_mul_kron_one mA Finset.univ _ _
    fun p _ => zeroAlgMul_bimL M xfer roots conj keep positive d hpc (bundlePoint (F := shoreFamily M) p.1 p.2)

set_option maxHeartbeats 1600000 in
/-- The product beside the identity of `𝒩` commutes with the left action of `𝒩` on the first factor. -/
theorem oneKron_zeroAlgMul_left (z : Fin k → ℂ) :
    MO * ((LeA z) ⊗ₖ (1 : Matrix HA HA ℂ)).submatrix SP SP = LeA z * MO := by
  unfold zeroAlgLeft
  have h := oneKron_mul_kron_one (N := Fin k) mA (Finset.univ : Finset Unit)
    (fun _ => leftMulR (frobRegAlg R) z) (fun _ => (1 : Matrix HA HA ℂ))
    (fun _ _ => by rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul])
  simpa only [Finset.univ_unique, Finset.sum_singleton] using h

theorem afterBundle_finset_sum {ι : Type} (s : Finset ι) (X : ι → Matrix (Fin k × HA) (Fin k × HA) ℂ) :
    afterBundle R (BA) (∑ i ∈ s, X i) = ∑ i ∈ s, afterBundle R (BA) (X i) := by
  unfold afterBundle
  rw [kronecker_sum_place, submatrix_finsetSum_place, Matrix.mul_sum, Matrix.sum_mul]

set_option maxHeartbeats 3200000 in
/-- **The product beside the identity of `𝒩` commutes with the lift at a place on the second factor**
(the print, Step 8: over `𝒩 = 𝒪 ⊗ ℛ` the numbers of `c` act on the lift at `c` through the two actions of `𝒪` on the
bundle, and balancing two lifts at `c` over them is `π_=`): `(1 ⊗ m̲) (1 ⊗_𝒩 Θ′_c) = Θ′_c (1 ⊗ m̲)`. The parts at the
places add up to `1` on either factor; the balance kills the products of the parts at two different places
(`thetaPairBalanceVanishes_holds`), so both `(1 ⊗ m̲) (1 ⊗_𝒩 Θ′_c)` and `(1 ⊗ m̲) (Θ′_c ⊗ 1)` are
`(1 ⊗ m̲) (Θ′_c ⊗ 1)(1 ⊗_𝒩 Θ′_c)`. -/
theorem oneKron_zeroAlgMul_afterTheta (O : OuterOpening (shoreFamily M)) {l r : Fin (O.n + 2)}
    (hl : O.sort l = false) (hr : O.sort r = true) :
    MO * (afterBundle R (BA) (ΘA O l r)).submatrix SP SP = ΘA O l r * MO := by
  obtain ⟨-, -, h3⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  have hv := thetaPairBalanceVanishes_holds M xfer roots conj keep positive d lxfer hpc R O
  set s := Finset.univ.filter (fun l => O.sort l = false) ×ˢ Finset.univ.filter (fun r => O.sort r = true)
    with hsdef
  have mem : ∀ c ∈ s, O.sort c.1 = false ∧ O.sort c.2 = true := fun c hc' => by
    rw [hsdef, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hc'
    exact ⟨hc'.1.2, hc'.2.2⟩
  have hc : ((l, r) : Fin (O.n + 2) × Fin (O.n + 2)) ∈ s := by
    rw [hsdef, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hl⟩, ⟨Finset.mem_univ _, hr⟩⟩
  have hsum : ∑ c ∈ s, ΘA O c.1 c.2 = 1 := by rw [hsdef, Finset.sum_product]; exact h3
  have hsumK : ∑ c ∈ s, (ΘA O c.1 c.2 ⊗ₖ (1 : Matrix HA HA ℂ)) = 1 := by
    rw [← sum_kronecker_place, hsum, Matrix.one_kronecker_one]
  have hsumA : ∑ c ∈ s, afterBundle R (BA) (ΘA O c.1 c.2) = 1 := by
    rw [← afterBundle_finset_sum, hsum, afterBundle_one]
  have hMO : MO = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgMl M xfer roots conj keep positive d hpc) * (WU)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hvan : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' →
      MO * ((ΘA O c.1 c.2 ⊗ₖ (1 : Matrix HA HA ℂ)) * afterBundle R (BA) (ΘA O c'.1 c'.2)).submatrix SP SP = 0 := by
    intro c hc1 c' hc2 hne
    have h0 := hv c.1 c.2 c'.1 c'.2 (mem c hc1).1 (mem c hc1).2 (mem c' hc2).1 (mem c' hc2).2
      (fun h => hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
    unfold zeroAlgThetaPair at h0
    rw [hMO, Matrix.mul_assoc, h0, Matrix.mul_zero]
  have k1 : MO * ((ΘA O l r) ⊗ₖ (1 : Matrix HA HA ℂ)).submatrix SP SP =
      MO * (((ΘA O l r) ⊗ₖ (1 : Matrix HA HA ℂ)) * afterBundle R (BA) (ΘA O l r)).submatrix SP SP := by
    conv_lhs => rw [← Matrix.mul_one ((ΘA O l r) ⊗ₖ (1 : Matrix HA HA ℂ)), ← hsumA]
    rw [Matrix.mul_sum, submatrix_finsetSum_place, Matrix.mul_sum,
      Finset.sum_eq_single_of_mem ((l, r) : Fin (O.n + 2) × Fin (O.n + 2)) hc]
    intro c' hc' hne
    exact hvan (l, r) hc c' hc' (Ne.symm hne)
  have k2 : MO * (afterBundle R (BA) (ΘA O l r)).submatrix SP SP =
      MO * (((ΘA O l r) ⊗ₖ (1 : Matrix HA HA ℂ)) * afterBundle R (BA) (ΘA O l r)).submatrix SP SP := by
    conv_lhs => rw [← Matrix.one_mul (afterBundle R (BA) (ΘA O l r)), ← hsumK]
    rw [Matrix.sum_mul, submatrix_finsetSum_place, Matrix.mul_sum,
      Finset.sum_eq_single_of_mem ((l, r) : Fin (O.n + 2) × Fin (O.n + 2)) hc]
    intro c' hc' hne
    exact hvan c' hc' (l, r) hc hne
  rw [k2, ← k1, oneKron_zeroAlgMul_theta]

/-! ### On the words -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "cs" => chartSingleLift M xfer roots conj keep positive d hpc k (BA)

set_option quotPrecheck false in
set_option hygiene false in
local notation "P2" => chartPairLift M xfer roots conj keep positive d hpc k (BA) (BA)

/-- The coordinates `𝒩 ⊗ (𝔄̲ ⊗ 𝔄̲)` of the word `[𝔄, 𝔄]`. -/
abbrev pairFlatLift : LL k [BA, BA] ≃ Fin k × (HA × HA) :=
  (chartPairLift M xfer roots conj keep positive d hpc k (BA) (BA)).trans (Equiv.prodAssoc _ _ _)

set_option quotPrecheck false in
set_option hygiene false in
local notation "pf" => pairFlatLift M xfer roots conj keep positive d hpc (k := k)

theorem submatrix_pairLift_flat (X : Matrix ((Fin k × HA) × HA) ((Fin k × HA) × HA) ℂ) :
    X.submatrix P2 P2 = (X.submatrix SP SP).submatrix pf pf := by
  rw [Matrix.submatrix_submatrix]
  congr 1

theorem wordLeft_single_zeroAlgLeft (z : Fin k → ℂ) : Lf [BA] z = (LeA z).submatrix cs cs := by
  ext ⟨a, w⟩ ⟨b, w'⟩
  simp only [wordLeft, zeroAlgLeft, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, chartSingleLift,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Matrix.one_apply,
    (chartSingleWord M xfer roots conj keep positive d hpc (BA)).injective.eq_iff]

theorem oneKron_zeroMulWord_eq :
    (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroMulWord M xfer roots conj keep positive d hpc = (MO).submatrix cs pf := by
  ext ⟨a, g, ⟨⟩⟩ ⟨b, x, y, ⟨⟩⟩
  rw [Matrix.kroneckerMap_apply, zeroMulWord_apply]
  rfl

set_option quotPrecheck false in
set_option hygiene false in
local notation "μA" => cutOneKron M xfer roots conj keep positive d lxfer hpc R e
  (zeroMulWord M xfer roots conj keep positive d hpc)

set_option maxHeartbeats 3200000 in
/-- **The lifts cut by `e` are ideals for the bundled product** (the print, Step 8: the lifts are ideals for the
bundled product), for a central idempotent `e` whose two actions agree on the lifts of every word: for every place
`c = (l, r)`, with `μ = L_e (1 ⊗ m̲)` and the cut `L_e Θ′_c` of the part at `c` on the word `[𝔄]`,
`μ ((L_e Θ′_c) ⊗_𝒩 L_e) = (L_e Θ′_c) μ` and `μ (L_e ⊗_𝒩 (L_e Θ′_c)) = (L_e Θ′_c) μ`. -/
theorem zeroAlgThetaCut_ideal_holds (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc), Rt W e = Lf W e) :
    ∀ l r, O.sort l = false → O.sort r = true →
      μA * (show Matrix (LL k [BA, BA]) (LL k [BA, BA]) ℂ from
          LWP (cutWord M xfer roots conj keep positive d lxfer hpc R (BA) e (ΘA O l r)) (Lf [BA] e)) =
          cutWord M xfer roots conj keep positive d lxfer hpc R (BA) e (ΘA O l r) * μA ∧
        μA * (show Matrix (LL k [BA, BA]) (LL k [BA, BA]) ℂ from
          LWP (Lf [BA] e) (cutWord M xfer roots conj keep positive d lxfer hpc R (BA) e (ΘA O l r))) =
          cutWord M xfer roots conj keep positive d lxfer hpc R (BA) e (ΘA O l r) * μA := by
  intro l r hl hr
  obtain ⟨h1, -, -⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  have hLL : LeA e * LeA e = LeA e := by rw [← zeroAlgLeft_mul, he]
  have hLT : ΘA O l r * LeA e = LeA e * ΘA O l r := (h1 l r).2.2 e
  have hLL' : ∀ X : Matrix (Fin k × HA) (Fin k × (HA × HA)) ℂ, LeA e * (LeA e * X) = LeA e * X := fun X => by
    rw [← Matrix.mul_assoc, hLL]
  have hsplit : ∀ X Y : Matrix ((Fin k × HA) × HA) ((Fin k × HA) × HA) ℂ,
      (X * Y).submatrix SP SP = X.submatrix SP SP * Y.submatrix SP SP := fun X Y =>
    (Matrix.submatrix_mul_equiv X Y _ _ _).symm
  have hcw : cutWord M xfer roots conj keep positive d lxfer hpc R (BA) e (ΘA O l r) =
      (LeA e * ΘA O l r).submatrix cs cs := by
    unfold cutWord
    rw [wordLeft_single_zeroAlgLeft, Matrix.submatrix_mul_equiv]
  have hμ : μA = (LeA e * MO).submatrix cs pf := by
    unfold cutOneKron
    rw [wordLeft_single_zeroAlgLeft, oneKron_zeroMulWord_eq, Matrix.submatrix_mul_equiv]
  have hLf2 : Lf [BA, BA] e = ((LeA e ⊗ₖ (1 : Matrix HA HA ℂ)).submatrix SP SP).submatrix pf pf := by
    rw [wordLeft_pair_eq M xfer roots conj keep positive d lxfer hpc R (BA) e, submatrix_pairLift_flat]
    rfl
  have hLWP1 : LWP (1 : Matrix (LL k [BA]) (LL k [BA]) ℂ) (Lf [BA] e) = Lf [BA, BA] e := by
    rw [← hC [BA], ← wordRight_append]
    exact hC _
  have hLWP2 : LWP (Lf [BA] e) (1 : Matrix (LL k [BA]) (LL k [BA]) ℂ) = Lf [BA, BA] e :=
    (wordLeft_append M xfer roots conj keep positive d lxfer hpc R [BA] [BA] e).symm
  have hR : ∀ X : Matrix (Fin k × HA) (Fin k × HA) ℂ,
      LWP (X.submatrix cs cs) (1 : Matrix (LL k [BA]) (LL k [BA]) ℂ) =
        ((X ⊗ₖ (1 : Matrix HA HA ℂ)).submatrix SP SP).submatrix pf pf := fun X =>
    (chartSingle_prod_right M xfer roots conj keep positive d lxfer hpc R (BA) (BA) (BA) X).trans
      (submatrix_pairLift_flat M xfer roots conj keep positive d hpc _)
  have hL : ∀ X : Matrix (Fin k × HA) (Fin k × HA) ℂ,
      LWP (1 : Matrix (LL k [BA]) (LL k [BA]) ℂ) (X.submatrix cs cs) =
        ((afterBundle R (BA) X).submatrix SP SP).submatrix pf pf := fun X =>
    (chartSingle_prod_left M xfer roots conj keep positive d lxfer hpc R (BA) (BA) (BA) X).trans
      (submatrix_pairLift_flat M xfer roots conj keep positive d hpc _)
  have hE : ∀ Y : Matrix (Fin k × (HA × HA)) (Fin k × (HA × HA)) ℂ,
      MO * ((LeA e ⊗ₖ (1 : Matrix HA HA ℂ)).submatrix SP SP * Y) = LeA e * (MO * Y) := fun Y => by
    rw [← Matrix.mul_assoc, oneKron_zeroAlgMul_left, Matrix.mul_assoc]
  have hT : ∀ Y : Matrix (Fin k × (HA × HA)) (Fin k × (HA × HA)) ℂ,
      MO * ((ΘA O l r ⊗ₖ (1 : Matrix HA HA ℂ)).submatrix SP SP * Y) = ΘA O l r * (MO * Y) := fun Y => by
    rw [← Matrix.mul_assoc, oneKron_zeroAlgMul_theta, Matrix.mul_assoc]
  have hKm : ((LeA e * ΘA O l r) ⊗ₖ (1 : Matrix HA HA ℂ)).submatrix SP SP =
      (LeA e ⊗ₖ (1 : Matrix HA HA ℂ)).submatrix SP SP * (ΘA O l r ⊗ₖ (1 : Matrix HA HA ℂ)).submatrix SP SP := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  refine ⟨?_, ?_⟩
  · rw [liftWordProd_split, hLWP1, hcw, hR, hLf2, hμ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
    congr 1
    simp only [hsplit]
    rw [hKm]
    simp only [Matrix.mul_assoc]
    rw [hE, hT, oneKron_zeroAlgMul_left]
    rw [Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ΘA O l r) (LeA e), hLT]
    simp only [Matrix.mul_assoc, hLL']
  · have hg' : ∀ z, Lf [BA] e * Lf [BA] z = Lf [BA] z * Lf [BA] e := fun z => by
      unfold wordLeft
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R),
        ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), regAlgProd_comm_of_central hc]
    have hm := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
      (1 : Matrix (LL k [BA]) (LL k [BA]) ℂ) (1 : Matrix (LL k [BA]) (LL k [BA]) ℂ) (Lf [BA] e)
      ((ΘA O l r).submatrix cs cs) (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) hg'
    rw [Matrix.one_mul] at hm
    have hcw' : cutWord M xfer roots conj keep positive d lxfer hpc R (BA) e (ΘA O l r) =
        Lf [BA] e * (ΘA O l r).submatrix cs cs := rfl
    rw [liftWordProd_split, hLWP2, hcw', hm, hLWP1, hL, ← hcw', hcw, hLf2, hμ, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    congr 1
    simp only [hsplit]
    simp only [Matrix.mul_assoc]
    rw [hE, hE, oneKron_zeroAlgMul_afterTheta M xfer roots conj keep positive d lxfer hpc R O hl hr]
    rw [Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ΘA O l r) (LeA e), hLT]
    simp only [Matrix.mul_assoc, hLL']

end Bundle

end SymPlGH.Paper.Section15Steps
