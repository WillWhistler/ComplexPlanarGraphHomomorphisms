module

public import SymPlGH.Paper.Section15StepsBundlesPairEqualCross
public import SymPlGH.Paper.Section15StepsBundlesProductPassages
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39Host

/-!
# Section 15.11, Lemma 15.58 ((11c) Products): the lifted unit passes the legs

Let `u : 𝒪 → X̲` be the lift of the unit vector of an object of grade zero (`IsLiftedVector`, the vector `ι^* 𝟙`). By
(L2) it passes every string, `R_{X,T} (u ⊗ 1) = (1 ⊗ u)` on the product over `𝒪` (`liftedVectorPasses_gradeZero`).
Read on the free modules this is

  `R̲_{X,T} (u ⊗ 1_T) = (1_T ⊗ u) c_T`,

`c_T` the passage of the list wire `𝒪` through `T`: the passage of the bundle through a leg, applied to `a(α) = u(α)`,
is the passage of the coarse classes applied to `α`. In particular `R̲_{X,T} (u̲ ⊗ t) = t ⊗ u̲` for `u̲ = u(𝟙)`.

* `balance_unitIns_eq`, `unitIns_adj_balance`: the free module `𝒪 ⊗_𝒪 (𝒪 ⊗ T)` and `(𝒪 ⊗ T) ⊗_𝒪 𝒪` at the units, for the
  copying product;
* `freeCorner_liftedVector`: the generic statement;
* `bundlePass_liftedVector`, `bundlePass_unit`: **the lifted unit passes the legs**.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {Y : Type} [Fintype Y] [DecidableEq Y]
  {L : Type} [Fintype L] [DecidableEq L]

include hM in
/-- **`e_g ⊗ 𝟙 ⊗ y` and `𝟙 ⊗ e_g ⊗ y` agree in `𝒪 ⊗_𝒪 (𝒪 ⊗ T)`.** -/
theorem balance_unitIns_eq :
    balanceWith bundleSort (listRight F bundleSort) (adjLeft (Y := Y) F bundleSort) *
        ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ unitIns (F := F) bundleSort Y) =
      balanceWith bundleSort (listRight F bundleSort) (adjLeft (Y := Y) F bundleSort) *
        Matrix.of (fun (p : F.Tup bundleSort × (F.Tup bundleSort × Y)) (x : F.Tup bundleSort × Y) =>
          if p.2 = x then (1 : ℂ) else 0) := by
  have hm : ∀ z x y : F.Tup bundleSort, F.frameMul bundleSort z (x, y) = if x = z ∧ y = z then 1 else 0 :=
    fun z x y => frameMul_bundleSort hM z x y
  rw [balanceWith_bundle hM]
  simp only [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  ext ⟨a, ⟨b, y⟩⟩ ⟨g', y'⟩
  simp only [bpt, listRight_single_of_copying bundleSort hm g, adjLeft, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, unitIns, Matrix.of_apply,
    listLeft_single_bundle hM, Pi.single_apply]
  by_cases ha : a = g <;> by_cases hb : b = g <;> by_cases hg : g = g' <;> by_cases hy : y = y' <;>
    simp [ha, hb, hg, hy, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and] <;> simp_all [eq_comm]

include hM in
theorem sum_kron_point_mul_ones (A : F.Tup bundleSort → Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) :
    (∑ h : F.Tup bundleSort, A h ⊗ₖ listLeft F bundleSort (Pi.single h 1)) *
        Matrix.of (fun (p : (F.Tup bundleSort × Y) × F.Tup bundleSort) (x : F.Tup bundleSort × Y) =>
          if p.1 = x then (1 : ℂ) else 0) =
      Matrix.of (fun (p : (F.Tup bundleSort × Y) × F.Tup bundleSort) (x : F.Tup bundleSort × Y) => A p.2 p.1 x) := by
  ext ⟨q, k'⟩ ⟨c1, c2⟩
  rw [Matrix.sum_mul, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply,
    listLeft_single_bundle hM]
  simp [Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem unitIns_adj_kron_point (A : F.Tup bundleSort → Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ)
    (y : Y) (g₀ : F.Tup bundleSort) (c : F.Tup bundleSort × Y) :
    ((unitIns (F := F) bundleSort Y ⊗ₖ (1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ))ᴴ *
        Matrix.of (fun (p : (F.Tup bundleSort × Y) × F.Tup bundleSort) (x : F.Tup bundleSort × Y) => A p.2 p.1 x))
        (y, g₀) c =
      ((unitIns (F := F) bundleSort Y)ᴴ * A g₀) y c := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    unitIns, Matrix.of_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun a _ => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single g₀ (fun b _ hb => by simp [hb]) (by simp)]
  simp

include hM in
/-- **The free module `(𝒪 ⊗ T) ⊗_𝒪 𝒪` at the unit is the passage of `𝒪` through `T`**:
`(𝟙^* ⊗ 1) B (· ⊗ 𝟙) = c_T`. -/
theorem unitIns_adj_balance (P : F.Carrier Y) :
    (unitIns (F := F) bundleSort Y ⊗ₖ (1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ))ᴴ *
        balanceWith bundleSort (adjRight F bundleSort P) (listLeft F bundleSort) *
        Matrix.of (fun (p : (F.Tup bundleSort × Y) × F.Tup bundleSort) (x : F.Tup bundleSort × Y) =>
          if p.1 = x then (1 : ℂ) else 0) =
      F.framePassage P bundleSort := by
  have hm : ∀ z x y : F.Tup bundleSort, F.frameMul bundleSort z (x, y) = if x = z ∧ y = z then 1 else 0 :=
    fun z x y => frameMul_bundleSort hM z x y
  have hbS := sum_kron_point_mul_ones hM (Y := Y) (fun h => adjRight F bundleSort P (Pi.single h 1))
  rw [← balanceWith_bundle hM] at hbS
  have hcol : ∀ g₀ : F.Tup bundleSort, (unitIns (F := F) bundleSort Y)ᴴ * adjRight F bundleSort P (Pi.single g₀ 1) =
      (pointInsR (F := F) bundleSort Y g₀)ᴴ * F.framePassage P bundleSort := by
    intro g₀
    have hh := congrArg conjTranspose (adjRight_single_unitIns (F := F) bundleSort Y P g₀)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at hh
    have hA : (adjRight F bundleSort P (Pi.single g₀ 1))ᴴ = adjRight F bundleSort P (Pi.single g₀ 1) := by
      have hs : star (Pi.single g₀ 1 : F.Tup bundleSort → ℂ) = Pi.single g₀ 1 := by
        funext k; simp [Pi.single_apply]
      rw [adjRight_eq_conj]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
        listRight_single_of_copying bundleSort hm g₀, Matrix.diagonal_conjTranspose, hs, Matrix.mul_assoc]
    rw [← hh, hA]
  rw [Matrix.mul_assoc, hbS]
  ext ⟨y, g₀⟩ c
  exact (unitIns_adj_kron_point (fun h => adjRight F bundleSort P (Pi.single h 1)) y g₀ c).trans
    ((congrFun (congrFun (hcol g₀) y) c).trans
      (pointInsR_adj_mul_apply bundleSort (F.framePassage P bundleSort) g₀ y c))

include hM in
/-- **The lifted vector read on the free modules**: if `R (u ⊗ 1) = (1 ⊗ u)` on the products over `𝒪` (L2), then
`(𝟙^* ⊗ 1) R (1 ⊗ 𝟙) (u ⊗ 1) = (1 ⊗ u) c_T`, `c_T` the passage of `𝒪` through `T`. -/
theorem freeCorner_liftedVector (P : F.Carrier Y) {r : (F.Tup bundleSort → ℂ) → Matrix L L ℂ}
    (hr : IsRightActionOf bundleSort r) (Rm : Matrix ((F.Tup bundleSort × Y) × L) (L × (F.Tup bundleSort × Y)) ℂ)
    (hRR : Rmᴴ * Rm = balanceWith bundleSort r (adjLeft (Y := Y) F bundleSort))
    (u : Matrix L (F.Tup bundleSort) ℂ) (hur : ∀ η, u * listRight F bundleSort η = r η * u)
    (hpass : Rm * (u ⊗ₖ (1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ)) *
        Matrix.of (fun (p : F.Tup bundleSort × (F.Tup bundleSort × Y)) (x : F.Tup bundleSort × Y) =>
          if p.2 = x then (1 : ℂ) else 0) =
      ((1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) ⊗ₖ u) *
        balanceWith bundleSort (adjRight F bundleSort P) (listLeft F bundleSort) *
        Matrix.of (fun (p : (F.Tup bundleSort × Y) × F.Tup bundleSort) (x : F.Tup bundleSort × Y) =>
          if p.1 = x then (1 : ℂ) else 0)) :
    (unitIns (F := F) bundleSort Y ⊗ₖ (1 : Matrix L L ℂ))ᴴ * Rm *
        ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := F) bundleSort Y) * (u ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ u) * F.framePassage P bundleSort := by
  have hlA : IsLeftActionOf bundleSort (adjLeft (Y := Y) F bundleSort) := isLeftActionOf_adjLeft
  set B0 := balanceWith bundleSort (listRight F bundleSort) (adjLeft (Y := Y) F bundleSort) with hB0
  set S := Matrix.of (fun (p : F.Tup bundleSort × (F.Tup bundleSort × Y)) (x : F.Tup bundleSort × Y) =>
    if p.2 = x then (1 : ℂ) else 0) with hS
  set S' := Matrix.of (fun (p : (F.Tup bundleSort × Y) × F.Tup bundleSort) (x : F.Tup bundleSort × Y) =>
    if p.1 = x then (1 : ℂ) else 0) with hS'
  set V := (unitIns (F := F) bundleSort Y ⊗ₖ (1 : Matrix L L ℂ))ᴴ with hV
  set Ru := Rm * (u ⊗ₖ (1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ)) with hRu
  have hsrc : Rm * balanceWith bundleSort r (adjLeft (Y := Y) F bundleSort) = Rm := by
    refine mul_gram_eq_self Rm _ hRR (balanceWith_idem hr hlA) ?_
    rw [← hRR, conjTranspose_mul, conjTranspose_conjTranspose]
  have h2 : Ru * B0 = Ru := by
    rw [hRu, Matrix.mul_assoc Rm, hB0, balanceWith_mapL_free bundleSort (adjLeft (Y := Y) F bundleSort) u hur,
      ← Matrix.mul_assoc, hsrc]
  have h1 : ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := F) bundleSort Y) * (u ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (u ⊗ₖ (1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ)) *
        ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ unitIns (F := F) bundleSort Y) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have h5 : V * ((1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) ⊗ₖ u) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ u) *
        (unitIns (F := F) bundleSort Y ⊗ₖ (1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ))ᴴ := by
    rw [hV, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  calc V * Rm * ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := F) bundleSort Y) * (u ⊗ₖ (1 : Matrix Y Y ℂ))
      = V * (Ru * B0 * ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ unitIns (F := F) bundleSort Y)) := by
        rw [h2, hRu]; simp only [Matrix.mul_assoc]; rw [h1]
    _ = V * (Ru * B0 * S) := by
        rw [Matrix.mul_assoc Ru B0, Matrix.mul_assoc Ru B0, hB0, balance_unitIns_eq hM]
    _ = V * (((1 : Matrix (F.Tup bundleSort × Y) (F.Tup bundleSort × Y) ℂ) ⊗ₖ u) *
          balanceWith bundleSort (adjRight F bundleSort P) (listLeft F bundleSort) * S') := by
        rw [h2, hRu, hpass]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ u) *
          ((unitIns (F := F) bundleSort Y ⊗ₖ (1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ))ᴴ *
            balanceWith bundleSort (adjRight F bundleSort P) (listLeft F bundleSort) * S') := by
        rw [Matrix.mul_assoc _ (balanceWith _ _ _), ← Matrix.mul_assoc V, h5]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [unitIns_adj_balance hM P]

end Generic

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
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **The lifted unit passes the legs** (Lemma 15.58, by (L2)): for the lift `u : 𝒪 → X̲` of the unit vector of the
object, `R̲_{X,T} (u ⊗ 1) = (1 ⊗ u) c_T`, `c_T` the passage of `𝒪` through the string `T`. -/
theorem bundlePass_liftedVector (u : Matrix B.L ((shoreFamily M).Tup bundleSort) ℂ)
    (hu : IsLiftedVector B.base (B.X.inclᴴ *ᵥ fun _ => 1) u) (T : List Bool) :
    bundlePassB M xfer roots conj keep positive d B T * (u ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ u) *
        (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have h39 := Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC bundleSort hpc
  have hpass : LiftedVectorPasses B.base u T := liftedVectorPasses_gradeZero xfer conj keep hpc h39 B.base T u hu
  unfold LiftedVectorPasses at hpass
  have hcorner := free_corner bundleSort ((shoreKindCharts M).strCarrier T) B.base.Λ.bim.isRightActionOf (B.base.R T)
    (B.base.isPass T).1 (B.base.isPass T).2.1
  have hb : bundlePass B.base T =
      (unitIns (F := shoreFamily M) bundleSort (strType q T) ⊗ₖ (1 : Matrix B.L B.L ℂ))ᴴ *
        (show Matrix (((shoreFamily M).Tup bundleSort × strType q T) × B.L) (B.L × ((shoreFamily M).Tup bundleSort × strType q T)) ℂ
          from B.base.R T) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q T)) := by
    unfold bundlePass
    rw [freeL_eq_freeLA hM, freeR_eq_freeRA hM]
    exact hcorner
  exact (congrArg (fun Zm : Matrix (strType q T × B.L) (B.L × strType q T) ℂ =>
      Zm * (u ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) hb).trans
    (freeCorner_liftedVector hM _ B.base.Λ.bim.isRightActionOf (B.base.R T) (B.base.isPass T).1 u
        (fun η => (hu.1 η).2) hpass)

/-- **The passage of a bundle through a leg, applied to `a(α) = u(α)`, is the passage of the coarse classes applied to
`α`**, and the lifted unit `u̲ = u(𝟙)` passes the legs: `R̲_{X,T} (u̲ ⊗ t) = t ⊗ u̲`. -/
theorem bundlePass_unit (u : Matrix B.L ((shoreFamily M).Tup bundleSort) ℂ)
    (hu : IsLiftedVector B.base (B.X.inclᴴ *ᵥ fun _ => 1) u) (T : List Bool) :
    (∀ (α : (shoreFamily M).Tup bundleSort → ℂ) (t : strType q T → ℂ),
      bundlePassB M xfer roots conj keep positive d B T *ᵥ (fun p => (u *ᵥ α) p.1 * t p.2) =
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ u) *ᵥ
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort *ᵥ fun p => α p.1 * t p.2)) ∧
    ∀ t : strType q T → ℂ,
      bundlePassB M xfer roots conj keep positive d B T *ᵥ (fun p => (u *ᵥ fun _ => 1) p.1 * t p.2) =
        fun p => t p.1 * (u *ᵥ fun _ => 1) p.2 :=
  ⟨fun α t => unitMap_pass _ u _ (bundlePass_liftedVector M xfer roots conj keep positive d B u hu T) α t,
    fun t => unit_pass_of_lift _ u _ (bundlePass_liftedVector M xfer roots conj keep positive d B u hu T)
      (framePassage_unitAcross _ _ _) t⟩

end SymPlGH.Paper.Section15Steps
