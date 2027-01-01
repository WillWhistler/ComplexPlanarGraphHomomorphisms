module

public import SymPlGH.Paper.Section15StepsBundlesPairEqual
public import SymPlGH.Paper.Section15StepsBundlesUnitObject
public import SymPlGH.Paper.Section15StepsBundlesProductNatural
public import SymPlGH.Paper.Section15StepsBundlesProductPass
public import SymPlGH.Paper.Section15StepsLiftsOnePlaceCross
public import SymPlGH.Paper.Section15StepsLiftsLiftedUnitProductVec
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsCore
public import SymPlGH.Paper.Section15BundlesProductsRealisable
public import SymPlGH.Core.SupportedFrobeniusProduct
public import SymPlGH.Paper.Section15StepsLiftsProductLaws

/-!
# Section 15.11, Lemma 15.58 ((11c) Equal labels, and products)

* `bundlePass_productMap`: (15.abstractpass) for a bundled map `m̲ = m^♮ U^*` and the passages through the legs;
* `bundle_oneCross_isLift`: at one place `c_{X,Y}` is the lift of the passage of `X` through `Y` of Step 9;
* `bundleProduct_symm`: `m̲ R̲_{X,X} = m̲` when `m` is unchanged by the passage of `X` through itself;
* `IsLiftOf.smul'`: lifts are linear; `bundleTau_natural_smul`, `bundleUnit_passes_smul`: the passages for nonzero
  multiples of maps of `𝔉₀`;
* `bundleLongTau_juxt`: every further list passes the bundle of `X ⊗ Y` factor by factor;
* `bundleCodePass_productMap`, `bundleUnitVec_codePass`: (15.abstractpass) for the passage of the bundle through a
  coarse label wire;
* `unitLaw_insertLeft`, `unitLaw_insertRight`, `unitMap_actions`, `bundleProduct_unit_actions`: the two actions of `α`
  on the bundle are the multiplications by `α · u̲`;
* `Corner.equalLabels_lemma`: **Lemma 15.58**.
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
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker ComplexOrder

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- The algebra of `m̲ R̲_{X,X} = m̲`: from `U^* U = 1`, `U U^* = E`, `R E = E R = c` and `m^♮ (U^* c U) = m^♮`. -/
theorem productMap_symm_core {L W : Type} [Fintype L] [DecidableEq L] [Fintype W] [DecidableEq W] {Lx : Type}
    [Fintype Lx] {U : Matrix L W ℂ} {E R c : Matrix L L ℂ} {ml : Matrix Lx W ℂ} (hU : Uᴴ * U = 1) (hE : U * Uᴴ = E)
    (h1 : R * E = c) (h2 : E * R = c) (h : ml * (Uᴴ * c * U) = ml) : (ml * Uᴴ) * R = ml * Uᴴ := by
  have hUE : Uᴴ * E = Uᴴ := by rw [← hE, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hcE : c * E = c := by
    rw [← h1, Matrix.mul_assoc, ← hE, show U * Uᴴ * (U * Uᴴ) = U * (Uᴴ * U) * Uᴴ by simp only [Matrix.mul_assoc], hU,
      Matrix.mul_one]
  calc (ml * Uᴴ) * R = ml * ((Uᴴ * E) * R) := by rw [hUE, Matrix.mul_assoc]
    _ = ml * (Uᴴ * c) := by rw [Matrix.mul_assoc Uᴴ, h2]
    _ = ml * (Uᴴ * c * U) * Uᴴ := by
        rw [show ml * (Uᴴ * c * U) * Uᴴ = ml * (Uᴴ * (c * (U * Uᴴ))) by simp only [Matrix.mul_assoc], hE, hcE]
    _ = ml * Uᴴ := by rw [h]

section Hom

variable {F : CodeFamily Bool} (hM : MixedLiteral F) {L : Type} [Fintype L] [DecidableEq L]

include hM in
/-- With the copying product, the right multiplication by `β` is the entrywise product. -/
theorem listRight_mulVec_copy (β α : F.Tup bundleSort → ℂ) :
    listRight F bundleSort β *ᵥ α = fun g => α g * β g := by
  have hm : ∀ z x y : F.Tup bundleSort, F.frameMul bundleSort z (x, y) = if x = z ∧ y = z then 1 else 0 :=
    fun z x y => frameMul_bundleSort hM z x y
  funext g
  simp only [Matrix.mulVec, dotProduct, listRight, rightMulM, Matrix.of_apply, hm]
  rw [Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single g (fun b _ hb => by simp [hb]) (by simp)]
  simp [mul_comm]

include hM in
/-- **A lifted product carrying `u ⊗ u` to `u` is a homomorphism on `a = u`**: from `m̲ (u ⊗_𝒪 u) = u` (`unitPair`) and
`m̲` balanced, `m̲ (a(α) ⊗ a(β)) = a(α β)`. -/
theorem unitMap_hom_of_unitPair {r l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ} (hr : IsRightActionOf bundleSort r)
    (hl : IsLeftActionOf bundleSort l) (mb : Matrix L (L × L) ℂ) (ul : Matrix L (F.Tup bundleSort) ℂ)
    (hπ : mb * balanceWith bundleSort r l = mb)
    (hul : ∀ η, ul * listLeft F bundleSort η = l η * ul ∧ ul * listRight F bundleSort η = r η * ul)
    (h2 : mb * (ul ⊗ₖ (Matrix.of fun x (_ : Unit) => (ul *ᵥ F.frameUnit bundleSort) x)) *
        (Matrix.of fun (p : F.Tup bundleSort × Unit) (η : F.Tup bundleSort) => if p.1 = η then (1 : ℂ) else 0) = ul)
    (α β : F.Tup bundleSort → ℂ) :
    mb *ᵥ (fun p => (ul *ᵥ α) p.1 * (ul *ᵥ β) p.2) = ul *ᵥ fun g => α g * β g := by
  set w := ul *ᵥ F.frameUnit bundleSort with hw
  have hlu : ∀ η : F.Tup bundleSort → ℂ, listLeft F bundleSort η *ᵥ F.frameUnit bundleSort = η := by
    intro η; funext z
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
    exact listLeft_rowSum_eq bundleSort η z
  have hβ : ul *ᵥ β = l β *ᵥ w := by
    rw [hw, Matrix.mulVec_mulVec, ← (hul β).1, ← Matrix.mulVec_mulVec, hlu]
  have hα : r β *ᵥ (ul *ᵥ α) = ul *ᵥ fun g => α g * β g := by
    rw [Matrix.mulVec_mulVec, ← (hul β).2, ← Matrix.mulVec_mulVec, listRight_mulVec_copy hM]
  have e1 : (fun p : L × L => (ul *ᵥ α) p.1 * (ul *ᵥ β) p.2) =
      ((1 : Matrix L L ℂ) ⊗ₖ l β) *ᵥ fun p => (ul *ᵥ α) p.1 * w p.2 := by
    rw [kron_mulVec_prod, Matrix.one_mulVec, hβ]
  have e2 : (fun p : L × L => (ul *ᵥ fun g => α g * β g) p.1 * w p.2) =
      (r β ⊗ₖ (1 : Matrix L L ℂ)) *ᵥ fun p => (ul *ᵥ α) p.1 * w p.2 := by
    rw [kron_mulVec_prod, Matrix.one_mulVec, hα]
  have e3 : mb * ((1 : Matrix L L ℂ) ⊗ₖ l β) = mb * (r β ⊗ₖ (1 : Matrix L L ℂ)) := by
    rw [← hπ, Matrix.mul_assoc, Matrix.mul_assoc, ← balanceWith_balance hr hl β]
  have e4 : (fun p : L × L => (ul *ᵥ fun g => α g * β g) p.1 * w p.2) =
      ((ul ⊗ₖ (Matrix.of fun x (_ : Unit) => w x)) *
        (Matrix.of fun (p : F.Tup bundleSort × Unit) (η : F.Tup bundleSort) => if p.1 = η then (1 : ℂ) else 0)) *ᵥ
        fun g => α g * β g := by
    rw [← Matrix.mulVec_mulVec]
    have e : ((Matrix.of fun (p : F.Tup bundleSort × Unit) (η : F.Tup bundleSort) => if p.1 = η then (1 : ℂ) else 0) *ᵥ
        fun g => α g * β g) = fun p => (fun g => α g * β g) p.1 * (fun _ : Unit => (1 : ℂ)) p.2 := by
      funext ⟨g, u⟩
      simp [Matrix.mulVec, dotProduct]
    rw [e, kron_mulVec_prod ul (Matrix.of fun x (_ : Unit) => w x) (fun g => α g * β g) (fun _ : Unit => (1 : ℂ))]
    funext ⟨x, y⟩
    simp [Matrix.mulVec, dotProduct]
  rw [e1, Matrix.mulVec_mulVec, e3, ← Matrix.mulVec_mulVec, ← e2, e4, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h2]

end Hom

/-- **(15.abstractpass) for a bundled map out of `X ⊗ Y` and the legs**: `R̲_{X',T} (m̲ ⊗ 1) = (1 ⊗ m̲)(R̲_{X,T} ⊗ 1)(1 ⊗ R̲_{Y,T})`,
`m̲ = m^♮ U^*`. -/
theorem bundlePass_productMap (lxfer : LocalToFine D period M.X hl hr)
    (B B' B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)
    {f : Matrix B₁.X.Xo (B.juxt B').X.Xo ℂ} (hf : F0Map (B.juxt B').X B₁.X f) (fl : Matrix B₁.L (B.juxt B').L ℂ)
    (hfl : IsLiftOf (B.juxt B').base B₁.base f fl) (T : List Bool) :
    bundlePassB M xfer roots conj keep positive d B₁ T * ((fl * Uᴴ) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (fl * Uᴴ)) *
        successivePass (bundlePassB M xfer roots conj keep positive d B T)
          (bundlePassB M xfer roots conj keep positive d B' T) := by
  have hBL := bundles_lemma M xfer roots conj keep positive d hpc lxfer
  have hM := shoreFamily_mixedLiteral (M := M)
  exact productMap_pass hU.1 (bundlePassB_juxt M xfer roots conj keep positive d B B' hU T)
    (bundlePass_unitary hM (B.juxt B').base T).2
    (successivePass_adj_mul (bundlePass_unitary hM B.base T).1 (bundlePass_unitary hM B'.base T).1)
    _ fl ((hBL.1 (B.juxt B')).1.2.2.2.2 B₁.X B₁.base f fl hf hfl T)

/-- **At one place `c_{X,Y}` is the lift of the passage of `X` through `Y` of Step 9** (Lemma 15.58), for two bundles:
`V^* c_{X,Y} U` is a lift of the passage `X.cross Y` between `X ⊗ Y` and `Y ⊗ X`. -/
theorem bundle_oneCross_isLift (lxfer : LocalToFine D period M.X hl hr)
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ} {V : Matrix (B'.L × B.L) (B'.juxt B).L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)
    (hV : IsProductLift B'.base B.base (B'.juxt B).base (1 : Matrix (B'.X.Xo × B.X.Xo) (B'.X.Xo × B.X.Xo) ℂ) V) :
    IsLiftOf (B.juxt B').base (B'.juxt B).base
      ((1 : Matrix (B'.X.Xo × B.X.Xo) (B'.X.Xo × B.X.Xo) ℂ)ᴴ * B.X.cross B'.X *
        (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ))
      (Vᴴ * bundleOneCross M xfer roots conj keep positive d B B' * U) := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  exact Corner.bothSides_liftCross_isLift M xfer roots conj keep positive d hR hC lxfer hpc B.base B'.base
    (B.juxt B').base (B'.juxt B).base (B.juxt_isJuxt B') (B'.juxt_isJuxt B) hU hV

/-- **A bundled product that is unchanged by the passage of its object through itself is unchanged by `R̲_{X,X}`**:
if `m (c_{X,X}) = m` then `m̲ R̲_{X,X} = m̲`, `m̲ = m^♮ U^*` (Lemma 15.58, by the statement in italics and because
`R̲_{X,X}` restricted to `π_=` is `c_{X,X}`). -/
theorem bundleProduct_symm (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (ml : Matrix B.L (B.juxt B).L ℂ)
    (hml : IsLiftOf (B.juxt B).base B.base m ml) (hsym : m * (B.X.cross B.X) = m) :
    (ml * Uᴴ) * bundleCross M xfer roots conj keep positive d B B = ml * Uᴴ := by
  have hc := bundle_oneCross_isLift M xfer roots conj keep positive d hpc lxfer B B hU hU
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hc
  have hcomp := isLiftOf_comp_of hc hml
  rw [hsym] at hcomp
  have huniq : ml * (Uᴴ * bundleOneCross M xfer roots conj keep positive d B B * U) = ml :=
    isLiftOf_unique hpc hcomp hml
  obtain ⟨hb1, hb2⟩ := Corner.bundleCross_equalLabels M xfer roots conj keep positive d B B lxfer
  exact productMap_symm_core hU.1 hU.2.1 hb1 hb2 huniq

theorem mul_adj_mul_range {A L W : Type} [Fintype L] [Fintype W] [DecidableEq W] (ml : Matrix A W ℂ)
    (U : Matrix L W ℂ) (E : Matrix L L ℂ) (hU : Uᴴ * U = 1) (hE : U * Uᴴ = E) : ml * Uᴴ * E = ml * Uᴴ := by
  rw [Matrix.mul_assoc, ← hE, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

/-- **The map `a = u^♮ : 𝒪 → X̲` is a homomorphism for the entrywise product of `𝒪` and for `m̲`** (Lemma 15.58): for a
product `m : X ⊗ X → X` with unit `u` (the unit laws `m (u ⊗ 1) = 1 = m (1 ⊗ u)` through the juxtapositions with the unit
object), `m̲ (a(α) ⊗ a(β)) = a(α β)`, `m̲ = m^♮ U^*`, `a = f̲ u_∅`. -/
theorem bundleProduct_unit_hom (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m))
    (ml : Matrix B.L (B.juxt B).L ℂ) (hml : IsLiftOf (B.juxt B).base B.base m ml)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u))
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl)
    (hleft : m * (u ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) =
      Matrix.of fun (x : B.X.Xo) (p : (unitBundle M xfer roots conj keep positive d hpc).X.Xo × B.X.Xo) =>
        if p.2 = x then (1 : ℂ) else 0)
    (hright : m * ((1 : Matrix B.X.Xo B.X.Xo ℂ) ⊗ₖ u) =
      Matrix.of fun (x : B.X.Xo) (p : B.X.Xo × (unitBundle M xfer roots conj keep positive d hpc).X.Xo) =>
        if p.1 = x then (1 : ℂ) else 0)
    (α β : (shoreFamily M).Tup bundleSort → ℂ) :
    (ml * Uᴴ) *ᵥ (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 *
        ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ β) p.2) =
      (fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun g => α g * β g := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hu0 := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hul := liftedVector_of_lift hfl hu0
  set v0 := (unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => (1 : ℂ) with hv0
  set v := u *ᵥ v0 with hv
  have : Subsingleton (unitBundle M xfer roots conj keep positive d hpc).X.Xo :=
    inferInstanceAs (Subsingleton Unit)
  have hv0' : v0 = fun _ => 1 := unitRange_incl_ones M xfer roots conj keep positive d hpc
  have hf1 : m *ᵥ (fun p : B.X.Xo × B.X.Xo => v p.1 * v p.2) = v := by
    have e : (fun p : B.X.Xo × B.X.Xo => v p.1 * v p.2) =
        (u ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) *ᵥ fun p => v0 p.1 * v p.2 := by
      rw [kron_mulVec_prod, Matrix.one_mulVec]
    rw [e, Matrix.mulVec_mulVec, hleft, hv0']
    funext x
    have e0 : (unitBundle M xfer roots conj keep positive d hpc).X.Xo := ()
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, one_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single e0 (fun b _ hb => absurd (Subsingleton.elim b e0) hb) (by simp)]
  have hj1 : (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ)ᴴ *ᵥ (fun p : B.X.Xo × B.X.Xo => v p.1 * v p.2) =
      fun p => v p.1 * v p.2 := by
    rw [conjTranspose_one, Matrix.one_mulVec]
  have h2 := liftedProduct_unit_vec hpc B.base (B.juxt B).base 1 U m ml hU hml v _ hf1 hj1 _ hul
  have hπ : ml * Uᴴ * bundleEqualBal M xfer roots conj keep positive d B B = ml * Uᴴ := by
    exact mul_adj_mul_range ml U _ hU.1 hU.2.1
  refine unitMap_hom_of_unitPair hM B.base.Λ.bim.isRightActionOf B.base.Λ.bim.isLeftActionOf (ml * Uᴴ) _ hπ
    hul.1 ?_ α β
  unfold unitPair at h2
  rw [← Matrix.mul_assoc] at h2
  exact h2

/-- **Lifts are linear**: `c f^♮` is a lift of `c f`. -/
theorem IsLiftOf.smul' {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
      (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX} {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'}
    {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} (h : IsLiftOf Y Y' f fl) (c : ℂ) :
    IsLiftOf Y Y' (c • f) (c • fl) := by
  obtain ⟨hb, h1, h2⟩ := h
  refine ⟨fun η => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, (hb η).2]
  · rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, h1]
  · rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, h2]

section Tau

variable {hpc}

include xfer roots conj keep positive d in
/-- **The further lists pass the bundle of `X ⊗ Y` factor by factor** (Lemma 15.58), for every further list `ℛ`:
`(τ_X ⊗ 1)(1 ⊗ τ_Y)(1 ⊗ U) = (U ⊗ 1) τ_{X⊗Y}`. -/
theorem bundleLongTau_juxt (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)
    {Pt : ℕ} (t : Fin (Pt + 1) → Bool) :
    CommutesPass (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc (B.juxt B').X)
        (B.juxt B').i)
      (successiveCarrierPassage (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i)
        (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B'.X) B'.i)) U := by
  have H : ∀ Bx : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc,
      CommutesPass (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc Bx.X) Bx.i)
        (longStrPass (shoreKindCharts M) bundleSort t (realPow (wordLen Bx.X.word)))
        (realOf (bundleJ M xfer roots conj keep positive d (hpc := hpc)) Bx.base) := fun Bx =>
    (longTau_intertwines M xfer roots conj keep positive d bundleSort t hpc Bx.X
      (longerHostHyps M xfer roots conj keep positive d bundleSort hpc Bx.X) Bx.base Bx.i Bx.hi Bx.hii rfl).symm
  have hτ := fun (Bx : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) =>
    longer_tau_unitary M xfer roots conj keep positive d bundleSort t
      ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc Bx.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc Bx.X) Bx.i Bx.hi Bx.hii
  have hK : CommutesPass (successiveCarrierPassage
        (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i)
        (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B'.X) B'.i))
      (longStrPass (shoreKindCharts M) bundleSort t (realPow (wordLen (B.juxt B').X.word)))
      (bundleJuxtK M xfer roots conj keep positive d B B') :=
    CommutesPass.passComp (CommutesPass.passKron (H B) (H B'))
      (strConcatTo_longStrPass (shoreKindCharts M) bundleSort t _ _ _ _)
  have hS := successiveCarrierPassage_unitary
    (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i)
    (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B'.X) B'.i)
    (hτ B).2 (hτ B).1 (hτ B').2 (hτ B').1
  have hν : (((placeScale pair B.X.word * placeScale pair B'.X.word : ℝ) : ℂ)) ≠ 0 := by
    have h1 := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii).1.1
    have h2 := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B'.X B'.i B'.hi B'.hii).1.1
    exact Complex.ofReal_ne_zero.mpr (mul_pos h1 h2).ne'
  exact commutesPass_of_realised _ U _ _ _ _ _ hν hK (H (B.juxt B'))
    (bundleReal_juxt M xfer roots conj keep positive d B B' hU).symm
    (bundleReal_juxt_gram M xfer roots conj keep positive d B B' hU) hU.1 (hτ (B.juxt B')).2 hS.1

end Tau

/-- **The lift of a nonzero multiple of a map of `𝔉₀` commutes with the passages of a coarse label wire**:
`τ_b(X₁) (1 ⊗ f̲) = (f̲ ⊗ 1) τ_b(X)` when `c f` is a map of `𝔉₀` for some `c ≠ 0`. -/
theorem bundleTau_natural_smul {B B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc} {f : Matrix B₁.X.Xo B.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map B.X B₁.X (c • f)) (fl : Matrix B₁.L B.L ℂ) (hfl : IsLiftOf B.base B₁.base f fl)
    (b : Bool) :
    bundleTau M xfer roots conj keep positive d hpc B₁.X B₁.i b *
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ fl) =
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
        bundleTau M xfer roots conj keep positive d hpc B.X B.i b := by
  obtain ⟨c, hc, hcf⟩ := hf
  have k := bundleTau_natural M xfer roots conj keep positive d hpc B.X B₁.X B.i B.hi B.hii B₁.i B₁.hi B₁.hii hcf
    (c • fl) (hfl.smul' M c) b
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ hc k

/-- **(15.abstractpass) for the bundled product and the passage of the bundle through a coarse label wire**:
for `c_b = τ_b^*`, `c_b (m̲ ⊗ 1) = (1 ⊗ m̲)(c_b ⊗ 1)(1 ⊗ c_b)`, `m̲ = m^♮ U^*`. -/
theorem bundleCodePass_productMap
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (hm : ∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m))
    (ml : Matrix B.L (B.juxt B).L ℂ) (hml : IsLiftOf (B.juxt B).base B.base m ml) (b : Bool) :
    bundleCodePass M xfer roots conj keep positive d hpc B b *
        ((ml * Uᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (ml * Uᴴ)) *
        successivePass (bundleCodePass M xfer roots conj keep positive d hpc B b)
          (bundleCodePass M xfer roots conj keep positive d hpc B b) := by
  have hτ := fun (Bx : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) =>
    longer_tau_unitary M xfer roots conj keep positive d bundleSort ![b]
      ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc Bx.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort ![b] hpc Bx.X) Bx.i Bx.hi Bx.hii
  have hn := bundleTau_natural_smul M xfer roots conj keep positive d hpc hm ml hml b
  set τB := bundleTau M xfer roots conj keep positive d hpc B.X B.i b with hτB
  set τJ := bundleTau M xfer roots conj keep positive d hpc (B.juxt B).X (B.juxt B).i b with hτJ
  have hB : τB * τBᴴ = 1 ∧ τBᴴ * τB = 1 := hτ B
  have hJ : τJ * τJᴴ = 1 ∧ τJᴴ * τJ = 1 := hτ (B.juxt B)
  have hm' : τBᴴ * (ml ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ ml) * τJᴴ := by
    calc τBᴴ * (ml ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ))
        = τBᴴ * ((ml ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) * τJ * τJᴴ) := by
          rw [Matrix.mul_assoc _ τJ, hJ.1, Matrix.mul_one]
      _ = τBᴴ * τB * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ ml) * τJᴴ := by
          rw [← hn]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB.2, Matrix.one_mul]
  have hj : CommutesPass τJ (successiveCarrierPassage τB τB) U :=
    bundleLongTau_juxt M xfer roots conj keep positive d B B hU (Pt := 0) ![b]
  have hS := successiveCarrierPassage_unitary τB τB hB.2 hB.1 hB.2 hB.1
  have hZ : ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ U) * τJᴴ =
      successivePass τBᴴ τBᴴ * (U ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) := by
    rw [successivePass_eq_cable, ← successiveCarrierPassage_adjoint]
    exact commutesPass_adj_of_unitary _ _ U hj hJ.1 hS.1
  have hP : τJᴴ * τJᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hJ.2
  have hPp := successivePass_adj_mul (cX := τBᴴ) (cY := τBᴴ) (by rw [Matrix.conjTranspose_conjTranspose]; exact hB.1)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact hB.1)
  exact productMap_pass hU.1 hZ hP hPp _ ml hm'

/-- **The bundled unit passes a coarse label wire** (15.abstractpass): for `c_b = τ_b^*`, `c_b (u̲ ⊗ y) = y ⊗ u̲`,
`u̲ = a(𝟙)`, `a = f̲ u_∅`. -/
theorem bundleUnitVec_codePass (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u))
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl) (b : Bool)
    (y : (shoreFamily M).Tup ![b] → ℂ) :
    bundleCodePass M xfer roots conj keep positive d hpc B b *ᵥ
        (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) p.1 * y p.2) =
      fun p => y p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) p.2 := by
  set u0 := unitBundleLift M xfer roots conj keep positive d hpc with hu0
  set τB := bundleTau M xfer roots conj keep positive d hpc B.X B.i b with hτB
  have hB : τB * τBᴴ = 1 ∧ τBᴴ * τB = 1 :=
    longer_tau_unitary M xfer roots conj keep positive d bundleSort ![b]
      ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort ![b] hpc B.X) B.i B.hi B.hii
  have hn := bundleTau_natural_smul M xfer roots conj keep positive d hpc hu fl hfl b
  have h0 : bundleTau M xfer roots conj keep positive d hpc (unitBundle M xfer roots conj keep positive d hpc).X
      (unitBundle M xfer roots conj keep positive d hpc).i b *
      ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ u0) =
      (u0 ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
        (shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) ![b] := by
    have hτ := bundleTau_eq_framePassage M xfer roots conj keep positive d
      (unitBundle M xfer roots conj keep positive d hpc) (Pt := 0) ![b]
    exact (congrArg (fun Zm => Zm * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ u0))
      hτ).trans (framePassage_natural_of_hom (unitLift_hom M xfer roots conj keep positive d hpc lxfer) ![b]).symm
  have ha : τB * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * u0)) =
      ((fl * u0) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
        (shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) ![b] := by
    rw [show ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * u0)) =
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ fl) *
          ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ u0) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hn, Matrix.mul_assoc, h0, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hv : τB *ᵥ (fun p => y p.1 * ((fl * u0) *ᵥ fun _ => (1 : ℂ)) p.2) =
      fun p => ((fl * u0) *ᵥ fun _ => (1 : ℂ)) p.1 * y p.2 := by
    have e1 : (fun p : (shoreFamily M).Tup ![b] × B.L => y p.1 * ((fl * u0) *ᵥ fun _ => (1 : ℂ)) p.2) =
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * u0)) *ᵥ
          fun p => y p.1 * (fun _ => (1 : ℂ)) p.2 := by
      have k := kron_mulVec_prod (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) (fl * u0) y
        (fun _ => (1 : ℂ))
      rw [Matrix.one_mulVec] at k
      exact k.symm
    have e2 := framePassage_tupCarrier_ones_vec (shoreFamily M) bundleSort ![b] y
    rw [e1, Matrix.mulVec_mulVec, ha, ← Matrix.mulVec_mulVec]
    rw [show (fun p : (shoreFamily M).Tup ![b] × (shoreFamily M).Tup bundleSort => y p.1 * (fun _ => (1 : ℂ)) p.2) =
      fun p => y p.1 * 1 from rfl, e2, show (fun p : (shoreFamily M).Tup bundleSort × (shoreFamily M).Tup ![b] =>
        1 * y p.2) = fun p => (fun _ => (1 : ℂ)) p.1 * y p.2 from rfl]
    have k := kron_mulVec_prod (fl * u0) (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)
      (fun _ => (1 : ℂ)) y
    rw [Matrix.one_mulVec] at k
    exact k
  show τBᴴ *ᵥ _ = _
  rw [← hv, Matrix.mulVec_mulVec, hB.2, Matrix.one_mulVec]

/-- A product vector with a scaled first factor is the scaled product vector. -/
theorem pairVec_smul_left {A B : Type} (c : ℂ) (v : A → ℂ) (t : B → ℂ) :
    (fun p : A × B => (c • v) p.1 * t p.2) = c • fun p => v p.1 * t p.2 := by
  funext p; simp [mul_assoc]

/-- A product vector with a scaled second factor is the scaled product vector. -/
theorem pairVec_smul_right {A B : Type} (c : ℂ) (t : A → ℂ) (v : B → ℂ) :
    (fun p : A × B => t p.1 * (c • v) p.2) = c • fun p => t p.1 * v p.2 := by
  funext p; simp [mul_left_comm]

/-- **The bundled unit passes the legs and the bundles, for a nonzero multiple of a map of `𝔉₀`** (Lemma 15.58):
the statements of `bundleUnit_passes` when `c u` is a map of `𝔉₀` for some `c ≠ 0`. -/
theorem bundleUnit_passes_smul (lxfer : LocalToFine D period M.X hl hr)
    (B Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • f))
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base f fl) :
    (∀ (T : List Bool) (α : (shoreFamily M).Tup bundleSort → ℂ) (t : strType q T → ℂ),
      bundlePassB M xfer roots conj keep positive d B T *ᵥ
          (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * t p.2) =
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *ᵥ
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort *ᵥ fun p => α p.1 * t p.2)) ∧
    (∀ (T : List Bool) (t : strType q T → ℂ),
      bundlePassB M xfer roots conj keep positive d B T *ᵥ
          (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) p.1 * t p.2) =
        fun p => t p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) p.2) ∧
    ∀ y : Z.L → ℂ,
      bundleCross M xfer roots conj keep positive d B Z *ᵥ
          (fun q => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) q.1 * y q.2) =
        fun q => y q.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) q.2 := by
  obtain ⟨c, hc, hcf⟩ := hf
  obtain ⟨k1, k2, k3⟩ := bundleUnit_passes M xfer roots conj keep positive d hpc lxfer B Z hcf (c • fl) (hfl.smul' M c)
  refine ⟨fun T α t => ?_, fun T t => ?_, fun y => ?_⟩
  · have k := k1 T α t
    simp only [Matrix.smul_mul, Matrix.smul_mulVec, pairVec_smul_left, Matrix.mulVec_smul,
      Matrix.kronecker_smul] at k
    exact smul_right_injective _ hc k
  · have k := k2 T t
    simp only [Matrix.smul_mul, Matrix.smul_mulVec, pairVec_smul_left, pairVec_smul_right,
      Matrix.mulVec_smul] at k
    exact smul_right_injective _ hc k
  · have k := k3 y
    simp only [Matrix.smul_mul, Matrix.smul_mulVec, pairVec_smul_left, pairVec_smul_right,
      Matrix.mulVec_smul] at k
    exact smul_right_injective _ hc k

/-- The adjoint of a map carrying the right action to the right action on the second factor:
`U^* (1 ⊗ r_P(θ)) = r_2(θ) U^*`. -/
theorem adjoint_carries_right_pair {N : ℕ} {sort : Fin N → Bool} {L₂ B : Type} [Fintype L₂] [DecidableEq L₂]
    [Fintype B] [DecidableEq B]
    (BP : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) B)
    (B2 : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L₂)
    (U : Matrix (B × B) L₂ ℂ) (hU : ∀ η, U * B2.r η = ((1 : Matrix B B ℂ) ⊗ₖ BP.r η) * U)
    (θ : CodeFamily.Tup (shoreFamily M) sort → ℂ) :
    Uᴴ * ((1 : Matrix B B ℂ) ⊗ₖ BP.r θ) = B2.r θ * Uᴴ := by
  obtain ⟨η, hη⟩ := listLeft_star (shoreFamily M) sort θ
  have h' : (listLeft (shoreFamily M) sort η)ᴴ = listLeft (shoreFamily M) sort θ := by
    have := congrArg conjTranspose hη
    rw [conjTranspose_conjTranspose] at this
    exact this.symm
  have eP : (BP.r η)ᴴ = BP.r θ := BP.r_adj η θ h'
  have e2 : (B2.r η)ᴴ = B2.r θ := B2.r_adj η θ h'
  have k := congrArg conjTranspose (hU η)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, eP, e2] at k
  exact k.symm

/-- **A unit from the unit object as a unit vector**: from `m (u ⊗ 1) = 1` through the juxtaposition with the unit
object, `m (w ⊗ 1) = 1` for the vector `w = u(𝟙)`. -/
theorem unitLaw_insertLeft {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] (e0 : E)
    (hE : ∀ e : E, e = e0) (m : Matrix X (X × X) ℂ) (u : Matrix X E ℂ)
    (h : m * (u ⊗ₖ (1 : Matrix X X ℂ)) = Matrix.of fun (x : X) (p : E × X) => if p.2 = x then (1 : ℂ) else 0) :
    m * insertLeftUnit (Matrix.of fun x (_ : Unit) => (u *ᵥ fun _ => (1 : ℂ)) x) = 1 := by
  have hs : ∀ g : E → ℂ, ∑ e, g e = g e0 := fun g => by
    rw [Finset.sum_eq_single e0 (fun b _ hb => absurd (hE b) hb) (by simp)]
  ext x i
  have k := congrFun (congrFun h x) (e0, i)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Fintype.sum_prod_type] at k
  simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.mulVec, dotProduct, mul_one, id]
  rw [show (if x = i then (1 : ℂ) else 0) = if i = x then 1 else 0 by
    by_cases hxi : x = i <;> simp [hxi, eq_comm], ← k]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hs]

/-- **A unit from the unit object as a unit vector, on the right**: from `m (1 ⊗ u) = 1`, `m (1 ⊗ w) = 1` for
`w = u(𝟙)`. -/
theorem unitLaw_insertRight {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] (e0 : E)
    (hE : ∀ e : E, e = e0) (m : Matrix X (X × X) ℂ) (u : Matrix X E ℂ)
    (h : m * ((1 : Matrix X X ℂ) ⊗ₖ u) = Matrix.of fun (x : X) (p : X × E) => if p.1 = x then (1 : ℂ) else 0) :
    m * insertRightUnit (Matrix.of fun x (_ : Unit) => (u *ᵥ fun _ => (1 : ℂ)) x) = 1 := by
  have hs : ∀ g : E → ℂ, ∑ e, g e = g e0 := fun g => by
    rw [Finset.sum_eq_single e0 (fun b _ hb => absurd (hE b) hb) (by simp)]
  ext x i
  have k := congrFun (congrFun h x) (i, e0)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Fintype.sum_prod_type] at k
  simp only [Matrix.mul_apply, insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.mulVec, dotProduct, mul_one, id]
  rw [show (if x = i then (1 : ℂ) else 0) = if i = x then 1 else 0 by
    by_cases hxi : x = i <;> simp [hxi, eq_comm], ← k]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hs]

/-- The insertion of a unit vector after the input, applied to a vector: `(1 ⊗ v)(x) = x ⊗ v`. -/
theorem insertRightUnit_mulVec_vec {X : Type} [Fintype X] [DecidableEq X] (v x : X → ℂ) :
    insertRightUnit (Matrix.of fun y (_ : Unit) => v y) *ᵥ x = fun p => x p.1 * v p.2 := by
  funext ⟨a, b⟩
  simp [insertRightUnit, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

/-- The insertion of a unit vector before the input, applied to a vector: `(v ⊗ 1)(x) = v ⊗ x`. -/
theorem insertLeftUnit_mulVec_vec {X : Type} [Fintype X] [DecidableEq X] (v x : X → ℂ) :
    insertLeftUnit (Matrix.of fun y (_ : Unit) => v y) *ᵥ x = fun p => v p.1 * x p.2 := by
  funext ⟨a, b⟩
  simp [insertLeftUnit, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]

section Actions

variable {F : CodeFamily Bool} {L L₂ : Type} [Fintype L] [DecidableEq L] [Fintype L₂] [DecidableEq L₂]

/-- **The two actions of `α` on a bundle are the multiplications by `α · u̲`** (Lemma 15.58): for a bundled product
`m̲ = m^♮ U^*` that is a map of bimodules on the equal-label part, with the unit laws `m̲ (u̲ ⊗ x) = x = m̲ (x ⊗ u̲)`, and
a map `a` of bimodules out of the list algebra with `a(𝟙) = u̲`, `m̲ (a(α) ⊗ x) = α · x` and `m̲ (x ⊗ a(α)) = x · α`. -/
theorem unitMap_actions {N : ℕ} {sort : Fin N → Bool} {r l : (F.Tup sort → ℂ) → Matrix L L ℂ}
    {r₂ l₂ : (F.Tup sort → ℂ) → Matrix L₂ L₂ ℂ} (ml : Matrix L L₂ ℂ) (U : Matrix (L × L) L₂ ℂ)
    (hUl : ∀ η, Uᴴ * (l η ⊗ₖ (1 : Matrix L L ℂ)) = l₂ η * Uᴴ)
    (hUr : ∀ η, Uᴴ * ((1 : Matrix L L ℂ) ⊗ₖ r η) = r₂ η * Uᴴ)
    (hml : ∀ η, ml * l₂ η = l η * ml ∧ ml * r₂ η = r η * ml) (ul : Matrix L (F.Tup sort) ℂ)
    (hul : ∀ η, ul * listLeft F sort η = l η * ul ∧ ul * listRight F sort η = r η * ul)
    (hL : ∀ x : L → ℂ, (ml * Uᴴ) *ᵥ (fun p => (ul *ᵥ F.frameUnit sort) p.1 * x p.2) = x)
    (hR : ∀ x : L → ℂ, (ml * Uᴴ) *ᵥ (fun p => x p.1 * (ul *ᵥ F.frameUnit sort) p.2) = x)
    (α : F.Tup sort → ℂ) (x : L → ℂ) :
    (ml * Uᴴ) *ᵥ (fun p => (ul *ᵥ α) p.1 * x p.2) = l α *ᵥ x ∧
      (ml * Uᴴ) *ᵥ (fun p => x p.1 * (ul *ᵥ α) p.2) = r α *ᵥ x := by
  have hlu : listLeft F sort α *ᵥ F.frameUnit sort = α := by
    funext z
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
    exact listLeft_rowSum_eq sort α z
  have hru : listRight F sort α *ᵥ F.frameUnit sort = α := by
    funext z
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
    exact listRight_rowSum sort α z
  have haL : ul *ᵥ α = l α *ᵥ (ul *ᵥ F.frameUnit sort) := by
    rw [Matrix.mulVec_mulVec, ← (hul α).1, ← Matrix.mulVec_mulVec, hlu]
  have haR : ul *ᵥ α = r α *ᵥ (ul *ᵥ F.frameUnit sort) := by
    rw [Matrix.mulVec_mulVec, ← (hul α).2, ← Matrix.mulVec_mulVec, hru]
  have hmL : ml * Uᴴ * (l α ⊗ₖ (1 : Matrix L L ℂ)) = l α * (ml * Uᴴ) := by
    rw [Matrix.mul_assoc, hUl, ← Matrix.mul_assoc, (hml α).1, Matrix.mul_assoc]
  have hmR : ml * Uᴴ * ((1 : Matrix L L ℂ) ⊗ₖ r α) = r α * (ml * Uᴴ) := by
    rw [Matrix.mul_assoc, hUr, ← Matrix.mul_assoc, (hml α).2, Matrix.mul_assoc]
  constructor
  · have e : (fun p : L × L => (ul *ᵥ α) p.1 * x p.2) =
        (l α ⊗ₖ (1 : Matrix L L ℂ)) *ᵥ fun p => (ul *ᵥ F.frameUnit sort) p.1 * x p.2 := by
      rw [kron_mulVec_prod, Matrix.one_mulVec, haL]
    rw [e, Matrix.mulVec_mulVec, hmL, ← Matrix.mulVec_mulVec, hL]
  · have e : (fun p : L × L => x p.1 * (ul *ᵥ α) p.2) =
        ((1 : Matrix L L ℂ) ⊗ₖ r α) *ᵥ fun p => x p.1 * (ul *ᵥ F.frameUnit sort) p.2 := by
      rw [kron_mulVec_prod, Matrix.one_mulVec, haR]
    rw [e, Matrix.mulVec_mulVec, hmR, ← Matrix.mulVec_mulVec, hR]

end Actions

/-- **The two actions of `α` on the bundle are the multiplications by `α · u̲`** (Lemma 15.58): for a product `m` with
the unit `u` (the unit laws `m (u ⊗ 1) = 1 = m (1 ⊗ u)` through the juxtapositions with the unit object), with lifts
`m^♮`, `f̲` and `a = f̲ u_∅`, `m̲ (a(α) ⊗ x) = α · x` and `m̲ (x ⊗ a(α)) = x · α` for every `x` in `X̲`. -/
theorem bundleProduct_unit_actions
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {U : Matrix (B.L × B.L) (B.juxt B).L ℂ}
    (hU : IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ} (ml : Matrix B.L (B.juxt B).L ℂ)
    (hml : IsLiftOf (B.juxt B).base B.base m ml)
    {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl)
    (hleft : m * (u ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) =
      Matrix.of fun (x : B.X.Xo) (p : (unitBundle M xfer roots conj keep positive d hpc).X.Xo × B.X.Xo) =>
        if p.2 = x then (1 : ℂ) else 0)
    (hright : m * ((1 : Matrix B.X.Xo B.X.Xo ℂ) ⊗ₖ u) =
      Matrix.of fun (x : B.X.Xo) (p : B.X.Xo × (unitBundle M xfer roots conj keep positive d hpc).X.Xo) =>
        if p.1 = x then (1 : ℂ) else 0)
    (α : (shoreFamily M).Tup bundleSort → ℂ) (x : B.L → ℂ) :
    (ml * Uᴴ) *ᵥ (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * x p.2) =
        B.base.Λ.bim.l α *ᵥ x ∧
      (ml * Uᴴ) *ᵥ (fun p => x p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.2) =
        B.base.Λ.bim.r α *ᵥ x := by
  have hu0 : IsLiftedVector (unitBundle M xfer roots conj keep positive d hpc).base
      ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => 1)
      (unitBundleLift M xfer roots conj keep positive d hpc) :=
    (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  rw [unitRange_incl_ones M xfer roots conj keep positive d hpc] at hu0
  have hul := liftedVector_of_lift hfl hu0
  have : Subsingleton (unitBundle M xfer roots conj keep positive d hpc).X.Xo :=
    inferInstanceAs (Subsingleton Unit)
  have e0 : (unitBundle M xfer roots conj keep positive d hpc).X.Xo := ()
  have hE : ∀ e : (unitBundle M xfer roots conj keep positive d hpc).X.Xo, e = e0 := fun e => Subsingleton.elim e e0
  have hLw := unitLaw_insertLeft e0 hE m u hleft
  have hRw := unitLaw_insertRight e0 hE m u hright
  have hL0 := liftedProduct_leftUnit hU hml hpc hul hLw
  have hR0 := liftedProduct_rightUnit hU hml hpc hul hRw
  have hLx : ∀ y : B.L → ℂ, (ml * Uᴴ) *ᵥ
      (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) p.1 * y p.2) = y := by
    intro y
    rw [← insertLeftUnit_mulVec_vec, Matrix.mulVec_mulVec]
    exact (congrArg (fun A => A *ᵥ y) hL0).trans (Matrix.one_mulVec y)
  have hRx : ∀ y : B.L → ℂ, (ml * Uᴴ) *ᵥ
      (fun p => y p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) p.2) = y := by
    intro y
    rw [← insertRightUnit_mulVec_vec, Matrix.mulVec_mulVec]
    exact (congrArg (fun A => A *ᵥ y) hR0).trans (Matrix.one_mulVec y)
  exact unitMap_actions ml U (productLift_adj_left hU) (productLift_adj_right hU) (fun η => hml.1 η)
    (fl * unitBundleLift M xfer roots conj keep positive d hpc) hul.1 hLx hRx α x

namespace Corner

/-- **Lemma 15.58 ((11c) Equal labels, and products).** For bundles `X̲`, `Y̲` (the lifts over `𝒪` of objects of grade
zero at the place of `𝒪`):
(i) the part of `X̲ ⊗ Y̲` on which the two pairs of labels are equal, cut by `Δ` in the product of the two lifts over
`𝒪 ⊗ 𝒪'`, is the product `X^♮ ⊗_𝒪 Y^♮` of the two lifts at one place, the range of `π_=`;
(ii) there `R̲_{X,Y}` is the passage `c_{X,Y}` of the two lifts at one place, `R̲_{X,Y} π_= = π'_= R̲_{X,Y} = c_{X,Y}`;
(iii) at one place `c_{X,Y}` is the lift of the passage of `X` through `Y` of Step 9;
(iv) for a product `m : X ⊗ X → X` in `𝔉₀` (a nonzero multiple of a map composed of the named maps) with lift `m^♮`,
the bundled product `m̲ = m^♮ U^*` (`U U^* = π_=`) is realisable, read through the realisations (for every `c` with
`c m` composed of the named maps, `c m̲` is realisable; at `c = 1` this is `m̲` itself); it has the passage equations
(15.abstractpass) `c (m̲ ⊗ 1) = (1 ⊗ m̲)(c ⊗ 1)(1 ⊗ c)` for every passage `c` of the bundle through another bundle,
through a string of legs and through a coarse label wire (`c_b = τ_b^*`); and `m̲ R̲_{X,X} = m̲` when `m` is unchanged
by the passage of `X` through itself;
(v) for a unit `u` in `𝔉₀` from the unit object with lift `f̲`, `a = f̲ u_∅ : 𝒪 → X̲` and the unit `u̲ = a(𝟙)` are
realisable (for every `c` with `c u` composed of the named maps, the same with `c f̲`); `a` commutes with the passages of
the legs, `R̲_{X,T} (a(α) ⊗ t) = (1 ⊗ a)(c_T (α ⊗ t))`, and `u̲` passes the legs, the bundles and the coarse label wires,
`c (u̲ ⊗ y) = y ⊗ u̲`;
(vi) for a product `m` with the unit `u` (the unit laws `m (u ⊗ 1) = 1 = m (1 ⊗ u)` through the juxtapositions with the
unit object), `α ↦ α · u̲ = a(α)` is a homomorphism for the entrywise product of `𝒪` and for `m̲`,
`m̲ (a(α) ⊗ a(β)) = a(α β)`, carrying the unit `𝟙` to the unit `u̲`, and the two actions of `α` on the bundle are the
multiplications by `α · u̲` from the left and from the right, `m̲ (a(α) ⊗ x) = α · x` and `m̲ (x ⊗ a(α)) = x · α`. -/
theorem equalLabels_lemma_core (lxfer : LocalToFine D period M.X hl hr) :
    (∀ B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc,
      (bundlePairIso M xfer roots conj keep positive d B B')ᴴ * bundleEqualCut M xfer roots conj keep positive d B B' *
          bundlePairIso M xfer roots conj keep positive d B B' =
        balanceWith bundleSort B.base.Λ.bim.r B'.base.Λ.bim.l) ∧
    (∀ B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc,
      bundleCross M xfer roots conj keep positive d B B' * bundleEqualBal M xfer roots conj keep positive d B B' =
          bundleOneCross M xfer roots conj keep positive d B B' ∧
        bundleEqualBal M xfer roots conj keep positive d B' B * bundleCross M xfer roots conj keep positive d B B' =
          bundleOneCross M xfer roots conj keep positive d B B') ∧
    (∀ (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) (U : Matrix (B.L × B'.L) (B.juxt B').L ℂ) (V : Matrix (B'.L × B.L) (B'.juxt B).L ℂ),
      IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U →
      IsProductLift B'.base B.base (B'.juxt B).base (1 : Matrix (B'.X.Xo × B.X.Xo) (B'.X.Xo × B.X.Xo) ℂ) V →
      IsLiftOf (B.juxt B').base (B'.juxt B).base
        ((1 : Matrix (B'.X.Xo × B.X.Xo) (B'.X.Xo × B.X.Xo) ℂ)ᴴ * B.X.cross B'.X *
          (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ))
        (Vᴴ * bundleOneCross M xfer roots conj keep positive d B B' * U)) ∧
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ),
      IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U →
      ∀ {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ}, (∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m)) →
      ∀ ml : Matrix B.L (B.juxt B).L ℂ, IsLiftOf (B.juxt B).base B.base m ml →
        (∀ c : ℂ, F0Map (B.juxt B).X B.X (c • m) →
          ((((shoreKindCharts M).listChart bundleSort).tensor
              ((shoreKindCharts M).legString (realPow (wordLen B.X.word)))).tensor
            (((shoreKindCharts M).listChart bundleSort).tensor
              ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))).Realisable
            (((shoreKindCharts M).listChart bundleSort).tensor
              ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))
            (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii * ((c • ml) * Uᴴ) *
              (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii ⊗ₖ
                bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)ᴴ)) ∧
        U * Uᴴ = bundleEqualBal M xfer roots conj keep positive d B B ∧
        (∀ Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
            (positive := positive) (d := d) hpc,
          bundleCross M xfer roots conj keep positive d B Z * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
            ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ (ml * Uᴴ)) *
              successivePass (bundleCross M xfer roots conj keep positive d B Z)
                (bundleCross M xfer roots conj keep positive d B Z)) ∧
        (∀ T : List Bool,
          bundlePassB M xfer roots conj keep positive d B T *
              ((ml * Uᴴ) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
            ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (ml * Uᴴ)) *
              successivePass (bundlePassB M xfer roots conj keep positive d B T)
                (bundlePassB M xfer roots conj keep positive d B T)) ∧
        (∀ b : Bool,
          bundleCodePass M xfer roots conj keep positive d hpc B b *
              ((ml * Uᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) =
            ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (ml * Uᴴ)) *
              successivePass (bundleCodePass M xfer roots conj keep positive d hpc B b)
                (bundleCodePass M xfer roots conj keep positive d hpc B b)) ∧
        (m * B.X.cross B.X = m → (ml * Uᴴ) * bundleCross M xfer roots conj keep positive d B B = ml * Uᴴ)) ∧
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) {f : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ},
      (∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • f)) →
      ∀ fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ,
        IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base f fl →
        (∀ c : ℂ, F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • f) →
          (shoreKindCharts M).Realisable bundleSort [] (realPow (wordLen B.X.word))
            (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii *
              ((c • fl) * unitBundleLift M xfer roots conj keep positive d hpc) * (realUnitPow M bundleSort pc 0)ᴴ) ∧
          (emptyWord (R := FramedCyclicPresentation.localPalette D period)).Realisable
            (((shoreKindCharts M).listChart bundleSort).tensor
              ((shoreKindCharts M).legString (realPow (wordLen B.X.word))))
            (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii *
              Matrix.of fun x (_ : Unit) => (((c • fl) * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
                fun _ => (1 : ℂ)) x)) ∧
        (∀ (T : List Bool) (α : (shoreFamily M).Tup bundleSort → ℂ) (t : strType q T → ℂ),
          bundlePassB M xfer roots conj keep positive d B T *ᵥ
              (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * t p.2) =
            ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *ᵥ
              ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort *ᵥ fun p => α p.1 * t p.2)) ∧
        (∀ (T : List Bool) (t : strType q T → ℂ),
          bundlePassB M xfer roots conj keep positive d B T *ᵥ
              (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) p.1 * t p.2) =
            fun p => t p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) p.2) ∧
        (∀ (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
            (positive := positive) (d := d) hpc) (y : Z.L → ℂ),
          bundleCross M xfer roots conj keep positive d B Z *ᵥ
              (fun q => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) q.1 * y q.2) =
            fun q => y q.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => 1) q.2) ∧
        ∀ (b : Bool) (y : (shoreFamily M).Tup ![b] → ℂ),
          bundleCodePass M xfer roots conj keep positive d hpc B b *ᵥ
              (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) p.1 * y p.2) =
            fun p => y p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) p.2) ∧
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ),
      IsProductLift B.base B.base (B.juxt B).base (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U →
      ∀ {m : Matrix B.X.Xo (B.juxt B).X.Xo ℂ}, (∃ c : ℂ, c ≠ 0 ∧ F0Map (B.juxt B).X B.X (c • m)) →
      ∀ ml : Matrix B.L (B.juxt B).L ℂ, IsLiftOf (B.juxt B).base B.base m ml →
      ∀ {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ},
        (∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u)) →
      ∀ fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ,
        IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl →
        m * (u ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) =
          (Matrix.of fun (x : B.X.Xo) (p : (unitBundle M xfer roots conj keep positive d hpc).X.Xo × B.X.Xo) =>
            if p.2 = x then (1 : ℂ) else 0) →
        m * ((1 : Matrix B.X.Xo B.X.Xo ℂ) ⊗ₖ u) =
          (Matrix.of fun (x : B.X.Xo) (p : B.X.Xo × (unitBundle M xfer roots conj keep positive d hpc).X.Xo) =>
            if p.1 = x then (1 : ℂ) else 0) →
        (∀ α β : (shoreFamily M).Tup bundleSort → ℂ,
          (ml * Uᴴ) *ᵥ (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 *
              ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ β) p.2) =
            (fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun g => α g * β g) ∧
        ∀ (α : (shoreFamily M).Tup bundleSort → ℂ) (x : B.L → ℂ),
          (ml * Uᴴ) *ᵥ (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * x p.2) =
              B.base.Λ.bim.l α *ᵥ x ∧
            (ml * Uᴴ) *ᵥ (fun p => x p.1 * ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.2) =
              B.base.Λ.bim.r α *ᵥ x) := by
  refine ⟨fun B B' => bundle_equalLabels_cut M xfer roots conj keep positive d B B',
    fun B B' => bundleCross_equalLabels M xfer roots conj keep positive d B B' lxfer,
    fun B B' U V hU hV => bundle_oneCross_isLift M xfer roots conj keep positive d hpc lxfer B B' hU hV,
    fun B U hU m hm ml hml => ⟨fun c hcm => ?_, hU.2.1, fun Z => ?_, fun T => ?_,
      fun b => bundleCodePass_productMap M xfer roots conj keep positive d hpc B hU hm ml hml b,
      fun hsym => bundleProduct_symm M xfer roots conj keep positive d hpc lxfer B hU ml hml hsym⟩,
    fun B f hf fl hfl => ?_,
    fun B U hU m hm ml hml u hu fl hfl hleft hright =>
      ⟨fun α β => bundleProduct_unit_hom M xfer roots conj keep positive d hpc lxfer B hU hm ml hml hu fl hfl hleft hright
        α β, fun α x => bundleProduct_unit_actions M xfer roots conj keep positive d hpc B hU ml hml fl hfl hleft hright
        α x⟩⟩
  · exact bundleProduct_realisable M xfer roots conj keep positive d hpc B hU hcm (c • ml) (hml.smul' M c)
  · obtain ⟨c, hc, hcm⟩ := hm
    have k := bundleCross_productMap M xfer roots conj keep positive d B B B Z lxfer hU hcm (c • ml) (hml.smul' M c)
    simp only [Matrix.smul_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul] at k
    exact smul_right_injective _ hc k
  · obtain ⟨c, hc, hcm⟩ := hm
    have k := bundlePass_productMap M xfer roots conj keep positive d hpc lxfer B B B hU hcm (c • ml)
      (hml.smul' M c) T
    simp only [Matrix.smul_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul] at k
    exact smul_right_injective _ hc k
  · obtain ⟨h1, h2, -⟩ := bundleUnit_passes_smul M xfer roots conj keep positive d hpc lxfer B B hf fl hfl
    exact ⟨fun c hcf => ⟨bundleUnit_realisable M xfer roots conj keep positive d hpc lxfer B hcf (c • fl)
        (hfl.smul' M c), bundleUnitVec_realisable M xfer roots conj keep positive d hpc lxfer B hcf (c • fl)
        (hfl.smul' M c)⟩, h1, h2,
      fun Z y => (bundleUnit_passes_smul M xfer roots conj keep positive d hpc lxfer B Z hf fl hfl).2.2 y,
      fun b y => bundleUnitVec_codePass M xfer roots conj keep positive d hpc lxfer B hf fl hfl b y⟩

end Corner

end SymPlGH.Paper.Section15Steps
