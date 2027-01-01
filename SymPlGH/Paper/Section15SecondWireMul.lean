module

public import SymPlGH.Paper.Section15SecondWireInstances

/-!
# Lemma 15.68 for `J′`: the action through the lift past `V` is multiplicative

For a bundle with a product and a unit, the action `υ′_l = s⁻¹ Σ_x a(x) (T′_{l,x} ⊗ 1)` of its lift carried past the
leg `V` (`liftPairActV`), with any action `a` of the object at the junction, is multiplicative for the bundled product
`m̲ = m^♮ U^*` (`bundleActV_mul`), provided the reads pass the action of a pair (`hP`, the loops passing the lift),
the action carries the product `s m` to the products of the actions (`hF`), and the place maps are compatible with the
lift of the product (`hwm`). The reads carry the bundled product to `m` by `liftReadV_product`.

Paper: Lemma 15.68; Lemma 15.17(a).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  (Bw : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WB" => bundlePlaceW M xfer roots conj keep positive d hpc Bw.B

set_option quotPrecheck false in
set_option hygiene false in
local notation "WBB" => bundlePlaceW M xfer roots conj keep positive d hpc (Bw.B.juxt Bw.B)

include lxfer in
/-- **The action of a bundle with a product through its lift past `V` is multiplicative** (Lemma 15.68 for `J′`):
`υ′_h υ′_{h'} = Σ_g m̲(g; h, h') υ′_g`, `m̲ = m^♮ U^*`. -/
theorem bundleActV_mul {Wt Zt : Type} [Fintype Wt] [Fintype Zt]
    (a : Bw.B.X.Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (s : ℂ) (hs : s ≠ 0)
    (coef : Bw.B.X.Xo → Bw.B.X.Xo → Bw.B.X.Xo → Zt → Wt → ℂ) (Wm : Zt → Wt → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (hwm : HMul.hMul (α := Matrix Bw.B.X.Xo Bw.B.base.Λ.L ℂ) (β := Matrix Bw.B.base.Λ.L (Bw.B.juxt Bw.B).base.Λ.L ℂ)
      (γ := Matrix Bw.B.X.Xo (Bw.B.juxt Bw.B).base.Λ.L ℂ) (placeCutV Bw.B.base WB)ᴴ Bw.ml =
      HMul.hMul (α := Matrix Bw.B.X.Xo (Bw.B.X.Xo × Bw.B.X.Xo) ℂ)
        (β := Matrix (Bw.B.X.Xo × Bw.B.X.Xo) (Bw.B.juxt Bw.B).base.Λ.L ℂ)
        (γ := Matrix Bw.B.X.Xo (Bw.B.juxt Bw.B).base.Λ.L ℂ) Bw.m (placeCutV (Bw.B.juxt Bw.B).base WBB)ᴴ)
    (hP : ∀ h x x', (liftReadV Bw.B.base WB h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * a x' =
      ∑ k, ∑ z, ∑ w', coef x k x' z w' • (Wm z w' * (liftReadV Bw.B.base WB h k ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))))
    (hF : ∀ k x', ∑ x, (s • Bw.m) x (k, x') • a x = ∑ x, ∑ z, ∑ w', coef x k x' z w' • (a x * Wm z w')) :
    ∀ h h', placeSlice (s⁻¹ • liftPairActV Bw.B.base WB a) h * placeSlice (s⁻¹ • liftPairActV Bw.B.base WB a) h' =
      ∑ g, (Bw.ml * Bw.Uᴴ) g (h, h') • placeSlice (s⁻¹ • liftPairActV Bw.B.base WB a) g := by
  intro h h'
  obtain ⟨hW1, hW2, hW3, -⟩ := bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc Bw.B
  have hlr := bundle_place_lr M xfer roots conj keep positive d hpc lxfer Bw.B
  have hυ : ∀ l, placeSlice (s⁻¹ • liftPairActV Bw.B.base WB a) l =
      s⁻¹ • ∑ x, a x * (liftReadV Bw.B.base WB l x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := fun l => by
    rw [placeSlice_smul, placeSlice_pairActOf_junction]
  simp only [hυ]
  refine act_mul_of_reads a (liftReadV Bw.B.base WB) (Bw.ml * Bw.Uᴴ) (s • Bw.m) s h h' coef Wm ?_ (hP h) hF
  intro x
  rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  exact liftReadV_product hpc hW1 hW2 hW3 hlr Bw.hU Bw.hml
    (bundleProduct_liftR M xfer roots conj keep positive d hpc Bw [true]) hwm
    (bundleProduct_placeMap M xfer roots conj keep positive d hpc Bw lxfer) h h' x

end SymPlGH.Paper.Section15Steps
