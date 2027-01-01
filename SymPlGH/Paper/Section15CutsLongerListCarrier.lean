module

public import SymPlGH.Paper.Section15BundlesJointFamily
public import SymPlGH.Paper.Section15CutsFiniteTestFactor
public import SymPlGH.Paper.Section15StepsBundlesPairNatural
public import SymPlGH.Paper.Section15StepsAssemblyConcrete
public import SymPlGH.Paper.Section15Lemma1567Printed

/-!
# Lemma 15.72(iii): a bundle as a carrier of the joint family, and the finite test along maps of `𝔉₀`

For bundles `W j` with products (the codes of the joint family, Lemma 15.67) and any bundle `B`, the coarse label wires
pass `B̲` by `τ` and the bundles `W j` pass it by `R̲_{W j, B}` (Lemma 15.57): `B̲` is a carrier of the joint family
(`bundleJointCarrier`). A map `f` of `𝔉₀` between two bundles, with `f^* f = c 1`, `c ≠ 0`, lifts to a map of these
carriers (`bundleJointCarrier_hom`), and the passage of the regular frame of the family through the carriers is
natural for the lift; so a matrix `Z` on the numbers natural for the passage through the target is natural for the
passage through the source (`bundleJoint_passNatural_of_F0Map`): the step of the finite test (step 15.p.9.cuts) that
carries the agreement along maps of `𝔉₀` (paper, *Transport for cuts*).

* `bundleCross_frobLaws_data`, `bundleListCarrier`, `bundleJointCarrier`: **the bundle `B̲` as a carrier**;
* `matrixPassNatural_of_carried`: naturality is carried back along a map with `f^* f = r 1`, `r ≠ 0`;
* `carrierPass_mul_of_hom`: a map of carriers intertwines the passages of the regular frame (Lemma 13.19(d));
* `bundleJointCarrier_hom`: **the lift of a map of `𝔉₀` is a map of the carriers**;
* `bundleJoint_passNatural_of_F0Map`: **naturality passes back along a map of `𝔉₀` isometric up to a factor**.

Paper: Lemmas 15.57, 15.58, 15.67; Lemma 13.19(d); Lemma 15.72(iii); step 15.p.9.cuts; *Transport for cuts*.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws FrobCodeFamily FrobMixedCrossing)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Naturality carried back along a map -/

/-- **Naturality is carried back along a map isometric up to a factor**: if `p' (1 ⊗ f) = (f ⊗ 1) p` and
`f^* f = r 1` with `r ≠ 0`, then `Δ(p) = p (Z ⊗ 1) - (1 ⊗ Z) p` satisfies `(f ⊗ 1) Δ(p) = Δ(p') (1 ⊗ f)`, so `Z` natural
for `p'` is natural for `p`. -/
theorem matrixPassNatural_of_carried {Y Y' K : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype K] [DecidableEq K] (p : Matrix (Y × K) (K × Y) ℂ) (p' : Matrix (Y' × K) (K × Y') ℂ) (f : Matrix Y' Y ℂ)
    {r : ℂ} (hr : r ≠ 0) (hf : fᴴ * f = r • 1)
    (hp : p' * ((1 : Matrix K K ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix K K ℂ)) * p) (Z : Matrix K K ℂ)
    (h : MatrixPassNatural p' p' Z) : MatrixPassNatural p p Z := by
  unfold MatrixPassNatural at h ⊢
  have hff : (fᴴ ⊗ₖ (1 : Matrix K K ℂ)) * (f ⊗ₖ (1 : Matrix K K ℂ)) = r • 1 := by
    rw [← Matrix.mul_kronecker_mul, hf, Matrix.mul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have c1 : ((1 : Matrix K K ℂ) ⊗ₖ f) * (Z ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (Z ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ f) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have c2 : ((1 : Matrix Y' Y' ℂ) ⊗ₖ Z) * (f ⊗ₖ (1 : Matrix K K ℂ)) =
      (f ⊗ₖ (1 : Matrix K K ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ Z) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have key : (f ⊗ₖ (1 : Matrix K K ℂ)) * (p * (Z ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (f ⊗ₖ (1 : Matrix K K ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ Z) * p) := by
    calc (f ⊗ₖ (1 : Matrix K K ℂ)) * (p * (Z ⊗ₖ (1 : Matrix Y Y ℂ)))
        = p' * (((1 : Matrix K K ℂ) ⊗ₖ f) * (Z ⊗ₖ (1 : Matrix Y Y ℂ))) := by
          rw [← Matrix.mul_assoc, ← hp, Matrix.mul_assoc]
      _ = p' * (Z ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ f) := by
          rw [c1, Matrix.mul_assoc]
      _ = ((1 : Matrix Y' Y' ℂ) ⊗ₖ Z) * (p' * ((1 : Matrix K K ℂ) ⊗ₖ f)) := by rw [h, Matrix.mul_assoc]
      _ = _ := by rw [hp, ← Matrix.mul_assoc, c2, Matrix.mul_assoc]
  have k := congrArg (fun A => (r⁻¹ • (fᴴ ⊗ₖ (1 : Matrix K K ℂ))) * A) key
  simp only [Matrix.smul_mul, ← Matrix.mul_assoc, hff, smul_smul, inv_mul_cancel₀ hr, one_smul,
    Matrix.one_mul] at k
  exact k

/-- **A map of carriers intertwines the passages of the regular frame** (Lemma 13.19(d)): `p_{V'} (1 ⊗ f) = (f ⊗ 1) p_V`. -/
theorem carrierPass_mul_of_hom {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
    (R : Cd.FrameResolution k) {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {V : F.Carrier Y} {V' : F.Carrier Y'} {f : Matrix Y' Y ℂ} (h : FrobCodeFamily.Carrier.Hom V V' f) :
    R.carrierPass V' * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * R.carrierPass V :=
  (frob_carrierMap R V V' f h).1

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

include xfer roots conj keep positive d in
/-- **A bundle with a product passes any bundle with the passage laws of its code** (Lemma 15.58): the passage
`R̲_{W,B}` through a bundle `B` with no product of its own. -/
theorem bundleCross_frobLaws_data (lxfer : LocalToFine D period M.X hl hr)
    (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    FrobPassLaws W.code (bundleCross M xfer roots conj keep positive d W.B B) := by
  obtain ⟨-, h2, -⟩ := bundles_lemma M xfer roots conj keep positive d hpc lxfer
  obtain ⟨-, -, -, -, h5, -⟩ := Corner.equalLabels_lemma_core M xfer roots conj keep positive d hpc lxfer
  obtain ⟨-, -, -, h4, -⟩ := Corner.equalLabels_lemmaC M xfer roots conj keep positive d hpc lxfer
  refine ⟨(h2 W.B B).1.1, (h2 W.B B).1.2, ?_, ?_, ?_⟩
  · simp only [BundleWithProduct.code, Matrix.one_kronecker_one]
    exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  · obtain ⟨c, hc, hcm⟩ := W.hm
    have k := ((h4 W.B W.U W.hU ⟨1, one_ne_zero, by rwa [one_smul]⟩ (c • W.ml) (W.hml.smul' M c)).2.2.1 B)
    rw [successivePass_eq_cable] at k
    have k' := congrArg (fun Z => c⁻¹ • Z) k
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul] at k'
    exact k'
  · obtain ⟨c, hc, hcu⟩ := W.hu
    refine unitNatural_of_vec fun y => ?_
    have k := (h5 W.B ⟨1, one_ne_zero, by rwa [one_smul]⟩ (c • W.fl) (W.hfl.smul' M c)).2.2.2.1 B (fun z => c⁻¹ * y z)
    have ec : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    have e1 : (fun q : B.L × W.B.L => c⁻¹ * y q.1 * (((c • W.fl) * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.2) = fun q => y q.1 *
        ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) q.2 := by
      funext q
      rw [Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      linear_combination (y q.1 * ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.2) * ec
    have e2 : (fun q : W.B.L × B.L => (((c • W.fl) * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.1 * (c⁻¹ * y q.2)) = fun q =>
        ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ fun _ => (1 : ℂ)) q.1 * y q.2 := by
      funext q
      rw [Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      linear_combination (y q.2 * ((W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        fun _ => (1 : ℂ)) q.1) * ec
    rw [e1, e2] at k
    exact k

section Carrier

variable {M xfer roots conj keep positive d hpc}

/-- **A bundle as a carrier of the bundles with products** (Lemma 15.57): the bundle `W j` passes `B̲` by `R̲_{W j, B}`,
with the passage laws of its code and the Yang–Baxter relation of three bundles. -/
def bundleListCarrier (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) : (bundleFamily lxfer W).Carrier B.L where
  pass j := bundleCross M xfer roots conj keep positive d (W j).B B
  laws j := bundleCross_frobLaws_data M xfer roots conj keep positive d hpc lxfer (W j) B
  braid j j' := (probeHalfBraid_iff_matrices _ _ _).2
    (bundle_yb_three M xfer roots conj keep positive d (W j).B (W j').B B lxfer).symm

/-- **A bundle as a carrier of the joint family** (Lemma 15.67): the coarse label wires pass `B̲` by `τ`
and the bundles `W j` by `R̲_{W j, B}`. -/
def bundleJointCarrier (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) : (jointFamily lxfer W).Carrier B.L :=
  FrobCodeFamily.Carrier.sum (bundleMixed lxfer W) (bundleCodeCarrier M xfer roots conj keep positive d B).toFrob
    (bundleListCarrier lxfer W B)
    (fun s t => probeHalfBraid_of_blocks _ _ _ fun a b =>
      bundleCross_hom M xfer roots conj keep positive d (W t).B B lxfer s a b)
    (fun s t => (probeHalfBraid_of_blocks _ _ _ fun a b =>
      bundleCross_hom M xfer roots conj keep positive d (W t).B B lxfer s a b).reversed
        ((bundleCodeCarrier M xfer roots conj keep positive d (W t).B).unitary s).1
        ((bundleCodeCarrier M xfer roots conj keep positive d (W t).B).unitary s).2)

/-- **The lift of a map of `𝔉₀` is a map of the carriers of the joint family** (Lemma 15.57): on the coarse codes by
`bundleLift_hom`, on the bundles by the naturality of `R̲_{W j, ·}` in its second argument. -/
theorem bundleJointCarrier_hom (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    {B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f)
    (fl : Matrix B'.L B.L ℂ) (hfl : IsLiftOf B.base B'.base f fl) :
    FrobCodeFamily.Carrier.Hom (bundleJointCarrier lxfer W B) (bundleJointCarrier lxfer W B') fl := by
  intro s a b
  rcases s with s | t
  · exact bundleLift_hom M xfer roots conj keep positive d hf fl hfl s a b
  · exact (matrixCarrierNaturality_iff_block _ _ _).mp
      (bundleCross_natural_right M xfer roots conj keep positive d (W t).B B B' lxfer hf fl hfl) a b

/-- **Naturality passes back along a map of `𝔉₀` isometric up to a factor** (step 15.p.9.cuts): for a map
`f` of `𝔉₀` from `B` to `B'` with `f^* f = c 1`, `c ≠ 0`, a matrix `Z` on the numbers natural for the passage of the
regular frame through the carrier `B̲'` is natural for its passage through `B̲`. -/
theorem bundleJoint_passNatural_of_F0Map (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    {Cd : (jointFamily lxfer W).Coords} {k : ℕ} (R : Cd.FrameResolution k) (Z : Matrix (Fin k) (Fin k) ℂ)
    {B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f) {c : ℂ}
    (hc : c ≠ 0) (hiso : fᴴ * f = c • 1)
    (h : MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W B'))
      (R.carrierPass (bundleJointCarrier lxfer W B')) Z) :
    MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer W B))
      (R.carrierPass (bundleJointCarrier lxfer W B)) Z := by
  have hR := Corner.pair_hR M xfer roots conj keep positive
  have hC := Corner.pair_hC M xfer roots conj keep positive
  have hL2 := Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc B.base B'.base
  have hL2s := Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc B.base B.base
  obtain ⟨fl, hfl, -⟩ := hL2.1 f hf
  have hiso' := lift_isometry_factor hL2 hL2s hf hiso hfl
  exact matrixPassNatural_of_carried _ _ fl hc hiso'
    (carrierPass_mul_of_hom R (bundleJointCarrier_hom lxfer W hf fl hfl)) Z h

end Carrier

end SymPlGH.Paper.Section15Steps
