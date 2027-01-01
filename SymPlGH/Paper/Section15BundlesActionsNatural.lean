module

public import SymPlGH.Paper.Section15BundlesCodeHoms
public import SymPlGH.Paper.Section15StepsBundlesEqualLabelsLemma
public import SymPlGH.Paper.Section15StepsBundlesPairNatural
public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYBAssembly

/-!
# Lemma 15.17(a): an action read through a lifted map is natural for the passages of the family

For a map `f` between the objects of two bundles of a family, a nonzero multiple of a map of `𝔉₀`, with its lift
`f^♮`, the passages of every code of the family (the coarse label wires and the bundles) through the two bundles are
intertwined by `f^♮` (`joint_lift_line_natural`): the coarse label wires by Lemma 15.57 (`bundleTau_natural_smul`),
the bundles by the naturality of the passages of one bundle through another (`bundleCross_natural_right`). So an action
of the second bundle natural for the passages of the family through a carrier, read through `f^♮`, is natural for
them (`joint_actionThrough_natural`).

Paper: Lemma 15.17(a); Lemmas 15.57, 15.67.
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
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **Naturality of a passage block by block**: `P' (1 ⊗ f) = (f ⊗ 1) P` gives `P'_{a,c} f = f P_{a,c}` for every pair
of blocks. -/
theorem passageBlock_natural_of {H H' U : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']
    [Fintype U] [DecidableEq U] {P : Matrix (H × U) (U × H) ℂ} {P' : Matrix (H' × U) (U × H') ℂ}
    {fl : Matrix H' H ℂ} (h : P' * ((1 : Matrix U U ℂ) ⊗ₖ fl) = (fl ⊗ₖ (1 : Matrix U U ℂ)) * P) (a c : U) :
    passageBlock P' a c * fl = fl * passageBlock P a c := by
  ext y x
  have e := congrFun (congrFun h (y, a)) (c, x)
  have l : (P' * ((1 : Matrix U U ℂ) ⊗ₖ fl)) (y, a) (c, x) = ∑ z, P' (y, a) (c, z) * fl z x := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c (fun c' _ hc' => Finset.sum_eq_zero
      fun z _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hc']) (by simp)]
    simp [Matrix.kroneckerMap_apply]
  have r : ((fl ⊗ₖ (1 : Matrix U U ℂ)) * P) (y, a) (c, x) = ∑ w, fl y w * P (w, a) (c, x) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single a (fun a' _ ha' => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ha'])
      (by simp)]
    simp [Matrix.kroneckerMap_apply]
  rw [l, r] at e
  simp only [passageBlock, Matrix.mul_apply]
  exact e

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

/-- **The passages of a coarse label wire are natural for the lift of a nonzero multiple of a map of `𝔉₀`**, read on
the carriers of the codes on the bundles. -/
theorem codeCarrier_pass_natural {B B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc} {f : Matrix B₁.X.Xo B.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map B.X B₁.X (c • f)) (fl : Matrix B₁.L B.L ℂ) (hfl : IsLiftOf B.base B₁.base f fl)
    (b : Bool) (a c : (shoreFamily M).X b) :
    passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B₁).pass b) a c * fl =
      fl * passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B).pass b) a c := by
  have h := passageBlock_natural_of (bundleTau_natural_smul M xfer roots conj keep positive d hpc hf fl hfl b)
    ((oneTupEquiv (F := shoreFamily M) b).symm a) ((oneTupEquiv (F := shoreFamily M) b).symm c)
  have e : ∀ (B₂ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc),
      passageBlock (bundleTau M xfer roots conj keep positive d hpc B₂.X B₂.i b)
        ((oneTupEquiv (F := shoreFamily M) b).symm a) ((oneTupEquiv (F := shoreFamily M) b).symm c) =
      passageBlock ((bundleCodeCarrier M xfer roots conj keep positive d B₂).pass b) a c := fun B₂ => by
    have k := bundleCarrierOf_pass M xfer roots conj keep positive d bundleSort hpc B₂.X
      ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) B₂.i B₂.hi B₂.hii b
    ext y z
    simp only [passageBlock]
    rw [show bundleTau M xfer roots conj keep positive d hpc B₂.X B₂.i b = _ from k]
    simp [Matrix.submatrix_apply, Prod.map]
  rw [e B, e B₁] at h
  exact h

/-- **The passage of a bundle through another is natural in the second argument for the lift of a nonzero multiple of
a map of `𝔉₀`.** -/
theorem bundleCross_natural_right_smul (lxfer : LocalToFine D period M.X hl hr)
    (B B' B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {g : Matrix B₁.X.Xo B'.X.Xo ℂ}
    (hg : ∃ c : ℂ, c ≠ 0 ∧ F0Map B'.X B₁.X (c • g)) (gl : Matrix B₁.L B'.L ℂ) (hgl : IsLiftOf B'.base B₁.base g gl) :
    bundleCross M xfer roots conj keep positive d B B₁ * ((1 : Matrix B.L B.L ℂ) ⊗ₖ gl) =
      (gl ⊗ₖ (1 : Matrix B.L B.L ℂ)) * bundleCross M xfer roots conj keep positive d B B' := by
  obtain ⟨c, hc, hcg⟩ := hg
  have k := bundleCross_natural_right M xfer roots conj keep positive d B B' B₁ lxfer hcg (c • gl) (hgl.smul' M c)
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ hc k

/-- **The lift of a map between two bundles of a family intertwines the passages of every code of the family through
them** (Lemma 15.57): `T_{t,j'}` and `T_{t,j}` block by block. -/
theorem joint_lift_line_natural (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (j j' : ι) {f : Matrix (W j').B.X.Xo (W j).B.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map (W j).B.X (W j').B.X (c • f))
    (fl : Matrix ((jointFamily lxfer W).code (Sum.inr j')).H ((jointFamily lxfer W).code (Sum.inr j)).H ℂ)
    (hfl : IsLiftOf (W j).B.base (W j').B.base f fl) :
    ∀ t (a c : ((jointFamily lxfer W).code t).H),
      passageBlock ((jointFamily lxfer W).T t (Sum.inr j')) a c * fl =
        fl * passageBlock ((jointFamily lxfer W).T t (Sum.inr j)) a c
  | Sum.inl b, a, c => codeCarrier_pass_natural M xfer roots conj keep positive d hf fl hfl b a c
  | Sum.inr t, a, c => passageBlock_natural_of
      (bundleCross_natural_right_smul M xfer roots conj keep positive d lxfer (W t).B (W j).B (W j').B hf fl hfl) a c

/-- **An action read through a lifted map is natural for the passages of the family** (Lemma 15.17(a)): if the
action `ρ'` of the bundle `j'` on a carrier is natural for the passages of every code of the family, so is the action
of the bundle `j` read through the lift `f^♮`. -/
theorem joint_actionThrough_natural (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (j j' : ι) {f : Matrix (W j').B.X.Xo (W j).B.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map (W j).B.X (W j').B.X (c • f)) (fl : Matrix (W j').code.H (W j).code.H ℂ)
    (hfl : IsLiftOf (W j).B.base (W j').B.base f fl) {Y : Type} [Fintype Y] [DecidableEq Y]
    (V : (jointFamily lxfer W).Carrier Y) {ρ' : Matrix Y ((W j').code.H × Y) ℂ}
    (nat : ∀ t, PassReaderNatural (V.pass t) ((jointFamily lxfer W).T t (Sum.inr j')) (placeSlice ρ')) (t : Bool ⊕ ι) :
    PassReaderNatural (V.pass t) ((jointFamily lxfer W).T t (Sum.inr j))
      (placeSlice (actionThrough (K := (W j).code) (K' := (W j').code) fl ρ')) :=
  passReaderNatural_through (nat t) (joint_lift_line_natural M xfer roots conj keep positive d lxfer W j j' hf fl hfl t)

end SymPlGH.Paper.Section15Steps
