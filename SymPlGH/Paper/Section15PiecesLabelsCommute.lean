module

public import SymPlGH.Paper.Section15PiecesLabelsPartC
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Paper.Section15BundlesActionsNatural
public import SymPlGH.Paper.Section15StepsLiftsInverseProof
public import SymPlGH.Paper.Section15StepsLiftsSecondWayString

/-!
# Lemma 15.17(a): the projections of the labels of two structures acting through one bundle commute

Two codes `s`, `t` of a family acting on a strand by `ρ_s`, `ρ_t` whose slices cross by the crossing of the codes,
`ρ_s(p) ρ_t(x) = Σ T_{s,t}((u, r), (p, x)) ρ_t(u) ρ_s(r)`, have commuting projections of their numbered labels
(`openedProj_comm_of_cross`). For two actions read through maps `f`, `g` into one code with an action `ρ`, the slices
cross when `m (f ⊗ g) = m (g ⊗ f) T_{s,t}` (`actionThrough_cross`).

Paper: Lemma 15.17(a); Lemma 15.68.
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

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cc : F.Coords} {k : ℕ}
  (R : Cc.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The projections of the labels of two codes commute** when the slices of their actions cross by the crossing of
the codes. -/
theorem openedProj_comm_of_cross (s t : σ) {ρs : Matrix Y ((F.code s).H × Y) ℂ} {ρt : Matrix Y ((F.code t).H × Y) ℂ}
    (hs : (F.code s).PlaceAction ρs) (ht : (F.code t).PlaceAction ρt)
    (hB : ∀ p x, placeSlice ρs p * placeSlice ρt x =
      ∑ ur : (F.code t).H × (F.code s).H, F.T s t ur (p, x) • (placeSlice ρt ur.1 * placeSlice ρs ur.2))
    (x : Cc.X s) (y : Cc.X t) :
    R.openedProj t ρt y * R.openedProj s ρs x = R.openedProj s ρs x * R.openedProj t ρt y := by
  have ex := R.openedProj_eq_actionReader hs (Fintype.equivFin (Cc.X s) x)
  have ey := R.openedProj_eq_actionReader ht (Fintype.equivFin (Cc.X t) y)
  rw [Equiv.symm_apply_apply] at ex ey
  rw [ex, ey]
  exact R.actionReader_copyImage_comm s t _ _ (placeSlice ρs) (placeSlice ρt) hB

end Generic

section Through

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **Two actions read through maps into one code cross** when `m (f ⊗ g) = m (g ⊗ f) T`. -/
theorem actionThrough_cross {Ks Kt K : FrobCode} {f : Matrix K.H Ks.H ℂ} {g : Matrix K.H Kt.H ℂ}
    {ρ : Matrix Y (K.H × Y) ℂ} (hρ : K.PlaceAction ρ) (T : Matrix (Kt.H × Ks.H) (Ks.H × Kt.H) ℂ)
    (h : K.m * (f ⊗ₖ g) = K.m * (g ⊗ₖ f) * T) (p : Ks.H) (x : Kt.H) :
    placeSlice (actionThrough (K := Ks) (K' := K) f ρ) p * placeSlice (actionThrough (K := Kt) (K' := K) g ρ) x =
      ∑ ur : Kt.H × Ks.H, T ur (p, x) •
        (placeSlice (actionThrough (K := Kt) (K' := K) g ρ) ur.1 *
          placeSlice (actionThrough (K := Ks) (K' := K) f ρ) ur.2) := by
  simp only [placeSlice_actionThrough]
  change sliceComb ρ (fun l => f l p) * sliceComb ρ (fun l => g l x) =
    ∑ ur : Kt.H × Ks.H, T ur (p, x) • (sliceComb ρ (fun l => g l ur.1) * sliceComb ρ (fun l => f l ur.2))
  simp only [sliceComb_mul hρ]
  rw [sum_smul_sliceComb]
  refine sliceComb_congr ρ fun j => ?_
  have e := congrFun (congrFun h j) (p, x)
  have hl : (K.m * (f ⊗ₖ g)) j (p, x) = ∑ a, ∑ b, K.m j (a, b) * (f a p * g b x) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  have hr : (K.m * (g ⊗ₖ f) * T) j (p, x) =
      ∑ ur : Kt.H × Ks.H, T ur (p, x) * ∑ a, ∑ b, K.m j (a, b) * (g a ur.1 * f b ur.2) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ur _ => ?_
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    ring
  rw [← hl, e, hr]

theorem actionThrough_one {K : FrobCode} (ρ : Matrix Y (K.H × Y) ℂ) :
    actionThrough (K := K) (K' := K) (1 : Matrix K.H K.H ℂ) ρ = ρ := by
  ext y ⟨h, z⟩
  simp [actionThrough, Matrix.one_apply]

end Through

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}

/-- **The passage of a bundle through another is natural in the first argument for the lift of a nonzero multiple of
a map of `𝔉₀`.** -/
theorem bundleCross_natural_smul (lxfer : LocalToFine D period M.X hl hr)
    (B B' B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {f : Matrix B₁.X.Xo B.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map B.X B₁.X (c • f)) (fl : Matrix B₁.L B.L ℂ) (hfl : IsLiftOf B.base B₁.base f fl) :
    bundleCross M xfer roots conj keep positive d B₁ B' * (fl ⊗ₖ (1 : Matrix B'.L B'.L ℂ)) =
      ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ fl) * bundleCross M xfer roots conj keep positive d B B' := by
  obtain ⟨c, hc, hcf⟩ := hf
  have k := bundleCross_natural M xfer roots conj keep positive d B B' B₁ lxfer hcf (c • fl) (hfl.smul' M c)
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ hc k

/-- **The passage of the target through itself carries `f ⊗ g` to `(g ⊗ f) T_{s,t}`**, for lifts `f`, `g` of nonzero
multiples of maps of `𝔉₀` from two bundles into a third. -/
theorem bundleCross_kron_lifts (lxfer : LocalToFine D period M.X hl hr)
    (Bs Bt BJ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {f : Matrix BJ.X.Xo Bs.X.Xo ℂ} {g : Matrix BJ.X.Xo Bt.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map Bs.X BJ.X (c • f)) (fl : Matrix BJ.L Bs.L ℂ) (hfl : IsLiftOf Bs.base BJ.base f fl)
    (hg : ∃ c : ℂ, c ≠ 0 ∧ F0Map Bt.X BJ.X (c • g)) (gl : Matrix BJ.L Bt.L ℂ) (hgl : IsLiftOf Bt.base BJ.base g gl) :
    bundleCross M xfer roots conj keep positive d BJ BJ * (fl ⊗ₖ gl) =
      (gl ⊗ₖ fl) * bundleCross M xfer roots conj keep positive d Bs Bt := by
  have e : fl ⊗ₖ gl = (fl ⊗ₖ (1 : Matrix BJ.L BJ.L ℂ)) * ((1 : Matrix Bs.L Bs.L ℂ) ⊗ₖ gl) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e' : gl ⊗ₖ fl = ((1 : Matrix BJ.L BJ.L ℂ) ⊗ₖ fl) * (gl ⊗ₖ (1 : Matrix Bs.L Bs.L ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, ← Matrix.mul_assoc, bundleCross_natural_smul M xfer roots conj keep positive d lxfer Bs BJ BJ hf fl hfl,
    Matrix.mul_assoc, bundleCross_natural_right_smul M xfer roots conj keep positive d lxfer Bs Bt BJ hg gl hgl,
    ← Matrix.mul_assoc, ← e']

/-- **Two lifted maps into one bundle of a family satisfy `m (f ⊗ g) = m (g ⊗ f) T_{s,t}`**: the self-passage of the
target fixes its product. -/
theorem joint_lift_mul_cross (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (s t j : ι) {f : Matrix (W j).B.X.Xo (W s).B.X.Xo ℂ}
    {g : Matrix (W j).B.X.Xo (W t).B.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map (W s).B.X (W j).B.X (c • f))
    (fl : Matrix ((jointFamily lxfer W).code (Sum.inr j)).H ((jointFamily lxfer W).code (Sum.inr s)).H ℂ)
    (hfl : IsLiftOf (W s).B.base (W j).B.base f fl)
    (hg : ∃ c : ℂ, c ≠ 0 ∧ F0Map (W t).B.X (W j).B.X (c • g))
    (gl : Matrix ((jointFamily lxfer W).code (Sum.inr j)).H ((jointFamily lxfer W).code (Sum.inr t)).H ℂ)
    (hgl : IsLiftOf (W t).B.base (W j).B.base g gl) :
    ((jointFamily lxfer W).code (Sum.inr j)).m * (fl ⊗ₖ gl) =
      ((jointFamily lxfer W).code (Sum.inr j)).m * (gl ⊗ₖ fl) * (jointFamily lxfer W).T (Sum.inr s) (Sum.inr t) := by
  have hself := (jointFamily lxfer W).mul_cross_self (Sum.inr j)
  have k : (jointFamily lxfer W).T (Sum.inr j) (Sum.inr j) * (fl ⊗ₖ gl) =
      (gl ⊗ₖ fl) * (jointFamily lxfer W).T (Sum.inr s) (Sum.inr t) :=
    bundleCross_kron_lifts M xfer roots conj keep positive d lxfer (W s).B (W t).B (W j).B hf fl hfl hg gl hgl
  calc ((jointFamily lxfer W).code (Sum.inr j)).m * (fl ⊗ₖ gl)
      = ((jointFamily lxfer W).code (Sum.inr j)).m * (jointFamily lxfer W).T (Sum.inr j) (Sum.inr j) *
          (fl ⊗ₖ gl) := by rw [hself]
    _ = _ := by rw [Matrix.mul_assoc, k, ← Matrix.mul_assoc]

end Bundles

section PartC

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρG" b:max => actionThrough (K := (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code)
  (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
  (gradeJLift M xfer roots conj keep positive d hpc b) ρJ

/-- **Lemma 15.17(a), the projections of the numbered labels commute** at the seven-wire family: for a dagger action
`ρ_J` of the bundle of `J`, at every numbering of the family, the projection of a numbered label of the grades of the
right side commutes with that of a numbered label of the grades of the left side, and each commutes with the
projection of a numbered label of `J`; the grades act through `ρ_J` read through the lift of `u_J χ₀`. -/
theorem partC_labels_commute (lxfer : LocalToFine D period M.X hl hr) {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρJ : Matrix Y ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × Y) ℂ}
    (hJ : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction ρJ)
    (Cs : (Fp).Coords) {k : ℕ} (R : Cs.FrameResolution k) :
    (∀ (x : Cs.X (Sum.inr (Sum.inl true))) (y : Cs.X (Sum.inr (Sum.inl false))),
      R.openedProj (Sum.inr (Sum.inl false)) (ρG false) y * R.openedProj (Sum.inr (Sum.inl true)) (ρG true) x =
        R.openedProj (Sum.inr (Sum.inl true)) (ρG true) x * R.openedProj (Sum.inr (Sum.inl false)) (ρG false) y) ∧
    ∀ (b : Bool) (x : Cs.X (Sum.inr (Sum.inl b))) (y : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))),
      R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ y * R.openedProj (Sum.inr (Sum.inl b)) (ρG b) x =
        R.openedProj (Sum.inr (Sum.inl b)) (ρG b) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ y := by
  have hJ' : ((Fp).code (Sum.inr (Sum.inr (Sum.inr true)))).PlaceAction ρJ := hJ
  refine ⟨fun x y => ?_, fun b x y => ?_⟩
  · refine openedProj_comm_of_cross R (Sum.inr (Sum.inl true)) (Sum.inr (Sum.inl false))
      (gradeJLift_placeAction M xfer roots conj keep positive d hpc true hJ)
      (gradeJLift_placeAction M xfer roots conj keep positive d hpc false hJ) ?_ x y
    exact actionThrough_cross hJ' _ (joint_lift_mul_cross M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) (Sum.inl true) (Sum.inl false) (Sum.inr (Sum.inr true))
      (gradeMap_F0 M xfer roots conj keep positive d hpc true (pairLoopsWithProduct M xfer roots conj keep positive d hpc true))
      (gradeJLift M xfer roots conj keep positive d hpc true) (gradeJLift_isLift M xfer roots conj keep positive d hpc true)
      (gradeMap_F0 M xfer roots conj keep positive d hpc false (pairLoopsWithProduct M xfer roots conj keep positive d hpc true))
      (gradeJLift M xfer roots conj keep positive d hpc false)
      (gradeJLift_isLift M xfer roots conj keep positive d hpc false))
  · have e := actionThrough_one (K := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code) ρJ
    have h1 := openedProj_comm_of_cross R (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr (Sum.inr true)))
      (gradeJLift_placeAction M xfer roots conj keep positive d hpc b hJ) (e.symm ▸ hJ') ?_ x y
    · rw [e] at h1
      exact h1
    · exact actionThrough_cross hJ' _ (joint_lift_mul_cross M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) (Sum.inl b) (Sum.inr (Sum.inr true)) (Sum.inr (Sum.inr true))
        (gradeMap_F0 M xfer roots conj keep positive d hpc b
          (pairLoopsWithProduct M xfer roots conj keep positive d hpc true))
        (gradeJLift M xfer roots conj keep positive d hpc b) (gradeJLift_isLift M xfer roots conj keep positive d hpc b)
        ⟨1, one_ne_zero, by rw [one_smul]; exact F0Map_one _⟩ 1 (isLiftOf_one_lift _))

end PartC

end SymPlGH.Paper.Section15Steps
