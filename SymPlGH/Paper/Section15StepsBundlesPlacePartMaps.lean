module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartLift
public import SymPlGH.Paper.Section15StepsBundlesCoarseNatural

/-!
# Section 15.11, Lemma 15.59: on the parts of the bundles at a place, the lifted maps are `f̲`

For a map `f : X → X₁` of `𝔉₀` between two bundles, with its lift `f̲` over `𝒪`, and a place `c` of a list algebra
`𝒩`, the lift `f^♮` of `f` between the lifts `X^♮_c` and `X₁^♮_c` at `c` is `f̲ ⊗ 1` (Lemma 15.56(d), carried to `c`
by the renumbering), and the identifications `W_c` of the lifts with the parts of the bundles carry it to `1 ⊗ f̲`:

  `W_c(X₁) (f̲ ⊗ 1) = (1 ⊗ f̲) W_c(X)`.

At the place of `𝒪` in `𝒪 ⊗ ℛ`, `W = Γ^* (w ⊗ 1)` with `w : x ↦ ∑_q e_q ⊗ l(e_q) x`; `w` is natural for `f̲` because
`f̲` commutes with the left action of `𝒪`, and `Γ` because the passage `τ` of `ℛ` through the bundles is natural for
`f̲` (Lemma 15.57) (proof of Lemma 15.59).

* `baseW_natural`, `frontPass_adj_natural`, `frontW_natural`: the generic naturality of `w` and of `W`;
* `frontLift_isLiftOf`, `partW_natural`: at the place of `𝒪`.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {Pt : ℕ} (t : Fin Pt → Bool) {L L₁ : Type} [Fintype L] [DecidableEq L]
  [Fintype L₁] [DecidableEq L₁]

/-- **`w` is natural for a map commuting with the left actions of `𝒪`**: `w₁ g = (1 ⊗ g) w`. -/
theorem baseW_natural (l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ) (l₁ : (F.Tup bundleSort → ℂ) → Matrix L₁ L₁ ℂ)
    (g : Matrix L₁ L ℂ) (hg : ∀ e, g * l e = l₁ e * g) :
    baseW l₁ * g = ((1 : Matrix (F.Tup bundleSort) (F.Tup bundleSort) ℂ) ⊗ₖ g) * baseW l := by
  ext ⟨q, y⟩ x
  have e := congrFun (congrFun (hg (Pi.single q 1)) y) x
  rw [Matrix.mul_apply, Matrix.mul_apply] at e
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [baseW_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact e.symm

/-- **The inverse passage is natural** when the passage is: `τ₁^* (g ⊗ 1) = (1 ⊗ g) τ^*`, for unitary passages with
`τ₁ (1 ⊗ g) = (g ⊗ 1) τ`. -/
theorem frontPass_adj_natural {R : Type} [Fintype R] [DecidableEq R] (τ : Matrix (L × R) (R × L) ℂ)
    (τ₁ : Matrix (L₁ × R) (R × L₁) ℂ) (hτ : τ * τᴴ = 1) (hτ₁ : τ₁ᴴ * τ₁ = 1) (g : Matrix L₁ L ℂ)
    (h : τ₁ * ((1 : Matrix R R ℂ) ⊗ₖ g) = (g ⊗ₖ (1 : Matrix R R ℂ)) * τ) :
    τ₁ᴴ * (g ⊗ₖ (1 : Matrix R R ℂ)) = ((1 : Matrix R R ℂ) ⊗ₖ g) * τᴴ := by
  calc τ₁ᴴ * (g ⊗ₖ (1 : Matrix R R ℂ)) = τ₁ᴴ * ((g ⊗ₖ (1 : Matrix R R ℂ)) * τ) * τᴴ := by
        rw [Matrix.mul_assoc τ₁ᴴ, Matrix.mul_assoc _ τ, hτ, Matrix.mul_one]
    _ = τ₁ᴴ * τ₁ * ((1 : Matrix R R ℂ) ⊗ₖ g) * τᴴ := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix R R ℂ) ⊗ₖ g) * τᴴ := by rw [hτ₁, Matrix.one_mul]

variable (Bm : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)
  (Bm₁ : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L₁) (Pc : F.Carrier L) (Pc₁ : F.Carrier L₁)

/-- **`W` is natural for a map of the bundles**: for `g : X̲ → X̲₁` commuting with the left actions of `𝒪`, for which
the passage of `ℛ` is natural, `W₁ (g ⊗ 1) = (1 ⊗ g) W`. -/
theorem frontW_natural (g : Matrix L₁ L ℂ) (hg : ∀ e, g * Bm.l e = Bm₁.l e * g)
    (hτ : F.framePassage Pc₁ t * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ g) =
      (g ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * F.framePassage Pc t) :
    frontW t Bm₁ Pc₁ * (g ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) =
      ((1 : Matrix (F.Tup (CodeFamily.appendSort t bundleSort)) (F.Tup (CodeFamily.appendSort t bundleSort)) ℂ) ⊗ₖ g) *
        frontW t Bm Pc := by
  have hu := CodeFamily.cablePass_unitary (fun i => Pc.pass (t i)) (fun i => Pc.magic (t i))
  have hu₁ := CodeFamily.cablePass_unitary (fun i => Pc₁.pass (t i)) (fun i => Pc₁.magic (t i))
  have hA := frontPass_adj_natural (F.framePassage Pc t) (F.framePassage Pc₁ t) hu.1 hu₁.2 g hτ
  have hblk : ∀ z : F.Tup bundleSort,
      ((F.framePassage Pc₁ t)ᴴ * (Bm₁.l (Pi.single z 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) *
          (g ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) =
        ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ g) *
          ((F.framePassage Pc t)ᴴ * (Bm.l (Pi.single z 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) := by
    intro z
    calc ((F.framePassage Pc₁ t)ᴴ * (Bm₁.l (Pi.single z 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) *
          (g ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))
        = (F.framePassage Pc₁ t)ᴴ * ((Bm₁.l (Pi.single z 1) * g) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) := by
          rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
      _ = (F.framePassage Pc₁ t)ᴴ * ((g ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
          (Bm.l (Pi.single z 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) := by
          rw [← hg, ← mul_kronecker_mul, Matrix.one_mul]
      _ = _ := by rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  ext ⟨p, y1⟩ c
  rw [← F.tupJoin_tupSplit t bundleSort p]
  generalize (F.tupSplit t bundleSort p).1 = z
  generalize (F.tupSplit t bundleSort p).2 = zt
  have e := congrFun (congrFun (hblk z) (zt, y1)) c
  have l1 : (frontW t Bm₁ Pc₁ * (g ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) (F.tupJoin t bundleSort z zt, y1) c =
      (((F.framePassage Pc₁ t)ᴴ * (Bm₁.l (Pi.single z 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) *
        (g ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) (zt, y1) c := by
    simp only [Matrix.mul_apply (M := frontW t Bm₁ Pc₁), frontW_block]
    rfl
  have r1 : (((1 : Matrix (F.Tup (CodeFamily.appendSort t bundleSort)) (F.Tup (CodeFamily.appendSort t bundleSort)) ℂ)
      ⊗ₖ g) * frontW t Bm Pc) (F.tupJoin t bundleSort z zt, y1) c =
      (((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ g) *
        ((F.framePassage Pc t)ᴴ * (Bm.l (Pi.single z 1) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))) (zt, y1) c := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, frontW_block]
  rw [l1, r1, e]

end Generic

section Bundle

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped ComplexOrder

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
  (B B₁ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)
  {f : Matrix B₁.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B₁.X f) (fl : Matrix B₁.L B.L ℂ) (hfl : IsLiftOf B.base B₁.base f fl)

section Front

variable {Pt : ℕ} (t : Fin (Pt + 1) → Bool)

include hf hfl in
/-- **Lemma 15.56(d) for the bundles**: the lift of `f` between the lifts over `𝒪 ⊗ ℛ` at the place of `𝒪` is
`f̲ ⊗ 1`. -/
theorem frontLift_isLiftOf :
    IsLiftOf (frontLift M xfer roots conj keep positive d B t) (frontLift M xfer roots conj keep positive d B₁ t) f
      (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
  have hd := (longer_lists M xfer roots conj keep positive d bundleSort t hpc B.X B.i B.hi B.hii).2.2.2.1
    B₁.X B₁.i B₁.hi B₁.hii f hf
  have he : fl = B₁.iᴴ * (f ⊗ₖ (1 : Matrix (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true])) ℂ)) * B.i :=
    isLiftOf_unique hpc hfl hd.1
  rw [he]
  exact hd.2

include hf hfl in
/-- **Lemma 15.59 at the place of `𝒪` in `𝒪 ⊗ ℛ`, the lifted maps**: the identifications `W` of the lifts with the
parts of the bundles carry the lift `f̲ ⊗ 1` of `f` to `1 ⊗ f̲`: `W₁ (f̲ ⊗ 1) = (1 ⊗ f̲) W`. -/
theorem partW_natural :
    partW M xfer roots conj keep positive d B₁ t * (fl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t bundleSort))
        ((shoreFamily M).Tup (CodeFamily.appendSort t bundleSort)) ℂ) ⊗ₖ fl) *
        partW M xfer roots conj keep positive d B t := by
  have hτ := longTau_natural M xfer roots conj keep positive d (n := 0) bundleSort t hpc B.X B₁.X B.i B.hi B.hii
    B₁.i B₁.hi B₁.hii hf fl hfl
  rw [longTau_eq_framePassage M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X B.i B.hi B.hii t,
    longTau_eq_framePassage M xfer roots conj keep positive d (n := 0) bundleSort hpc B₁.X B₁.i B₁.hi B₁.hii t] at hτ
  exact frontW_natural t (partBim M xfer roots conj keep positive d B) (partBim M xfer roots conj keep positive d B₁)
    (partCarrier M xfer roots conj keep positive d B) (partCarrier M xfer roots conj keep positive d B₁) fl
    (fun e => (hfl.1 e).1) hτ

end Front

end Bundle

end SymPlGH.Paper.Section15Steps
