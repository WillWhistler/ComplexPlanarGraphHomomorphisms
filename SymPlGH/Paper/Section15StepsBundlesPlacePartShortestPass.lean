module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartShortest
public import SymPlGH.Paper.Section15StepsBundlesPlacePartFree

/-!
# Section 15.11, Lemma 15.59 over the shortest lists: the passage of the empty further list, and the passages of the
# lift on the free modules

With no further numbers the passage `τ` of the further list `ℛ` through the lift is the identity, by the unit law of
the action of `ℛ` (`ℛ` acts by scalars), and the passage of the lift over `𝒪 ⊗ ℛ` through a string `T`, read on the
free modules, is the passage `R̲_{X,T}` of the bundle beside the identity of `ℛ` (Lemmas 15.56 and 15.59).

* `passLeftAct_nil_apply`, `listLeft_nil_star`: the empty list;
* `shortTau_eq`: `τ = 1`, the passage of the empty list through the bundle;
* `shortPass`, `shortLift_pass_free`: the passages of the lift on the free modules.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Nil

variable {F : CodeFamily Bool} (t : Fin 0 → Bool)

/-- The action of the empty list through a passage, in entries. -/
theorem passLeftAct_nil_apply {W : Type} [Fintype W] [DecidableEq W] (Ψ : Matrix (W × F.Tup t) (F.Tup t × W) ℂ)
    (ρ : F.Tup t → ℂ) (p q : W × F.Tup t) :
    passLeftAct (F.frameMul t) Ψ ρ p q = ρ (tupNil t) * Ψ (p.1, tupNil t) (tupNil t, q.1) := by
  have : Subsingleton (F.Tup t) := ⟨tup_nil_eq t⟩
  simp only [passLeftAct, Matrix.of_apply, CodeFamily.frameMul_zero, one_mul, Fintype.sum_subsingleton _ (tupNil t)]
  ring

/-- **The left multiplications of the empty list have adjoint left multiplications.** -/
theorem listLeft_nil_star (η : F.Tup t → ℂ) : (listLeft F t η)ᴴ = listLeft F t (star η) := by
  have : Subsingleton (F.Tup t) := ⟨tup_nil_eq t⟩
  ext z x
  simp only [Matrix.conjTranspose_apply, listLeft, leftMulM, Matrix.of_apply, CodeFamily.frameMul_zero, one_mul,
    Fintype.sum_subsingleton _ (tupNil t), Pi.star_apply]

end Nil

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
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) (t : Fin 0 → Bool)

/-- **With no further numbers the passage `τ` of the further list through the bundle is the identity**, the cable of
no passages: the unit law of the action of the empty list, which acts by scalars. -/
theorem shortTau_eq :
    longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i =
      (shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) t := by
  have hlt := (longer_actions M xfer roots conj keep positive d bundleSort t hpc B.X
    (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X) B.i B.hi B.hii).2.1
    (Pi.single (tupNil t) 1)
  rw [tailAct_nil bundleSort t (shortBim M xfer roots conj keep positive d B t).isLeftActionOf] at hlt
  ext ⟨x, a⟩ ⟨c, x'⟩
  have e := congrFun (congrFun hlt (x, tupNil t)) (x', tupNil t)
  rw [passLeftAct_nil_apply] at e
  rw [tup_nil_eq t a (tupNil t), tup_nil_eq t c (tupNil t), framePassage_nil_apply]
  simp only [Pi.single_eq_same, one_smul, one_mul] at e
  rw [← e]
  simp [Matrix.one_apply]

/-- **The passage of the lift over `𝒪 ⊗ ℛ`, `ℛ` empty, through a string.** -/
abbrev shortPass (T : List Bool) :
    Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t bundleSort) × strType q T) × (B.L × (shoreFamily M).Tup t))
      ((B.L × (shoreFamily M).Tup t) × ((shoreFamily M).Tup (CodeFamily.appendSort t bundleSort) × strType q T)) ℂ :=
  (shortLift M xfer roots conj keep positive d B t).R T

/-- **Lemma 15.56 on the free modules, for the bundle and no further numbers**: the passage of the lift over
`𝒪 ⊗ ℛ`, `ℛ` empty, through a string `T`, read on the free modules, is `(R̲_{X,T} ⊗ 1)(1 ⊗ c_{ℛ,T})`. -/
theorem shortLift_pass_free (T : List Bool) :
    ((freeLA (CodeFamily.appendSort t bundleSort) (strType q T) ((shoreKindCharts M).strCarrier T)
        (shortBim M xfer roots conj keep positive d B t).l)ᴴ * shortPass M xfer roots conj keep positive d B t T *
        freeRA (CodeFamily.appendSort t bundleSort) (strType q T) (shortBim M xfer roots conj keep positive d B t).r).submatrix
        (Equiv.prodAssoc (strType q T) B.L ((shoreFamily M).Tup t)) (Equiv.prodAssoc B.L ((shoreFamily M).Tup t) (strType q T)).symm =
      ((show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t).submatrix
          (Equiv.prodAssoc B.L (strType q T) ((shoreFamily M).Tup t)) id := by
  have hk := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort t hpc B.X
  have hact := longer_actions M xfer roots conj keep positive d bundleSort t hpc B.X hk B.i B.hi B.hii
  have hu := CodeFamily.cablePass_unitary (fun i => (partCarrier M xfer roots conj keep positive d B).pass (t i))
    (fun i => (partCarrier M xfer roots conj keep positive d B).magic (t i))
  have hτ1 : longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i *
      (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i)ᴴ = 1 := by
    rw [shortTau_eq]; exact hu.1
  have hτ2 : (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i)ᴴ *
      longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i = 1 := by
    rw [shortTau_eq]; exact hu.2
  exact longerPass_free_gen (shoreFamily_mixedLiteral (M := M)) ((shoreKindCharts M).strCarrier T)
    (fun a => ⟨_, listLeft_nil_star t _⟩)
    (shortBim M xfer roots conj keep positive d B t).isRightActionOf
    (shortBim M xfer roots conj keep positive d B t).isLeftActionOf
    B.base.Λ.bim.isRightActionOf _ hτ1 hτ2 (fun ρ => hact.2.1 (Pi.single ρ 1))
    _ ((shortLift M xfer roots conj keep positive d B t).isPass T).1
    ((shortLift M xfer roots conj keep positive d B t).isPass T).2.1
    _ (B.base.isPass T).1 (B.base.isPass T).2.1
    (longer_passages M xfer roots conj keep positive d bundleSort t hpc B.X hk B.i B.hi B.hii
      (fun T => strPassT_core M xfer roots conj keep positive d bundleSort t _ hpc B.X hk T) T)

end Bundle

end SymPlGH.Paper.Section15Steps
