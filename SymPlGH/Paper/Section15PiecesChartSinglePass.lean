module

public import SymPlGH.Paper.Section15PiecesChartSingleton

/-!
# Passage and right action on a one-letter word of lifts

Removing the empty tail identifies the word passage with the bundle
passage. The entries of the numbered right action then agree as well.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix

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

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  {k : ℕ} (R : Cs.FrameResolution k)

/-- Erasing the empty tail of a singleton word recovers the passage of its bundle. -/
theorem chartSingle_pass (B : LiftObj M xfer roots conj keep positive d hpc) :
    let w := chartSingleWord M xfer roots conj keep positive d hpc B
    wordPass M xfer roots conj keep positive d lxfer hpc R [B] =
      (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)).submatrix
        (Equiv.prodCongr w (Equiv.refl _)) (Equiv.prodCongr (Equiv.refl _) w) := by
  intro w
  rw [wordPass_cons, wordPass_nil]
  ext ⟨u, a⟩ ⟨b, v⟩
  let c := R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)
  change ∑ t, c (u.1, t) (b, v.1) * (if a = t then 1 else 0) = c (u.1, a) (b, v.1)
  simp

/-- The right action on a singleton word is the right action on its bundle, in the singleton coordinates. -/
theorem chartSingle_right (B : LiftObj M xfer roots conj keep positive d hpc) (z : Fin k → ℂ) :
    let s := chartSingleLift M xfer roots conj keep positive d hpc k B
    wordRight M xfer roots conj keep positive d lxfer hpc R [B] z =
      (liftRight M xfer roots conj keep positive d lxfer hpc R B z).submatrix s s := by
  intro s
  have hp := chartSingle_pass M xfer roots conj keep positive d lxfer hpc R B
  unfold wordPass at hp
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [wordRight, liftRight, numberedRightAct, frobRefPass, Matrix.of_apply,
    Matrix.submatrix_apply, Matrix.conjTranspose_apply, hp]
  rfl

end SymPlGH.Paper.Section15Steps

