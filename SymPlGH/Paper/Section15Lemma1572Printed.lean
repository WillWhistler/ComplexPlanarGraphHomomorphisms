module

public import SymPlGH.Paper.Section15Lemma1572IIIPrinted
public import SymPlGH.Paper.Section15BundlesNonempty

/-!
# Lemma 15.72 at the family of Lemma 15.67(a)

The bundles of the family are nonempty (`partCFamily_bundle_nonempty`), so the length of the adjoined frame is a
successor and clause (iii) holds as printed.

* `realisableCentralProj_inNumberedC`: **every realisable central projection lies in `𝒞`**;
* `numbered_cuts_under_minimalRealisable`: **the cuts under a minimal realisable central projection** are finitely
  many orthogonal central projections with the sum `k`, every element of `𝒞` a scalar on each;
* `lemma_15_72_iii_printedFamily`: **Lemma 15.72(iii)** at the family of Lemma 15.67(a).

Paper: Lemma 15.72; Lemma 15.67.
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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

/-- The family of Lemma 15.67(a) has a nonempty bundle. -/
theorem partCFamily_exists_nonempty :
    ∃ t, Nonempty (partCFamily M xfer roots conj keep positive d hpc t).B.L :=
  ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩

/-- **Every realisable central projection lies in `𝒞`** (Lemma 15.72(iii)): for a realisable central projection `z`
of `𝒩`, the two actions of `z` agree on the lift, at every place, of every object of grade zero. -/
theorem realisableCentralProj_inNumberedC
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {z : Fin k → ℂ}
    (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z) :
    InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z :=
  realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
    (partCFamily_exists_nonempty M xfer roots conj keep positive d hpc) R O hz

/-- **The cuts under a minimal realisable central projection** (Lemma 15.72(iii)): the minimal projections of `𝒞`
below `k` are finitely many orthogonal central projections with the sum `k`, and every element of `𝒞` is a scalar on
each of them. -/
theorem numbered_cuts_under_minimalRealisable
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {kk : Fin k → ℂ}
    (hk : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk) :
    ∃ S : Finset (Fin k → ℂ), (∀ e, e ∈ S ↔ IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) R O kk e) ∧
      kk = ∑ e ∈ S, e ∧ (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → regAlgProd (frobRegAlg R) e e' = 0) ∧
      (∀ e ∈ S, ∀ z, InNumberedC M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) R O z → ∃ c : ℂ, regAlgProd (frobRegAlg R) e z = c • e) :=
  numbered_cuts_under_minimalRealisable_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
    (partCFamily_exists_nonempty M xfer roots conj keep positive d hpc) R O hk

/-- **Lemma 15.72(iii)** at the family of Lemma 15.67(a), over `ℂ`: the finite test, `𝒞` a commutative algebra closed
under adjoints, the agreement on `𝒩 ⊗ X`, the closed diagrams of the lifts, the cuts under a projection of `𝒞`; every
realisable central projection lies in `𝒞`; and the cuts under a minimal realisable central projection are finitely
many orthogonal central projections with the sum `k`, each in `𝒞`, every element of `𝒞` a scalar on each. -/
theorem lemma_15_72_iii_printedFamily
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) :
    type_of% (lemma_15_72_iii_printed_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
      (partCFamily_exists_nonempty M xfer roots conj keep positive d hpc) R O) :=
  lemma_15_72_iii_printed_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
    (partCFamily_exists_nonempty M xfer roots conj keep positive d hpc) R O

end SymPlGH.Paper.Section15Steps
