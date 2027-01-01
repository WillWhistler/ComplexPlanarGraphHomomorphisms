module

public import SymPlGH.Paper.Section15Lemma1572WholeListFinal

/-!
# Lemma 15.72(iii) as printed, at the family of Lemma 15.67(a)

The printed clause (iii) of Lemma 15.72 at the algebra `𝒩` of numberings of the joint family of the label wires of
the grades, the centre, `J` and `J′` with the coarse label wires, over `ℂ`, at every coordinates, every resolution of
the regular frame and every opening of the coarse classes.

* `MinimalRealisableCentralProj`: a minimal realisable central projection;
* `numbered_cuts_under_minimalRealisable_of_nonempty`: the cuts under a minimal realisable central projection;
* `lemma_15_72_iii_printed_of_nonempty`: **Lemma 15.72(iii)**: the finite test, `𝒞` a commutative algebra closed under
  adjoints, the agreement on `𝒩 ⊗ X`, the closed diagrams, every realisable central projection in `𝒞`, and the cuts
  under a minimal realisable central projection.

Paper: Lemma 15.72(iii) (clause (CU); step 15.p.9.cuts); Lemma 15.67; Lemma 15.67.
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


/-- **A minimal realisable central projection** of `𝒩`: nonzero, with no nonzero realisable central projection strictly
below it. -/
def MinimalRealisableCentralProj
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (kk : Fin k → ℂ) : Prop :=
  RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk ∧ kk ≠ 0 ∧
    ∀ k', RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k' →
      regAlgProd (frobRegAlg R) k' kk = k' → k' = 0 ∨ k' = kk

/-- **The cuts under a minimal realisable central projection** (Lemma 15.72(iii)), given one nonempty bundle of the
family. -/
theorem numbered_cuts_under_minimalRealisable_of_nonempty
    (hne : ∃ t, Nonempty (partCFamily M xfer roots conj keep positive d hpc t).B.L)
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {kk : Fin k → ℂ}
    (hk : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk) :
    ∃ S : Finset (Fin k → ℂ), (∀ e, e ∈ S ↔ IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) R O kk e) ∧
      kk = ∑ e ∈ S, e ∧ (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → regAlgProd (frobRegAlg R) e e' = 0) ∧
      (∀ e ∈ S, ∀ z, InNumberedC M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) R O z → ∃ c : ℂ, regAlgProd (frobRegAlg R) e z = c • e) :=
  numbered_cuts_under_realisable_of_nonempty M xfer roots conj keep positive d lxfer hpc hper hne R O hk.1

/-- **Lemma 15.72(iii)** at the family of Lemma 15.67(a), over `ℂ`, given one nonempty bundle of the family: the
clauses of `lemma_15_72_iii_partC` (the finite test, `𝒞` a commutative algebra closed under adjoints, the agreement
on `𝒩 ⊗ X`, the closed diagrams of the lifts, the cuts under a projection of `𝒞`); every realisable central
projection lies in `𝒞`; and the cuts under a minimal realisable central projection are finitely many orthogonal
central projections with the sum `k`, each in `𝒞`, every element of `𝒞` a scalar on each. -/
theorem lemma_15_72_iii_printed_of_nonempty
    (hne : ∃ t, Nonempty (partCFamily M xfer roots conj keep positive d hpc t).B.L)
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) :
    type_of% (lemma_15_72_iii_partC M xfer roots conj keep positive d lxfer hpc R O) ∧
    (∀ z, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z) ∧
    (∀ kk, MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk →
      ∃ S : Finset (Fin k → ℂ), (∀ e, e ∈ S ↔ IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) R O kk e) ∧
        kk = ∑ e ∈ S, e ∧ (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → regAlgProd (frobRegAlg R) e e' = 0) ∧
        (∀ e ∈ S, ∀ z, InNumberedC M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) R O z → ∃ c : ℂ, regAlgProd (frobRegAlg R) e z = c • e)) :=
  ⟨lemma_15_72_iii_partC M xfer roots conj keep positive d lxfer hpc R O,
    fun z hz => realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper hne R O hz,
    fun kk hk => numbered_cuts_under_minimalRealisable_of_nonempty M xfer roots conj keep positive d lxfer hpc hper hne
      R O hk⟩

end SymPlGH.Paper.Section15Steps
