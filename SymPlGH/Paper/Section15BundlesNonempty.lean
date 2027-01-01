module

public import SymPlGH.Paper.Section15BundlesPartCFamily
public import SymPlGH.Paper.Section15StepsLiftsAnchorProduct
public import SymPlGH.Paper.Section15StepsLiftsSecondWayWire
public import SymPlGH.Paper.Section15ConjPairsAlgebraic

@[expose] public section

/-!
# Lemma 15.72: the bundles of the family of Lemma 15.67(a) are not empty

A lift at a place of a nonempty object is not empty: its leg `φ` is an isometry onto `X ⊗ M`, and `M ≠ 0` at a
place. Each of the label wires of the grades, the centre, `J` and `J′` contains a nonzero vector fixed by its
projection (the cup, the unit `𝟙`), so its object is nonempty, and hence so is its bundle.

* `placeLift_nonempty`: the lift of a nonempty object at a place is nonempty;
* `nonempty_of_range_fixes`: the range of an isometry fixing a nonzero vector is nonempty;
* `partCFamily_bundle_nonempty`: **the bundles of the family of Lemma 15.67(a) are nonempty**.
-/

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
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The range of an isometry fixing a nonzero vector is nonempty**: if `ι ι^* v = v` with `v ≠ 0`, the source of
`ι` is not empty. -/
theorem nonempty_of_range_fixes {W Xo : Type} [Fintype W] [Fintype Xo] (incl : Matrix W Xo ℂ) {v : W → ℂ}
    (hv : (incl * inclᴴ) *ᵥ v = v) (hne : v ≠ 0) : Nonempty Xo := by
  by_contra h
  rw [not_nonempty_iff] at h
  apply hne
  rw [← hv]
  funext w
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The lift of a nonempty object at a place is nonempty**: its leg `φ` is an isometry onto `X ⊗ M`
(`φ^* φ = 1 ⊗ M`), and `M ≠ 0` at a place. -/
theorem placeLift_nonempty (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    [Nonempty Xo] : Nonempty Y.Λ.L := by
  by_contra hL
  rw [not_nonempty_iff] at hL
  obtain ⟨e⟩ := nonempty_tup_of_place hpc
  obtain ⟨-, -, htr, -, -⟩ := isPlace_legs hpc
  have hφ : Y.Λ.φ = 0 := by
    ext ⟨_, l⟩ _
    exact isEmptyElim l
  have hs := Y.Λ.φ_source
  rw [hφ, Matrix.conjTranspose_zero, Matrix.zero_mul] at hs
  have hP : legMs (q := q) sort pc = 0 := by
    ext m m'
    obtain ⟨x⟩ := ‹Nonempty Xo›
    have := congrFun (congrFun hs (x, m)) (x, m')
    simpa [Matrix.kroneckerMap_apply] using this.symm
  have := htr e
  rw [hP, Matrix.zero_mul, Matrix.trace_zero] at this
  exact shore_size_ne_zero M this.symm

end Shores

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

variable {M xfer roots conj keep positive d} in
/-- **A bundle of a nonempty object is nonempty**: its space is the space of the lift of the object. -/
theorem BundleData.nonempty {hpc : IsPlace M bundleSort pc}
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) [Nonempty B.X.Xo] : Nonempty B.L :=
  placeLift_nonempty hpc B.base

/-- **The bundles of the family of Lemma 15.67(a) are nonempty**: the label wires of the grades contain the cup, and
the centre, `J` and `J′` contain the unit `𝟙`, so their objects are nonempty, and the lift of a nonempty object at
a place is nonempty. -/
theorem partCFamily_bundle_nonempty (hpc : IsPlace M bundleSort pc) (t : PartCIndex) :
    Nonempty (partCFamily M xfer roots conj keep positive d hpc t).B.L := by
  rcases t with b | _ | (_ | _)
  · have : Nonempty (gradeLabelBundle M xfer roots conj keep positive d hpc b).X.Xo :=
      nonempty_of_range_fixes (gradeLabelIso d b)
        (by rw [gradeLabelIso_proj]; exact gradeLabelProj_mulVec_cup b) (letterCupVec_ne b)
    exact (gradeLabelBundle M xfer roots conj keep positive d hpc b).nonempty
  · have : Nonempty (centreBundle M xfer roots conj keep positive d hpc).X.Xo :=
      nonempty_of_range_fixes (centreBundle M xfer roots conj keep positive d hpc).X.incl
        (by rw [centreRange_range xfer conj keep]; exact (centreProj_spec d true).2.2.2.2)
        (fun h => one_ne_zero (congrFun h (stringWire_nonempty' (d := d) (loopWord true)).some))
    exact (centreBundle M xfer roots conj keep positive d hpc).nonempty
  · have : Nonempty (conjPairsBundle M xfer roots conj keep positive d hpc).X.Xo :=
      conjPairsBundle_Xo_nonempty M xfer roots conj keep positive d hpc
    exact (conjPairsBundle M xfer roots conj keep positive d hpc).nonempty
  · have : Nonempty (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.Xo :=
      nonempty_of_range_fixes (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl
        (by rw [pairLoopsRange_range xfer conj keep]; exact (pairLoopsProj_spec d true).2.2.2.2)
        (fun h => one_ne_zero (congrFun h (stringWire_nonempty' (d := d) (loopWord true ++ loopWord true)).some))
    exact (pairLoopsBundle M xfer roots conj keep positive d hpc true).nonempty

end SymPlGH.Paper.Section15Steps
