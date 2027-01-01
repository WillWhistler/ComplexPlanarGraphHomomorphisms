module

public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYB
public import SymPlGH.Paper.Section15StepsBundlesCodeYB
public import SymPlGH.Paper.Section15StepsBundlesCrossRealised

/-!
# Section 15.11, Lemma 15.57: the passage of one bundle through another is natural for the coarse label wires

Let `P_X` be the carrier of the codes on the bundle `X̲` (`bundleCodeCarrier`: the code `b` passes by `τ_b`). Then:

* the passage `R̲_{X,T}` of a bundle through a string is a map of carriers `P_X ⊗ Q_T → Q_T ⊗ P_X`, by the Yang–Baxter
  relation of the coarse label wires with the bundle and the string (`bundlePass_hom`);
* the passage `R̲_{X,Y}` of one bundle through another is a map of carriers `P_X ⊗ P_Y → P_Y ⊗ P_X`: it is read through
  `z = c ρ_Y` as `H_X = (1 ⊗ τ_X^*)(R̲_{X,T_Y} ⊗ 1)`, a map of carriers (`bundleCross_hom`);
* hence, for every further list `ℛ` on the kinds `t`, with `τ_X` the passage of `ℛ` through `X̲` (Lemma 15.56),
  `(1 ⊗ τ_X)(τ_Y ⊗ 1)(1 ⊗ R̲_{X,Y}) = (R̲_{X,Y} ⊗ 1)(1 ⊗ τ_Y)(τ_X ⊗ 1)` (`bundleCross_coarse_yb`), and at `t = ![b]`
  the Yang–Baxter relation of two bundles with the coarse label wire `b` (`bundleCross_code_yb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Paper.Section15 (tupCarrier)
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **The carrier of the codes on the bundle**: the code `b` passes `X̲` by `τ_b` (`bundleCarrierOf`). -/
abbrev bundleCodeCarrier : (shoreFamily M).Carrier B.L :=
  liftCarrier M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X B.i B.hi B.hii

/-- **The passage of any further list through the bundle is the cable of the coarse passages** (Lemma 15.56, 15.57). -/
theorem bundleTau_eq_framePassage {Pt : ℕ} (t : Fin (Pt + 1) → Bool) :
    longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i =
      (shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) t :=
  longTau_eq_framePassage M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X B.i B.hi B.hii t

/-- **The passage of a bundle through a string is a map of carriers** `P_X ⊗ Q_T → Q_T ⊗ P_X`: the Yang–Baxter relation
of every coarse label wire with the bundle and the string (Lemma 15.57). -/
theorem bundlePass_hom (T : List Bool) :
    CodeFamily.Carrier.Hom ((bundleCodeCarrier M xfer roots conj keep positive d B).tensor
        ((shoreKindCharts M).strCarrier T))
      (((shoreKindCharts M).strCarrier T).tensor (bundleCodeCarrier M xfer roots conj keep positive d B))
      (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) := by
  refine carrierHom_of_crossYB_one _ fun b => crossYB_of_stringForm _ ![b] ?_
  have h := bundleCode_yb M xfer roots conj keep positive d B b T
  rw [show bundleTau M xfer roots conj keep positive d hpc B.X B.i b =
      (shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) ![b] from
    bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 0) ![b]] at h
  exact h

/-- **Lemma 15.57, the passage of one bundle through another is a map of carriers** `P_X ⊗ P_Y → P_Y ⊗ P_X`: read
through `z = c ρ_Y` it is `H_X = (1 ⊗ τ_X^*)(R̲_{X,T_Y} ⊗ 1)` (`bundleCross_compress`), and `z`, `R̲_{X,T_Y}` and
`τ_X = framePassage P_X 𝒪` are maps of carriers. -/
theorem bundleCross_hom (lxfer : LocalToFine D period M.X hl hr) :
    CodeFamily.Carrier.Hom ((bundleCodeCarrier M xfer roots conj keep positive d B).tensor
        (bundleCodeCarrier M xfer roots conj keep positive d B'))
      ((bundleCodeCarrier M xfer roots conj keep positive d B').tensor
        (bundleCodeCarrier M xfer roots conj keep positive d B))
      (bundleCross M xfer roots conj keep positive d B B') := by
  obtain ⟨hν, hg, -⟩ := Corner.placeRealisation_of M xfer roots conj keep positive d (n := 0) bundleSort hpc
    (longerBaseLift M xfer roots conj keep positive d bundleSort hpc B'.X B'.i B'.hi B'.hii)
  have hτ : CodeFamily.Carrier.Hom ((tupCarrier (shoreFamily M) bundleSort).tensor
        (bundleCodeCarrier M xfer roots conj keep positive d B))
      ((bundleCodeCarrier M xfer roots conj keep positive d B).tensor (tupCarrier (shoreFamily M) bundleSort))
      (bundleTauPair M xfer roots conj keep positive d B) := by
    rw [bundleTauPair, bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 1) bundleSort]
    exact SymPlGH.Paper.Section15.framePassage_hom (shoreFamily M) bundleSort _
  refine carrierHom_of_stringListPass (bundlePass_hom M xfer roots conj keep positive d B _) hτ
    (liftReal_hom M xfer roots conj keep positive d (n := 0) bundleSort hpc B'.X B'.i B'.hi B'.hii)
    (Complex.ofReal_ne_zero.mpr hν.ne') hg
    (SymPlGH.Paper.Section15.framePassage_hom (shoreFamily M) bundleSort _)
    (framePassage_unitary (shoreFamily M) bundleSort _).2 _ ?_
  rw [← stringListPass_eq]
  exact bundleCross_compress M xfer roots conj keep positive d B B' lxfer

/-- **Lemma 15.57, two bundles and a further list satisfy the Yang–Baxter relation**: for every further list `ℛ` on the
kinds `t`, with `τ_X : ℛ ⊗ X̲ → X̲ ⊗ ℛ` its passage through the bundle (Lemma 15.56),
`(1 ⊗ τ_X)(τ_Y ⊗ 1)(1 ⊗ R̲_{X,Y}) = (R̲_{X,Y} ⊗ 1)(1 ⊗ τ_Y)(τ_X ⊗ 1)` on `ℛ ⊗ X̲ ⊗ Y̲`. -/
theorem bundleCross_coarse_yb (lxfer : LocalToFine D period M.X hl hr) {Pt : ℕ} (t : Fin (Pt + 1) → Bool) :
    ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ
        longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i).submatrix
        (Equiv.prodAssoc B'.L B.L ((shoreFamily M).Tup t)) id *
      (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B'.X) B'.i ⊗ₖ
          (1 : Matrix B.L B.L ℂ)).submatrix (Equiv.prodAssoc B'.L ((shoreFamily M).Tup t) B.L).symm
        (Equiv.prodAssoc ((shoreFamily M).Tup t) B'.L B.L).symm *
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
        bundleCross M xfer roots conj keep positive d B B') =
    (bundleCross M xfer roots conj keep positive d B B' ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ
        longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B'.X) B'.i).submatrix
        (Equiv.prodAssoc B.L B'.L ((shoreFamily M).Tup t)) id *
      (longTau M bundleSort t (longerPassN M xfer roots conj keep positive d bundleSort t hpc B.X) B.i ⊗ₖ
          (1 : Matrix B'.L B'.L ℂ)).submatrix (Equiv.prodAssoc B.L ((shoreFamily M).Tup t) B'.L).symm
        (Equiv.prodAssoc ((shoreFamily M).Tup t) B.L B'.L).symm := by
  rw [bundleTau_eq_framePassage M xfer roots conj keep positive d B t,
    bundleTau_eq_framePassage M xfer roots conj keep positive d B' t]
  exact crossYB_of_hom _ (bundleCross_hom M xfer roots conj keep positive d B B' lxfer) t

/-- **Lemma 15.57, two bundles and a coarse label wire satisfy the Yang–Baxter relation**: the code `b` passes the
bundles by `τ_b`, and `(1 ⊗ τ_{b,X})(τ_{b,Y} ⊗ 1)(1 ⊗ R̲_{X,Y}) = (R̲_{X,Y} ⊗ 1)(1 ⊗ τ_{b,Y})(τ_{b,X} ⊗ 1)`. -/
theorem bundleCross_code_yb (lxfer : LocalToFine D period M.X hl hr) (b : Bool) :
    ((1 : Matrix B'.L B'.L ℂ) ⊗ₖ bundleTau M xfer roots conj keep positive d hpc B.X B.i b).submatrix
        (Equiv.prodAssoc B'.L B.L ((shoreFamily M).Tup ![b])) id *
      (bundleTau M xfer roots conj keep positive d hpc B'.X B'.i b ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc B'.L ((shoreFamily M).Tup ![b]) B.L).symm
        (Equiv.prodAssoc ((shoreFamily M).Tup ![b]) B'.L B.L).symm *
      ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ
        bundleCross M xfer roots conj keep positive d B B') =
    (bundleCross M xfer roots conj keep positive d B B' ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ bundleTau M xfer roots conj keep positive d hpc B'.X B'.i b).submatrix
        (Equiv.prodAssoc B.L B'.L ((shoreFamily M).Tup ![b])) id *
      (bundleTau M xfer roots conj keep positive d hpc B.X B.i b ⊗ₖ (1 : Matrix B'.L B'.L ℂ)).submatrix
        (Equiv.prodAssoc B.L ((shoreFamily M).Tup ![b]) B'.L).symm
        (Equiv.prodAssoc ((shoreFamily M).Tup ![b]) B.L B'.L).symm :=
  bundleCross_coarse_yb M xfer roots conj keep positive d B B' lxfer (Pt := 0) ![b]

end SymPlGH.Paper.Section15Steps
