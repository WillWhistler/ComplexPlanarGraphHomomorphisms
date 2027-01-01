module

public import SymPlGH.Paper.Section15StepsBundlesCoarseWireLonger

/-!
# Section 15.11, group D10: the coarse label wires pass the bundle by the passage of the further list (Lemma 15.57)

With one further number of the kind `b` (lists `![b]`):

* `GradeZeroRange.longer_keepsAll`: an object read over the longer lists is kept by its passages;
* `coarse_objectComm`: the projection onto an object of grade zero commutes with the passages of the coarse codes
  through its string (Lemma 15.56, (iv), read through `F.Tup ![b] ≃ F.X b`), the hypothesis `hX` of `bundleCarrier`;
* `bundleCarrierOf`: the carrier of the bundle, with the hypotheses of `bundleCarrier` discharged;
* `bundleCarrier_pass`, `bundleCarrierOf_pass`: the passage of the code `b` through the bundle is the passage `τ` of the further list `![b]`
  through the lift (Lemma 15.56, (v)), relabelled by `F.Tup ![b] ≃ F.X b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.StepsClassChannelAt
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
  {n : ℕ} (s : Fin (n + 2) → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **An object read over the longer lists is kept by its passages** at every padded string. -/
theorem GradeZeroRange.longer_keepsAll {Pt : ℕ} (t : Fin Pt → Bool) (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T))) :
    (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
      positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T))).KeepsAll :=
  GradeZeroRange.keepsAll xfer conj keep _

/-- **The projection onto an object of grade zero commutes with the passage of the code `c` through its string**
(Lemma 15.56, (iv), with one further number of the kind `c`). -/
theorem coarse_objectComm (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (c : Bool) :
    ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) ((shoreFamily M).X c) ℂ)) *
        (wordCarrier M d X.word).pass c =
      (wordCarrier M d X.word).pass c *
        ((1 : Matrix ((shoreFamily M).X c) ((shoreFamily M).X c) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) := by
  have h := objRho_comm M d ![c] hpc (longer_finePass M xfer roots conj keep positive d s ![c] hpc) X
    (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s ![c] hpc X)
  have hQ : (X.incl * X.inclᴴ)ᴴ = X.incl * X.inclᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have h' := congrArg conjTranspose h
  simp only [listRhoPass, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    hQ] at h'
  rw [framePassage_one, kron_one_mul_relabel, mul_one_kron_relabel] at h'
  exact (submatrix_relabel_inj _ _ _ h').symm

/-- **The carrier of the bundle of an object of grade zero** (Lemma 15.57): `bundleCarrier` with its two hypotheses
discharged by Lemma 15.56, for an isometry `i` onto the range of the projection of the lift. -/
def bundleCarrierOf (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (cc : ℝ) {Lb : Type} [Fintype Lb] [DecidableEq Lb]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) Lb ℂ)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc cc (X.pass [])) : (shoreFamily M).Carrier Lb :=
  bundleCarrier (M := M) (d := d) (s := s) (L := X.word) X.iso hi
    (coarse_objectComm M xfer roots conj keep positive d s hpc X)
    (fun b => by rw [hii]; exact hostPi_beside3_comm M xfer roots conj keep positive d s cc hpc X b)

/-- **The passage of the code `b` through the bundle is the passage `τ` of the further list `![b]` through the lift**
(Lemma 15.56, (v); Lemma 15.57), relabelled by `F.Tup ![b] ≃ F.X b`. -/
theorem bundleCarrier_pass (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    {Lb : Type} [Fintype Lb] [DecidableEq Lb]
    {i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) Lb ℂ}
    (hi : iᴴ * i = 1)
    (hX : ∀ c, ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) * (wordCarrier M d X.word).pass c =
      (wordCarrier M d X.word).pass c * ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (X.incl * X.inclᴴ)))
    (hPi : ∀ c, ((i * iᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) *
        beside3 ((legHCarrier M s).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d X.word).pass c) X.incl) ((legMCarrier M s).pass c)) =
      beside3 ((legHCarrier M s).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d X.word).pass c) X.incl) ((legMCarrier M s).pass c)) *
        ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (i * iᴴ)))
    (b : Bool) :
    longTau M s ![b] (longerPassN M xfer roots conj keep positive d s ![b] hpc X) i =
      ((bundleCarrier (M := M) (d := d) (s := s) (L := X.word) X.iso hi hX hPi).pass b).submatrix
        (Prod.map id (oneTupEquiv b)) (Prod.map (oneTupEquiv b) id) := by
  have e := besidePass_one M d s X.incl b (L := X.word)
  have e1 : longTau M s ![b] (longerPassN M xfer roots conj keep positive d s ![b] hpc X) i =
      dispCompress (besidePass (shoreFamily M) ![b]
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s
          (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) ![b]))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false]) ![b]))
        (successiveCarrierPassage (objRhoOf M d X.word X.incl ![b])ᴴ
          (longPhi (shoreFamily M) s ![b] ((shoreKindCharts M).strCarrier [true])))) i := rfl
  rw [e1, e, dispCompress_reindexLabel]
  congr 1
  unfold bundleCarrier
  rw [carrierCompress_pass]
  change _ = dispCompress ((coarseAmb M d s X.word).pass b) (coarseEmbed M d s X.word X.incl i)
  unfold coarseEmbed
  rw [dispCompress_mul, dispCompress_mul]
  simp only [CodeFamily.Carrier.tensor_pass]
  rw [dispCompress_besideSwap, dispCompress_beside3_incl]

/-- **The passage of the code `b` through the bundle of an object is the passage `τ` of the further list `![b]`**
(Lemma 15.56, (v); Lemma 15.57). -/
theorem bundleCarrierOf_pass (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (cc : ℝ) {Lb : Type} [Fintype Lb] [DecidableEq Lb]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) Lb ℂ)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc cc (X.pass [])) (b : Bool) :
    longTau M s ![b] (longerPassN M xfer roots conj keep positive d s ![b] hpc X) i =
      ((bundleCarrierOf M xfer roots conj keep positive d s hpc X cc i hi hii).pass b).submatrix
        (Prod.map id (oneTupEquiv b)) (Prod.map (oneTupEquiv b) id) :=
  bundleCarrier_pass M xfer roots conj keep positive d s hpc X hi _ _ b

end SymPlGH.Paper.Section15Steps
