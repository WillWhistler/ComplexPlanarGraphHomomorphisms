module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartCrossPlace

/-!
# Section 15.11, Lemma 15.59: between the parts at two places, the passage of the bundles is that of the lifts

For bundles `X̲`, `Y̲`, places `c`, `c'` of a list algebra `𝒩` with further numbers (they may share a number), the
lifts `X^♮_c`, `Y^♮_{c'}` and their identifications `W_X`, `W_Y` with the parts `Θ_c(𝒩 ⊗ X̲)`, `Θ_{c'}(𝒩 ⊗ Y̲)`, let
`K_{X,Y} = B (W_X^* ⊗ i_Y) : (𝒩 ⊗ X̲) ⊗ Y̲ → X^♮_c ⊗_𝒩 Y^♮_{c'}`. Then `K_{X,Y}` is onto the product, and the passage
`c_{X,Y}` of the two lifts (15.liftcross) is the passage `R̲_{X,Y}` of the bundles beside `𝒩`:

  `c_{X,Y} K_{X,Y} = K_{Y,X} (1_𝒩 ⊗ R̲_{X,Y})`  (Lemma 15.59).

* `placeReal`, `placeReal_eq`, `placeReal_ins`: the realisation of the lift at `c'`, and its value on the generators;
* `placeCross`: `c_{X,Y}`;
* `placeCross_middle`: the passage of one bundle through another read through the realisation of the second, at the
  entries `γ_{c'}(e_a)` of the list at `c'` acting on the lift at `c`;
* `placeCross_generators`: `c_{X,Y} (i_X ⊗ i_Y) = B' (i_Y ⊗ i_X) R̲_{X,Y}`;
* `bundlePart_cross`: **Lemma 15.59, the passages of the lifts through one another**.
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
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool}

theorem kron_one_mul_onesInsR {A L R : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (ρ : Matrix A L ℂ) :
    (ρ ⊗ₖ (1 : Matrix R R ℂ)) * onesInsR L R =
      (Matrix.of fun (p : A × R) (q : A) => if p.1 = q then (1 : ℂ) else 0) * ρ := by
  ext ⟨a, r⟩ x
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, onesInsR, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

variable {N M' : ℕ} {s : Fin N → Bool} {s' : Fin M' → Bool} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A map of lists carried through a wire carries the free generators of the right action.** -/
theorem embed_adjRight_unitIns (P : F.Carrier Y) (γ : Matrix (F.Tup s') (F.Tup s) ℂ)
    (hγ : ((1 : Matrix Y Y ℂ) ⊗ₖ γ) * F.framePassage P s = F.framePassage P s' * (γ ⊗ₖ (1 : Matrix Y Y ℂ)))
    (a : F.Tup s) :
    (γ ⊗ₖ (1 : Matrix Y Y ℂ)) * (adjRight F s P (Pi.single a 1) * unitIns (F := F) s Y) =
      adjRight F s' P (γ *ᵥ Pi.single a 1) * unitIns (F := F) s' Y := by
  have h' : (γ ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.framePassage P s)ᴴ =
      (F.framePassage P s')ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ γ) := by
    calc (γ ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.framePassage P s)ᴴ
        = (F.framePassage P s')ᴴ * (F.framePassage P s' * (γ ⊗ₖ (1 : Matrix Y Y ℂ))) * (F.framePassage P s)ᴴ := by
          rw [← Matrix.mul_assoc _ (F.framePassage P s'), framePassage_adj_mul' P s', Matrix.one_mul]
      _ = (F.framePassage P s')ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ γ) := by
          rw [← hγ, Matrix.mul_assoc, Matrix.mul_assoc, framePassage_mul_adj' P s, Matrix.mul_one]
  rw [adjRight_single_unitIns, ← Matrix.mul_assoc, h', Matrix.mul_assoc, one_kron_mul_pointInsR,
    ← adjRight_mul_unitIns]

end Generic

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

section One

variable (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) (rest : Fin (k + 1) → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))

/-- **The object of grade zero at the place**, over `𝒩`: the object over `𝒪 ⊗ ℛ`, renumbered. -/
noncomputable abbrev placeRange :=
  Corner.GradeZeroRange.renumber M xfer roots conj keep positive d (hpA := isPlace_appended M bundleSort rest hpc)
    (hpB := hpB) (GradeZeroRange.longer M d rest B.X (fun T => Corner.bothSidesFP (N := (k + 1) + (0 + 1)) M xfer
      roots conj keep positive d (CodeFamily.appendSort rest bundleSort) (isPlace_appended M bundleSort rest hpc)
      (padded T)))

/-- **The realisation of the lift at the place** (Lemma 15.46), read out of the string of the object. -/
noncomputable abbrev placeReal : Matrix ((shoreFamily M).Tup sort × strType q (realPow (wordLen B.X.word)))
    (B.L × (shoreFamily M).Tup rest) ℂ :=
  realOf (placeReadout M d sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc)
    (Corner.bothSidesFP M xfer roots conj keep positive d sort hpB))
    (X := placeRange M xfer roots conj keep positive d B sort rest hpB)
    (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)

theorem placeReal_isRealisation :
    IsRealisation (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) (wordLen B.X.word)
      (placeReal M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) (placeScale pair B.X.word) :=
  Corner.placeRealisation_of M xfer roots conj keep positive d (n := k + 1) sort hpB
    (X := placeRange M xfer roots conj keep positive d B sort rest hpB) _

/-- **The realisation at `c` is that over `𝒪 ⊗ ℛ`, renumbered**: `ρ_c = (β ⊗ 1) Γ^* (ρ_X ⊗ 1)`. -/
theorem placeReal_eq :
    placeReal M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB =
      renumW β (strType q (realPow (wordLen B.X.word))) *
        longerReal M xfer roots conj keep positive d (n := 0) bundleSort rest hpc B.X B.i B.hi B.hii := by
  have hren := Corner.realOf_renumber M xfer roots conj keep positive d hβ hn (isPlace_appended M bundleSort rest hpc)
    hpB hreal hrealH (GradeZeroRange.longer M d rest B.X (fun T => Corner.bothSidesFP (N := (k + 1) + (0 + 1)) M xfer
      roots conj keep positive d (CodeFamily.appendSort rest bundleSort) (isPlace_appended M bundleSort rest hpc)
      (padded T))) (frontLift M xfer roots conj keep positive d B rest)
  have hlong := realOf_longer M xfer roots conj keep positive d (n := 0) bundleSort rest hpc B.X B.i B.hi B.hii
  exact hren.trans (congrArg (fun Zm : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort) ×
    strType q (realPow (wordLen B.X.word))) (B.L × (shoreFamily M).Tup rest) ℂ =>
      renumW β (strType q (realPow (wordLen B.X.word))) * Zm) hlong)

/-- **The realisation at `c` on the generators**: `ρ_c i_X = ∑_a r(γ_c(e_a)) (𝟙 ⊗ G_a)`, `G_a = z(· ⊗ e_a)`,
`z = c ρ_X`. -/
theorem placeReal_ins :
    placeReal M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB *
        onesInsR B.L ((shoreFamily M).Tup rest) =
      ∑ a, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word)))
          ((β * appendEmb (shoreFamily M) bundleSort rest) *ᵥ Pi.single a 1) *
        unitIns (F := shoreFamily M) sort (strType q (realPow (wordLen B.X.word))) *
        ((pointInsR (F := shoreFamily M) bundleSort (strType q (realPow (wordLen B.X.word))) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B) := by
  set T := realPow (wordLen B.X.word) with hT
  have hγ := framePassage_embed (shoreFamily M) bundleSort rest ((shoreKindCharts M).strCarrier T)
    (renumPasses_of_natural hn _) (β := β)
  rw [placeReal_eq, longerReal, Matrix.mul_assoc, Matrix.mul_assoc, kron_one_mul_onesInsR, ← Matrix.mul_assoc
    (longOut (shoreFamily M) bundleSort rest ((shoreKindCharts M).strCarrier T))ᴴ, longOut_adj_ones,
    ← Matrix.mul_assoc, renumW, ← mul_kronecker_mul, Matrix.one_mul]
  have hb : longerBaseReal M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii = _ :=
    bundleReal_free M xfer roots conj keep positive d B
  rw [hb]
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, embed_adjRight_unitIns _ _ hγ a]
  simp only [Matrix.mul_assoc]
  rfl

end One

section Two

variable (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc) (lxfer : LocalToFine D period M.X hl hr) {k : ℕ} (sort : Fin (k + 1 + 2) → Bool)
  (rest : Fin (k + 1) → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))
  (rest' : Fin (k + 1) → Bool)
  {β' : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest' bundleSort)) ℂ}
  (hβ' : ListIso β') (hn' : ListPassNatural β')
  (hreal' : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest' bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β')
  (hrealH' : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest' bundleSort)) β'ᴴ)
  (hpB' : IsPlace M sort (β' *ᵥ (shoreFamily M).appendedConst rest' bundleSort pc))

/-- **`c_{X,Y}`**: the passage of the lift of `X̲` at `c` through the lift of `Y̲` at `c'` (15.liftcross). -/
noncomputable abbrev placeCross :
    Matrix ((B'.L × (shoreFamily M).Tup rest') × (B.L × (shoreFamily M).Tup rest))
      ((B.L × (shoreFamily M).Tup rest) × (B'.L × (shoreFamily M).Tup rest')) ℂ :=
  liftCross (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
    (placeLift M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB') (wordLen B'.X.word)
    (placeReal M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB') (placeScale pair B'.X.word)

include lxfer hn' in
/-- **The passage of one bundle through another, read through the realisation of the second, at the entries of the
list at `c'` acting on the lift at `c`**:
`∑_a (1 ⊗ r_c(γ_{c'} e_a) i_X) R̲_{X,T} (1 ⊗ G_a) = ∑_a (G_a ⊗ l_c(γ_{c'} e_a) i_X) R̲_{X,Y}`. -/
theorem placeCross_middle :
    ∑ a, ((1 : Matrix (strType q (realPow (wordLen B'.X.word))) (strType q (realPow (wordLen B'.X.word))) ℂ) ⊗ₖ
          ((placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r
            ((β' * appendEmb (shoreFamily M) bundleSort rest') *ᵥ Pi.single a 1) *
            onesInsR B.L ((shoreFamily M).Tup rest))) *
        (show Matrix (strType q (realPow (wordLen B'.X.word)) × B.L) (B.L × strType q (realPow (wordLen B'.X.word))) ℂ
          from bundlePass B.base (realPow (wordLen B'.X.word))) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort
          (strType q (realPow (wordLen B'.X.word))) a)ᴴ * bundleRealPass M xfer roots conj keep positive d B')) =
      ∑ a, (((pointInsR (F := shoreFamily M) bundleSort (strType q (realPow (wordLen B'.X.word))) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
          ((placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            ((β' * appendEmb (shoreFamily M) bundleSort rest') *ᵥ Pi.single a 1) *
            onesInsR B.L ((shoreFamily M).Tup rest))) *
        bundleCross M xfer roots conj keep positive d B B' := by
  set T := realPow (wordLen B'.X.word) with hT
  set W := placeW M xfer roots conj keep positive d B sort rest (β := β) with hW
  set γ := β' * appendEmb (shoreFamily M) bundleSort rest' with hγdef
  have hτ : bundleTauPair M xfer roots conj keep positive d B =
      (shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort :=
    bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 1) bundleSort
  have hγ : ((1 : Matrix B.L B.L ℂ) ⊗ₖ γ) * bundleTauPair M xfer roots conj keep positive d B =
      (shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) sort * (γ ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
    rw [hτ]
    exact framePassage_embed (shoreFamily M) bundleSort rest' _ (renumPasses_of_natural hn' _)
  have hins := placeIns_eq M xfer roots conj keep positive d B sort rest hβ
  have hQt := fun a => partQ_tauCol sort (partCarrier M xfer roots conj keep positive d B) W
    (placeD_left M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) γ _ hγ a
  have hQp := fun a => partQ_pointInsR sort (partCarrier M xfer roots conj keep positive d B) W
    (placeD_right M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) γ a
  set Q := partQ sort (partCarrier M xfer roots conj keep positive d B) W γ with hQ
  have Sx := bundleCross_compress_tau M xfer roots conj keep positive d B B' lxfer
  rw [← sum_pointIns_kron_tauCol (F := shoreFamily M) bundleSort, ← sum_rcol_pass (F := shoreFamily M) bundleSort] at Sx
  have e1 : ∀ a, ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ Q) *
      ((((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ * bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
        tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) a) *
        bundleCross M xfer roots conj keep positive d B B') =
      (((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ * bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
        ((placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (γ *ᵥ Pi.single a 1) *
          onesInsR B.L ((shoreFamily M).Tup rest))) * bundleCross M xfer roots conj keep positive d B B' := by
    intro a
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hQt a, hins]
  have e2 : ∀ a, ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ Q) *
      (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
        (Matrix.of fun (p : B.L × (shoreFamily M).Tup bundleSort) (x : B.L) => if p.1 = x ∧ p.2 = a then (1 : ℂ) else 0)) *
        bundlePassB M xfer roots conj keep positive d B T *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B'))) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
        ((placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (γ *ᵥ Pi.single a 1) *
          onesInsR B.L ((shoreFamily M).Tup rest))) *
        bundlePassB M xfer roots conj keep positive d B T *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B')) := by
    intro a
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    erw [hQp a, hins]
  calc _ = ∑ a, ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ Q) *
        (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
          (Matrix.of fun (p : B.L × (shoreFamily M).Tup bundleSort) (x : B.L) => if p.1 = x ∧ p.2 = a then (1 : ℂ) else 0)) *
          bundlePassB M xfer roots conj keep positive d B T *
          ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
            bundleRealPass M xfer roots conj keep positive d B'))) := Finset.sum_congr rfl fun a _ => (e2 a).symm
    _ = ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ Q) *
        ∑ a, (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
          (Matrix.of fun (p : B.L × (shoreFamily M).Tup bundleSort) (x : B.L) => if p.1 = x ∧ p.2 = a then (1 : ℂ) else 0)) *
          bundlePassB M xfer roots conj keep positive d B T *
          ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
            bundleRealPass M xfer roots conj keep positive d B'))) := (Matrix.mul_sum ..).symm
    _ = ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ Q) *
        ((∑ a, (((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
            bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
          tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) a)) *
          bundleCross M xfer roots conj keep positive d B B') := congrArg _ Sx.symm
    _ = ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ Q) *
        ∑ a, ((((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
            bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
          tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) a) *
          bundleCross M xfer roots conj keep positive d B B') := congrArg _ (Matrix.sum_mul ..)
    _ = ∑ a, ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ Q) *
        ((((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
            bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
          tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) a) *
          bundleCross M xfer roots conj keep positive d B B') := Matrix.mul_sum ..
    _ = _ := Finset.sum_congr rfl fun a _ => e1 a

include lxfer in
/-- **The passage of the lifts at `c` and `c'` on the generators** (proof of Lemma 15.59):
`c_{X,Y} (i_X ⊗ i_Y) = B' (i_Y ⊗ i_X) R̲_{X,Y}`, `B'` the product `Y^♮_{c'} ⊗_𝒩 X^♮_c`. -/
theorem placeCross_generators :
    placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB' *
        (onesInsR B.L ((shoreFamily M).Tup rest) ⊗ₖ onesInsR B'.L ((shoreFamily M).Tup rest')) =
      balanceWith sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r
          (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l *
        (onesInsR B'.L ((shoreFamily M).Tup rest') ⊗ₖ onesInsR B.L ((shoreFamily M).Tup rest)) *
        bundleCross M xfer roots conj keep positive d B B' := by
  set T := realPow (wordLen B'.X.word) with hT
  have hρ := placeReal_isRealisation M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB'
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpB
    (X := placeRange M xfer roots conj keep positive d B sort rest hpB) (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
  obtain ⟨-, -, -, hc⟩ := liftCross_laws (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
    (placeLift M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB') hL4 _ _ _ hρ
  have hkey := placePass_key M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T
  exact cross_generators_of_free sort ((shoreKindCharts M).strCarrier T) (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isRightActionOf
    (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isLeftActionOf (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).comm
    (conjLR (renumW β (strType q T)) (renumW β (strType q T)) (frontPass M xfer roots conj keep positive d B rest T))
    ((placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isPass T).1 ((placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isPass T).2.2.2.1
    (onesInsR B.L ((shoreFamily M).Tup rest)) (bundlePass B.base T) hkey
    (placeReal M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB')
    (Complex.ofReal_ne_zero.mpr hρ.1.ne') hρ.2.1
    (l₂ := (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l)
    (r₂ := (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r)
    (fun η => (hρ.2.2.1 η).1) (fun η => (hρ.2.2.1 η).2)
    (placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB')
    hc
    (onesInsR B'.L ((shoreFamily M).Tup rest'))
    (fun a => (β' * appendEmb (shoreFamily M) bundleSort rest') *ᵥ Pi.single a 1)
    (fun a => (pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
      bundleRealPass M xfer roots conj keep positive d B')
    (placeReal_ins M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB')
    (bundleCross M xfer roots conj keep positive d B B')
    (placeCross_middle M xfer roots conj keep positive d B B' lxfer sort rest hβ hn hreal hrealH hpB rest' hn')

include lxfer in
/-- **Lemma 15.59, the passages of the lifts through one another**: for bundles `X̲`, `Y̲` and places `c`, `c'` of `𝒩`
(possibly with a common number), with `K_{X,Y} = B (W_X^* ⊗ i_Y)` from `(𝒩 ⊗ X̲) ⊗ Y̲` onto the product
`X^♮_c ⊗_𝒩 Y^♮_{c'}` of the lifts identified with the parts `Θ_c(𝒩 ⊗ X̲)` and `Θ_{c'}(𝒩 ⊗ Y̲)`, the passage `R̲_{X,Y}`
of the bundles, between the parts at `c` and at `c'`, is the passage `c_{X,Y}` of the lifts:
`c_{X,Y} K_{X,Y} = K_{Y,X} (1_𝒩 ⊗ R̲_{X,Y})`, with `K_{X,Y} K_{X,Y}^* = B`, `K_{Y,X} K_{Y,X}^* = B'`, and
`K_{Y,X}^* c_{X,Y} K_{X,Y} = (K_{Y,X}^* K_{Y,X}) (1_𝒩 ⊗ R̲_{X,Y}) = (1_𝒩 ⊗ R̲_{X,Y}) (K_{X,Y}^* K_{X,Y})`. -/
theorem bundlePart_cross :
    (placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') * (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))) = (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β))) * (oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B')) ∧
      (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))) * (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β')))ᴴ = balanceWith sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l ∧
      (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β))) * (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β)))ᴴ = balanceWith sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l ∧
      (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') * (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))) = (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β))) * (oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B')) ∧
      (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeK sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β))) * (oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B')) = (oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B')) * ((placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β')))ᴴ * (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β')))) := by
  have hρ := placeReal_isRealisation M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB'
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpB
    (X := placeRange M xfer roots conj keep positive d B sort rest hpB) (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
  obtain ⟨hcc0, hcc', hcl, -⟩ := liftCross_laws (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) (placeLift M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB') hL4 _ _ _ hρ
  have hcc : (placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB')ᴴ * (placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') = balanceWith sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l := hcc0
  have hBh : (balanceWith sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l)ᴴ = balanceWith sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l := by
    rw [← hcc, conjTranspose_mul, conjTranspose_conjTranspose]
  have hcB : (placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') * balanceWith sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l = (placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') :=
    mul_gram_eq_self _ _ hcc (balanceWith_idem (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isRightActionOf (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').isLeftActionOf) hBh
  have hgen := placeCross_generators M xfer roots conj keep positive d B B' lxfer sort rest hβ hn hreal hrealH hpB
    rest' hβ' hn' hreal' hrealH' hpB'
  rw [← placeIns_eq M xfer roots conj keep positive d B sort rest hβ,
    ← placeIns_eq M xfer roots conj keep positive d B' sort rest' hβ'] at hgen
  have hK := placeK_cross sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).comm (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').comm (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))
    (placeD_left M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
    (placeD_left M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB')
    (placeCross M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') hcB (fun η => (hcl η).1) (bundleCross M xfer roots conj keep positive d B B') hgen
  have hH : ∀ (L : Type) [Fintype L] [DecidableEq L] (r' : ((shoreFamily M).Tup sort → ℂ) → Matrix L L ℂ)
      (R0 : Matrix (((shoreFamily M).Tup sort × strType q []) × L) (L × ((shoreFamily M).Tup sort × strType q [])) ℂ)
      (h0 : R0ᴴ * R0 = balanceWith sort r' (adjLeft (Y := strType q []) (shoreFamily M) sort))
      (Z : Type) [Fintype Z] [DecidableEq Z],
      (balanceWith sort r' (adjLeft (Y := Z) (shoreFamily M) sort))ᴴ =
        balanceWith sort r' (adjLeft (Y := Z) (shoreFamily M) sort) := by
    intro L _ _ r' R0 h0 Z _ _
    refine balanceWith_adjLeft_herm_of sort r' (show strType q [] from ()) ?_ Z
    rw [← h0, conjTranspose_mul, conjTranspose_conjTranspose]
  have hRX := placeK_range sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isRightActionOf (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').isLeftActionOf (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))
    (placeW_iso M xfer roots conj keep positive d B sort rest hβ)
    (placeW_iso M xfer roots conj keep positive d B' sort rest' hβ')
    (placeW_left M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB')
    (placeW_range_left M xfer roots conj keep positive d B' sort rest' hβ')
    (hH _ (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r ((placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).R []) ((placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isPass []).1 B'.L)
  have hRY := placeK_range sort (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').isRightActionOf (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isLeftActionOf (placeW M xfer roots conj keep positive d B' sort rest' (β := β')) (placeW M xfer roots conj keep positive d B sort rest (β := β))
    (placeW_iso M xfer roots conj keep positive d B' sort rest' hβ')
    (placeW_iso M xfer roots conj keep positive d B sort rest hβ)
    (placeW_left M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
    (placeW_range_left M xfer roots conj keep positive d B sort rest hβ)
    (hH _ (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r ((placeLift M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').R []) ((placeLift M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').isPass []).1 B.L)
  have hEK : balanceWith sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l * (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))) = (placeK sort (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeW M xfer roots conj keep positive d B sort rest (β := β)) (placeW M xfer roots conj keep positive d B' sort rest' (β := β'))) := by
    rw [placeK, ← Matrix.mul_assoc, balanceWith_idem (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isRightActionOf (placeBim M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').isLeftActionOf]
  have hsq := placeK_square sort (bundleCross M xfer roots conj keep positive d B B') hK hcc hEK (Corner.bundleCross_unitary M xfer roots conj keep positive d B B'
    lxfer).2
  exact ⟨hK, hRX, hRY, hsq.1, hsq.2⟩

end Two

end SymPlGH.Paper.Section15Steps
