module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartCross
public import SymPlGH.Paper.Section15StepsBundlesPlacePartShortestPassPlace

/-!
# Section 15.11, Lemma 15.59 with no further numbers: the passages of the lifts through one another

For a list algebra `𝒩` of two numbers (no further numbers), places `c`, `c'` and bundles `X̲`, `Y̲`, with the lifts
`X^♮_c`, `Y^♮_{c'}` identified with the parts by `W_c = (β ⊗ 1) w` (`placeWShort`), the passage `c_{X,Y}` of the lifts
is the passage `R̲_{X,Y}` of the bundles beside `𝒩`: `c_{X,Y} K_{X,Y} = K_{Y,X} (1_𝒩 ⊗ R̲_{X,Y})` (Lemma 15.59).

* `realOf_longer_any`: the realisation of the lift over the longer lists, `ρ'_X = Γ^* (ρ_X ⊗ 1)`, for any further list;
* `placeWShort_iso`, `placeWShort_left`, `placeWShort_right`, `placeWShort_range_left`, `placeDShort_left`,
  `placeDShort_right`, `placeInsShort_eq`, `shortPass_key`, `placePassShort_key`: the identification on generators;
* `placeRealShort`, `placeRealShort_eq`, `placeRealShort_ins`, `placeCrossShort`, `placeCrossShort_middle`,
  `placeCrossShort_generators`;
* `bundlePart_cross_short`: **Lemma 15.59, the passages of the lifts through one another, no further numbers**.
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

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Longer

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder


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
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

/-- **Lemma 15.56 (vi), the realisation of the lift over the longer lists, for any further list**: for an object `X` of grade zero at a place
of `𝒩`, at the passages of Lemma 15.39, whose lift over `𝒩` lies on the range of an isometry `i`, the realisation of
the lift over `𝒩' = 𝒩 ⊗ ℛ` read out of the string of `X` by the readouts over `𝒩'` (Lemma 15.46) is
`ρ'_X = Γ^* (ρ_X ⊗ 1)`, `ρ_X` the realisation of the lift over `𝒩` read out by the readouts over `𝒩`. -/
theorem realOf_longer_any (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (X.Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])) :
    realOf (placeReadout (N := Pt + (n + 1)) M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc)
        (Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
          (isPlace_appended M s t hpc)))
      (X := GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep
        positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)))
      (longerPlaceLift M xfer roots conj keep positive d s t hpc X
        (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X) i hi hii) =
      (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow (wordLen X.word))))ᴴ *
        (longerBaseReal M xfer roots conj keep positive d s hpc X i hi hii ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
  have hk' := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X
  have H := longerHostHyps M xfer roots conj keep positive d s hpc X
  have H' := longerHostHyps M xfer roots conj keep positive d (N := Pt + n) (CodeFamily.appendSort t s)
    (isPlace_appended M s t hpc) (GradeZeroRange.longer M d t X (fun T => Corner.bothSidesFP (N := Pt + (n + 1))
      M xfer roots conj keep positive d (CodeFamily.appendSort t s) (isPlace_appended M s t hpc) (padded T)))
  have hL := realOf_eq_genSandwich M d (k := Pt + n) (CodeFamily.appendSort t s) (isPlace_appended M s t hpc)
    _ H' (longerPlaceLift M xfer roots conj keep positive d s t hpc X hk' i hi hii)
    (longLiftIso (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X)) i) rfl
    (placeReadout (N := Pt + (n + 1)) M d (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc)
        (Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
          (isPlace_appended M s t hpc)))
  have hS := realOf_eq_genSandwich M d s hpc X H (longerBaseLift M xfer roots conj keep positive d s hpc X i hi hii) i rfl
    (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc))
  have rJ := joinRule_stringJ M xfer roots conj keep positive d s t hpc
    ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) X.word
  have rI := joinRule_inclHXM M xfer roots conj keep positive d s t hpc X
  have rE := joinRule_encodingSandwich M xfer roots conj keep positive d s t hpc X
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
  have rAll := (rE.comp rI).comp rJ
  unfold JoinRule at rAll
  have hcl := joinProd_longEmbed (shoreFamily M) t (objRhoOf M d X.word X.incl t)ᴴ
    (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (furtherPass_unitAcross (shoreFamily M) s t _)
    (longerPassN_unitary M xfer roots conj keep positive d s t hpc X hk').1
    (longOut_unitary (shoreFamily M) s t _).1 (longOut_unitary (shoreFamily M) s t _).1
  have hsub : (longLiftIso (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X)) i).submatrix
      (hxmEquiv X.Xo ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
        ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])).symm id =
      (besideEmbed M s t (longerPassN M xfer roots conj keep positive d s t hpc X)).submatrix
        (hxmEquiv X.Xo ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
          ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])).symm id *
        (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
    unfold longLiftIso
    ext a b
    simp only [submatrix_apply, Matrix.mul_apply, id]
  have key := beside_assemble rAll hcl (longIdx2_mul_kron i)
  have uT := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow (wordLen X.word)))
  rw [hL]
  erw [hsub]
  unfold longerBaseReal
  rw [hS]
  exact eq_adjoint_mul_of_mul_eq uT.2 key

end Longer

section ShortPlace

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker

section Bundle

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Codes (slotPoint)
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
    (d := d) hpc) (sort : Fin (0 + 2) → Bool) (rest : Fin 0 → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))

include hβ in
theorem placeWShort_iso :
    (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
      placeWShort M xfer roots conj keep positive d B sort rest (β := β) = 1 :=
  renumPart_iso hβ _ (shortPart_bimodule M xfer roots conj keep positive d B rest).1

theorem placeWShort_left (η : (shoreFamily M).Tup sort → ℂ) :
    placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
        (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l η =
      adjLeft (Y := B.L) (shoreFamily M) sort η * placeWShort M xfer roots conj keep positive d B sort rest (β := β) :=
  renumPart_left hβ _ _ (shortPart_bimodule M xfer roots conj keep positive d B rest).2.2.1 η

theorem placeWShort_right (η : (shoreFamily M).Tup sort → ℂ) :
    placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
        (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r η =
      adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B) η *
        placeWShort M xfer roots conj keep positive d B sort rest (β := β) :=
  renumPart_right hβ _ _ (renumPasses_of_natural hn _) _
    (shortPart_bimodule M xfer roots conj keep positive d B rest).2.2.2 η

include hβ in
/-- **The part `Θ_c = W_c W_c^*` commutes with the left action of `𝒩`.** -/
theorem placeWShort_range_left (η : (shoreFamily M).Tup sort → ℂ) :
    placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
        (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ * adjLeft (Y := B.L) (shoreFamily M) sort η =
      adjLeft (Y := B.L) (shoreFamily M) sort η * (placeWShort M xfer roots conj keep positive d B sort rest (β := β) *
        (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have h2 := (shortPart_bimodule M xfer roots conj keep positive d B rest).2.1
  rw [placeWShort, renumPart_range hβ _ _ h2]
  have hL := renumW_adjLeft hβ (Y := B.L) (βᴴ *ᵥ η)
  rw [Matrix.mulVec_mulVec, hβ.coiso, Matrix.one_mulVec] at hL
  have hL' : (renumW β B.L)ᴴ * adjLeft (Y := B.L) (shoreFamily M) sort η =
      adjLeft (Y := B.L) (shoreFamily M) (CodeFamily.appendSort rest bundleSort) (βᴴ *ᵥ η) * (renumW β B.L)ᴴ := by
    calc (renumW β B.L)ᴴ * adjLeft (Y := B.L) (shoreFamily M) sort η
        = (renumW β B.L)ᴴ * (adjLeft (Y := B.L) (shoreFamily M) sort η * renumW β B.L) * (renumW β B.L)ᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, renumW_coiso hβ, Matrix.mul_one]
      _ = _ := by rw [← hL, ← Matrix.mul_assoc, renumW_iso hβ, Matrix.one_mul]
  have hT := bundleTheta_adjLeft (partBim M xfer roots conj keep positive d B) hM
    (sort := CodeFamily.appendSort rest bundleSort) (l := longPos (P := 0) (0 : Fin 2))
    (r := longPos (P := 0) (1 : Fin 2)) (hl := frontSort_zero rest) (hr := frontSort_one rest) (βᴴ *ᵥ η)
  calc renumW β B.L * bundleTheta (CodeFamily.appendSort rest bundleSort) (longPos (P := 0) (0 : Fin 2))
        (longPos (P := 0) (1 : Fin 2)) (frontSort_zero rest) (frontSort_one rest)
        (partBim M xfer roots conj keep positive d B) * (renumW β B.L)ᴴ * adjLeft (Y := B.L) (shoreFamily M) sort η
      = renumW β B.L * (bundleTheta (CodeFamily.appendSort rest bundleSort) (longPos (P := 0) (0 : Fin 2))
        (longPos (P := 0) (1 : Fin 2)) (frontSort_zero rest) (frontSort_one rest)
        (partBim M xfer roots conj keep positive d B) *
          adjLeft (Y := B.L) (shoreFamily M) (CodeFamily.appendSort rest bundleSort) (βᴴ *ᵥ η)) * (renumW β B.L)ᴴ := by
        rw [Matrix.mul_assoc _ (renumW β B.L)ᴴ, hL']; simp only [Matrix.mul_assoc]
    _ = (renumW β B.L * adjLeft (Y := B.L) (shoreFamily M) (CodeFamily.appendSort rest bundleSort) (βᴴ *ᵥ η)) *
        bundleTheta (CodeFamily.appendSort rest bundleSort) (longPos (P := 0) (0 : Fin 2))
        (longPos (P := 0) (1 : Fin 2)) (frontSort_zero rest) (frontSort_one rest)
        (partBim M xfer roots conj keep positive d B) * (renumW β B.L)ᴴ := by
        rw [hT]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hL]; simp only [Matrix.mul_assoc]

theorem placeDShort_left (η : (shoreFamily M).Tup sort → ℂ) :
    (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ * adjLeft (Y := B.L) (shoreFamily M) sort η =
      (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l η *
        (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ :=
  partAdj_left sort _ (placeWShort_iso M xfer roots conj keep positive d B sort rest hβ)
    (placeWShort_left M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
    (placeWShort_range_left M xfer roots conj keep positive d B sort rest hβ) η

theorem placeDShort_right (η : (shoreFamily M).Tup sort → ℂ) :
    (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
        adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B) η =
      (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r η *
        (placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ :=
  partAdj_right sort _ (fun η => listLeft_star_pos sort η) _
    (placeWShort_iso M xfer roots conj keep positive d B sort rest hβ)
    (placeWShort_right M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) η

include hβ in
/-- **The generators of the part at `c` are `x ↦ x ⊗ 𝟙_ℛ`**: `W_c^* (𝟙 ⊗ ·) = i_X`. -/
theorem placeInsShort_eq :
    partIns sort (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) =
      onesInsR B.L ((shoreFamily M).Tup rest) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  rw [partIns, placeWShort, conjTranspose_mul, Matrix.mul_assoc, renumW_adj_mul_unitIns hβ, shortW, frontW,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, longOut_mul_unitIns]
  have hb := baseW_adj_unitIns hM (partBim M xfer roots conj keep positive d B)
  ext ⟨x, r⟩ y
  rw [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_one, mul_zero, mul_ite, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Matrix.mul_apply, hb]
  simp [onesInsR, Matrix.one_apply]

/-- **The passage of the lift over `𝒪 ⊗ ℛ` on the generators**: `R (i_X ⊗ 𝟙) = freeLA (1 ⊗ i_X) R̲_{X,T}`. -/
theorem shortPass_key (T : List Bool) :
    shortPass M xfer roots conj keep positive d B rest T *
        (onesInsR B.L ((shoreFamily M).Tup rest) ⊗ₖ
          unitIns (F := shoreFamily M) (CodeFamily.appendSort rest bundleSort) (strType q T)) =
      freeLA (CodeFamily.appendSort rest bundleSort) (strType q T) ((shoreKindCharts M).strCarrier T)
          (shortBim M xfer roots conj keep positive d B rest).l *
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ onesInsR B.L ((shoreFamily M).Tup rest)) *
        (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) := by
  have hF := shortLift_pass_free M xfer roots conj keep positive d B rest T
  have hO := free_onesIns _ _ _ (framePassage_unitAcross (shoreFamily M) rest ((shoreKindCharts M).strCarrier T)) hF
  have hU := pass_unitIns_eq_freeLA (CodeFamily.appendSort rest bundleSort) ((shoreKindCharts M).strCarrier T)
    (shortBim M xfer roots conj keep positive d B rest).isRightActionOf
    (shortBim M xfer roots conj keep positive d B rest).isLeftActionOf
    (shortPass M xfer roots conj keep positive d B rest T)
    ((shortLift M xfer roots conj keep positive d B rest).isPass T).1
    ((shortLift M xfer roots conj keep positive d B rest).isPass T).2.1
  have e : onesInsR B.L ((shoreFamily M).Tup rest) ⊗ₖ
      unitIns (F := shoreFamily M) (CodeFamily.appendSort rest bundleSort) (strType q T) =
      ((1 : Matrix (B.L × (shoreFamily M).Tup rest) (B.L × (shoreFamily M).Tup rest) ℂ) ⊗ₖ
        unitIns (F := shoreFamily M) (CodeFamily.appendSort rest bundleSort) (strType q T)) *
      (onesInsR B.L ((shoreFamily M).Tup rest) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e, ← Matrix.mul_assoc, hU, Matrix.mul_assoc, hO, ← Matrix.mul_assoc]

/-- **The passage of the lift at `c` on the generators** (proof of Lemma 15.59):
`R_{X^♮_c,T} (i_X ⊗ 𝟙) = freeLA (1 ⊗ i_X) R̲_{X,T}`. -/
theorem placePassShort_key (T : List Bool) :
    conjLR (renumW β (strType q T)) (renumW β (strType q T)) (shortPass M xfer roots conj keep positive d B rest T) *
        (onesInsR B.L ((shoreFamily M).Tup rest) ⊗ₖ unitIns (F := shoreFamily M) sort (strType q T)) =
      freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
          (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l *
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ onesInsR B.L ((shoreFamily M).Tup rest)) *
        (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) := by
  have hP : ∀ T, RenumPasses β ((shoreKindCharts M).strCarrier T) := fun T => renumPasses_of_natural hn _
  have hbal := balance_renum_right hβ hP (shortBim M xfer roots conj keep positive d B rest) T
  rw [conjLR]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, renumW_adj_mul_unitIns hβ, shortPass_key, freeLA, freeLA,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hbal, Matrix.mul_assoc _ (renumW β (strType q T) ⊗ₖ _), ← mul_kronecker_mul, Matrix.one_mul,
    renumW_mul_unitIns hβ]
  rfl

end Bundle

end ShortPlace

section ShortCross

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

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
    (d := d) hpc) (sort : Fin (0 + 2) → Bool) (rest : Fin 0 → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))

/-- **The object of grade zero at the place**, over `𝒩`: the object over `𝒪 ⊗ ℛ`, renumbered. -/
noncomputable abbrev placeRangeShort :=
  Corner.GradeZeroRange.renumber M xfer roots conj keep positive d (hpA := isPlace_appended M bundleSort rest hpc)
    (hpB := hpB) (GradeZeroRange.longer M d rest B.X (fun T => Corner.bothSidesFP (N := 0 + (0 + 1)) M xfer
      roots conj keep positive d (CodeFamily.appendSort rest bundleSort) (isPlace_appended M bundleSort rest hpc)
      (padded T)))

/-- **The realisation of the lift at the place** (Lemma 15.46), read out of the string of the object. -/
noncomputable abbrev placeRealShort : Matrix ((shoreFamily M).Tup sort × strType q (realPow (wordLen B.X.word)))
    (B.L × (shoreFamily M).Tup rest) ℂ :=
  realOf (placeReadout M d sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc)
    (Corner.bothSidesFP M xfer roots conj keep positive d sort hpB))
    (X := placeRangeShort M xfer roots conj keep positive d B sort rest hpB)
    (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)

theorem placeRealShort_isRealisation :
    IsRealisation (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) (wordLen B.X.word)
      (placeRealShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) (placeScale pair B.X.word) :=
  Corner.placeRealisation_of M xfer roots conj keep positive d (n := 0) sort hpB
    (X := placeRangeShort M xfer roots conj keep positive d B sort rest hpB) _

/-- **The realisation at `c` is that over `𝒪 ⊗ ℛ`, renumbered**: `ρ_c = (β ⊗ 1) Γ^* (ρ_X ⊗ 1)`. -/
theorem placeRealShort_eq :
    placeRealShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB =
      renumW β (strType q (realPow (wordLen B.X.word))) *
        ((longOut (shoreFamily M) bundleSort rest ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word))))ᴴ *
          (longerBaseReal M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup rest) ((shoreFamily M).Tup rest) ℂ))) := by
  have hren := Corner.realOf_renumber M xfer roots conj keep positive d hβ hn (isPlace_appended M bundleSort rest hpc)
    hpB hreal hrealH (GradeZeroRange.longer M d rest B.X (fun T => Corner.bothSidesFP (N := 0 + (0 + 1)) M xfer
      roots conj keep positive d (CodeFamily.appendSort rest bundleSort) (isPlace_appended M bundleSort rest hpc)
      (padded T))) (shortLift M xfer roots conj keep positive d B rest)
  have hlong := realOf_longer_any M xfer roots conj keep positive d (n := 0) bundleSort rest hpc B.X B.i B.hi B.hii
  exact hren.trans (congrArg (fun Zm : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort) ×
    strType q (realPow (wordLen B.X.word))) (B.L × (shoreFamily M).Tup rest) ℂ =>
      renumW β (strType q (realPow (wordLen B.X.word))) * Zm) hlong)

/-- **The realisation at `c` on the generators**: `ρ_c i_X = ∑_a r(γ_c(e_a)) (𝟙 ⊗ G_a)`, `G_a = z(· ⊗ e_a)`,
`z = c ρ_X`. -/
theorem placeRealShort_ins :
    placeRealShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB *
        onesInsR B.L ((shoreFamily M).Tup rest) =
      ∑ a, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow (wordLen B.X.word)))
          ((β * appendEmb (shoreFamily M) bundleSort rest) *ᵥ Pi.single a 1) *
        unitIns (F := shoreFamily M) sort (strType q (realPow (wordLen B.X.word))) *
        ((pointInsR (F := shoreFamily M) bundleSort (strType q (realPow (wordLen B.X.word))) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B) := by
  set T := realPow (wordLen B.X.word) with hT
  have hγ := framePassage_embed (shoreFamily M) bundleSort rest ((shoreKindCharts M).strCarrier T)
    (renumPasses_of_natural hn _) (β := β)
  rw [placeRealShort_eq, Matrix.mul_assoc, Matrix.mul_assoc, kron_one_mul_onesInsR, ← Matrix.mul_assoc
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
    (positive := positive) (d := d) hpc) (lxfer : LocalToFine D period M.X hl hr) (sort : Fin (0 + 2) → Bool)
  (rest : Fin 0 → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))
  (rest' : Fin 0 → Bool)
  {β' : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest' bundleSort)) ℂ}
  (hβ' : ListIso β') (hn' : ListPassNatural β')
  (hreal' : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest' bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β')
  (hrealH' : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest' bundleSort)) β'ᴴ)
  (hpB' : IsPlace M sort (β' *ᵥ (shoreFamily M).appendedConst rest' bundleSort pc))

/-- **`c_{X,Y}`**: the passage of the lift of `X̲` at `c` through the lift of `Y̲` at `c'` (15.liftcross). -/
noncomputable abbrev placeCrossShort :
    Matrix ((B'.L × (shoreFamily M).Tup rest') × (B.L × (shoreFamily M).Tup rest))
      ((B.L × (shoreFamily M).Tup rest) × (B'.L × (shoreFamily M).Tup rest')) ℂ :=
  liftCross (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
    (placeLiftShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB') (wordLen B'.X.word)
    (placeRealShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB') (placeScale pair B'.X.word)

include lxfer hn' in
/-- **The passage of one bundle through another, read through the realisation of the second, at the entries of the
list at `c'` acting on the lift at `c`**:
`∑_a (1 ⊗ r_c(γ_{c'} e_a) i_X) R̲_{X,T} (1 ⊗ G_a) = ∑_a (G_a ⊗ l_c(γ_{c'} e_a) i_X) R̲_{X,Y}`. -/
theorem placeCrossShort_middle :
    ∑ a, ((1 : Matrix (strType q (realPow (wordLen B'.X.word))) (strType q (realPow (wordLen B'.X.word))) ℂ) ⊗ₖ
          ((placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r
            ((β' * appendEmb (shoreFamily M) bundleSort rest') *ᵥ Pi.single a 1) *
            onesInsR B.L ((shoreFamily M).Tup rest))) *
        (show Matrix (strType q (realPow (wordLen B'.X.word)) × B.L) (B.L × strType q (realPow (wordLen B'.X.word))) ℂ
          from bundlePass B.base (realPow (wordLen B'.X.word))) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort
          (strType q (realPow (wordLen B'.X.word))) a)ᴴ * bundleRealPass M xfer roots conj keep positive d B')) =
      ∑ a, (((pointInsR (F := shoreFamily M) bundleSort (strType q (realPow (wordLen B'.X.word))) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
          ((placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l
            ((β' * appendEmb (shoreFamily M) bundleSort rest') *ᵥ Pi.single a 1) *
            onesInsR B.L ((shoreFamily M).Tup rest))) *
        bundleCross M xfer roots conj keep positive d B B' := by
  set T := realPow (wordLen B'.X.word) with hT
  set W := placeWShort M xfer roots conj keep positive d B sort rest (β := β) with hW
  set γ := β' * appendEmb (shoreFamily M) bundleSort rest' with hγdef
  have hτ : bundleTauPair M xfer roots conj keep positive d B =
      (shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort :=
    bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 1) bundleSort
  have hγ : ((1 : Matrix B.L B.L ℂ) ⊗ₖ γ) * bundleTauPair M xfer roots conj keep positive d B =
      (shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) sort * (γ ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
    rw [hτ]
    exact framePassage_embed (shoreFamily M) bundleSort rest' _ (renumPasses_of_natural hn' _)
  have hins := placeInsShort_eq M xfer roots conj keep positive d B sort rest hβ
  have hQt := fun a => partQ_tauCol sort (partCarrier M xfer roots conj keep positive d B) W
    (placeDShort_left M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) γ _ hγ a
  have hQp := fun a => partQ_pointInsR sort (partCarrier M xfer roots conj keep positive d B) W
    (placeDShort_right M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) γ a
  set Q := partQ sort (partCarrier M xfer roots conj keep positive d B) W γ with hQ
  have Sx := bundleCross_compress_tau M xfer roots conj keep positive d B B' lxfer
  rw [← sum_pointIns_kron_tauCol (F := shoreFamily M) bundleSort, ← sum_rcol_pass (F := shoreFamily M) bundleSort] at Sx
  have e1 : ∀ a, ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ Q) *
      ((((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ * bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
        tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) a) *
        bundleCross M xfer roots conj keep positive d B B') =
      (((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ * bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
        ((placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (γ *ᵥ Pi.single a 1) *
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
        ((placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (γ *ᵥ Pi.single a 1) *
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
theorem placeCrossShort_generators :
    placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB' *
        (onesInsR B.L ((shoreFamily M).Tup rest) ⊗ₖ onesInsR B'.L ((shoreFamily M).Tup rest')) =
      balanceWith sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r
          (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l *
        (onesInsR B'.L ((shoreFamily M).Tup rest') ⊗ₖ onesInsR B.L ((shoreFamily M).Tup rest)) *
        bundleCross M xfer roots conj keep positive d B B' := by
  set T := realPow (wordLen B'.X.word) with hT
  have hρ := placeRealShort_isRealisation M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB'
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpB
    (X := placeRangeShort M xfer roots conj keep positive d B sort rest hpB) (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
  obtain ⟨-, -, -, hc⟩ := liftCross_laws (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
    (placeLiftShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB') hL4 _ _ _ hρ
  have hkey := placePassShort_key M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T
  exact cross_generators_of_free sort ((shoreKindCharts M).strCarrier T) (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isRightActionOf
    (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isLeftActionOf (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).comm
    (conjLR (renumW β (strType q T)) (renumW β (strType q T)) (shortPass M xfer roots conj keep positive d B rest T))
    ((placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isPass T).1 ((placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isPass T).2.2.2.1
    (onesInsR B.L ((shoreFamily M).Tup rest)) (bundlePass B.base T) hkey
    (placeRealShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB')
    (Complex.ofReal_ne_zero.mpr hρ.1.ne') hρ.2.1
    (l₂ := (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l)
    (r₂ := (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r)
    (fun η => (hρ.2.2.1 η).1) (fun η => (hρ.2.2.1 η).2)
    (placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB')
    hc
    (onesInsR B'.L ((shoreFamily M).Tup rest'))
    (fun a => (β' * appendEmb (shoreFamily M) bundleSort rest') *ᵥ Pi.single a 1)
    (fun a => (pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
      bundleRealPass M xfer roots conj keep positive d B')
    (placeRealShort_ins M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB')
    (bundleCross M xfer roots conj keep positive d B B')
    (placeCrossShort_middle M xfer roots conj keep positive d B B' lxfer sort rest hβ hn hreal hrealH hpB rest' hn')

include lxfer in
/-- **Lemma 15.59, the passages of the lifts through one another**: for bundles `X̲`, `Y̲` and places `c`, `c'` of `𝒩`
(possibly with a common number), with `K_{X,Y} = B (W_X^* ⊗ i_Y)` from `(𝒩 ⊗ X̲) ⊗ Y̲` onto the product
`X^♮_c ⊗_𝒩 Y^♮_{c'}` of the lifts identified with the parts `Θ_c(𝒩 ⊗ X̲)` and `Θ_{c'}(𝒩 ⊗ Y̲)`, the passage `R̲_{X,Y}`
of the bundles, between the parts at `c` and at `c'`, is the passage `c_{X,Y}` of the lifts:
`c_{X,Y} K_{X,Y} = K_{Y,X} (1_𝒩 ⊗ R̲_{X,Y})`, with `K_{X,Y} K_{X,Y}^* = B`, `K_{Y,X} K_{Y,X}^* = B'`, and
`K_{Y,X}^* c_{X,Y} K_{X,Y} = (K_{Y,X}^* K_{Y,X}) (1_𝒩 ⊗ R̲_{X,Y}) = (1_𝒩 ⊗ R̲_{X,Y}) (K_{X,Y}^* K_{X,Y})`. -/
theorem bundlePart_cross_short :
    (placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') * (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))) = (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β))) * (oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B')) ∧
      (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))) * (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')))ᴴ = balanceWith sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l ∧
      (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β))) * (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β)))ᴴ = balanceWith sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l ∧
      (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') * (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))) = (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β))) * (oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B')) ∧
      (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β)))ᴴ * (placeK sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β))) * (oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B')) = (oneKronAssoc sort (bundleCross M xfer roots conj keep positive d B B')) * ((placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')))ᴴ * (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')))) := by
  have hρ := placeRealShort_isRealisation M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB'
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpB
    (X := placeRangeShort M xfer roots conj keep positive d B sort rest hpB) (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
  obtain ⟨hcc0, hcc', hcl, -⟩ := liftCross_laws (placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) (placeLiftShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB') hL4 _ _ _ hρ
  have hcc : (placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB')ᴴ * (placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') = balanceWith sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l := hcc0
  have hBh : (balanceWith sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l)ᴴ = balanceWith sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l := by
    rw [← hcc, conjTranspose_mul, conjTranspose_conjTranspose]
  have hcB : (placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') * balanceWith sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l = (placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') :=
    mul_gram_eq_self _ _ hcc (balanceWith_idem (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isRightActionOf (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').isLeftActionOf) hBh
  have hgen := placeCrossShort_generators M xfer roots conj keep positive d B B' lxfer sort rest hβ hn hreal hrealH hpB
    rest' hβ' hn' hreal' hrealH' hpB'
  rw [← placeInsShort_eq M xfer roots conj keep positive d B sort rest hβ,
    ← placeInsShort_eq M xfer roots conj keep positive d B' sort rest' hβ'] at hgen
  have hK := placeK_cross sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).comm (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').comm (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))
    (placeDShort_left M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
    (placeDShort_left M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB')
    (placeCrossShort M xfer roots conj keep positive d B B' sort rest hβ hn hreal hrealH hpB rest' hβ' hn' hreal' hrealH' hpB') hcB (fun η => (hcl η).1) (bundleCross M xfer roots conj keep positive d B B') hgen
  have hH : ∀ (L : Type) [Fintype L] [DecidableEq L] (r' : ((shoreFamily M).Tup sort → ℂ) → Matrix L L ℂ)
      (R0 : Matrix (((shoreFamily M).Tup sort × strType q []) × L) (L × ((shoreFamily M).Tup sort × strType q [])) ℂ)
      (h0 : R0ᴴ * R0 = balanceWith sort r' (adjLeft (Y := strType q []) (shoreFamily M) sort))
      (Z : Type) [Fintype Z] [DecidableEq Z],
      (balanceWith sort r' (adjLeft (Y := Z) (shoreFamily M) sort))ᴴ =
        balanceWith sort r' (adjLeft (Y := Z) (shoreFamily M) sort) := by
    intro L _ _ r' R0 h0 Z _ _
    refine balanceWith_adjLeft_herm_of sort r' (show strType q [] from ()) ?_ Z
    rw [← h0, conjTranspose_mul, conjTranspose_conjTranspose]
  have hRX := placeK_range sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isRightActionOf (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').isLeftActionOf (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))
    (placeWShort_iso M xfer roots conj keep positive d B sort rest hβ)
    (placeWShort_iso M xfer roots conj keep positive d B' sort rest' hβ')
    (placeWShort_left M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB')
    (placeWShort_range_left M xfer roots conj keep positive d B' sort rest' hβ')
    (hH _ (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r ((placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).R []) ((placeLiftShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isPass []).1 B'.L)
  have hRY := placeK_range sort (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').isRightActionOf (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isLeftActionOf (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β')) (placeWShort M xfer roots conj keep positive d B sort rest (β := β))
    (placeWShort_iso M xfer roots conj keep positive d B' sort rest' hβ')
    (placeWShort_iso M xfer roots conj keep positive d B sort rest hβ)
    (placeWShort_left M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
    (placeWShort_range_left M xfer roots conj keep positive d B sort rest hβ)
    (hH _ (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').r ((placeLiftShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').R []) ((placeLiftShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').isPass []).1 B.L)
  have hEK : balanceWith sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l * (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))) = (placeK sort (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').l (placeWShort M xfer roots conj keep positive d B sort rest (β := β)) (placeWShort M xfer roots conj keep positive d B' sort rest' (β := β'))) := by
    rw [placeK, ← Matrix.mul_assoc, balanceWith_idem (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).isRightActionOf (placeBimShort M xfer roots conj keep positive d B' sort rest' hβ' hn' hreal' hrealH' hpB').isLeftActionOf]
  have hsq := placeK_square sort (bundleCross M xfer roots conj keep positive d B B') hK hcc hEK (Corner.bundleCross_unitary M xfer roots conj keep positive d B B'
    lxfer).2
  exact ⟨hK, hRX, hRY, hsq.1, hsq.2⟩

end Two


end ShortCross

end SymPlGH.Paper.Section15Steps
