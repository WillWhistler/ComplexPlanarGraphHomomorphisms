module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartCrossLists

/-!
# Section 15.11, Lemma 15.59: the identification of the part of a bundle at a place with the lift, on generators

For a bundle `X̲`, a place `c` of a list algebra `𝒩` with further numbers and a renumbering `β` of `𝒪 ⊗ ℛ` onto `𝒩`
carrying the numbers of `𝒪` to `c`, the identification `W_c = (β ⊗ 1) W : X̲ ⊗ ℛ → 𝒩 ⊗ X̲` of the lift at `c` with the
part `Θ_c(𝒩 ⊗ X̲)` (`placeW`) satisfies (proof of Lemma 15.59):

* `placeW_iso`, `placeW_left`, `placeW_right`, `placeW_range_left`: it is an isometry carrying the two actions, and
  its range commutes with the left action;
* `placeD_left`, `placeD_right`: `D = W_c^*` carries the two actions back;
* `placeIns_eq`: the generators `i_X = W_c^* (𝟙 ⊗ ·)` are `x ↦ x ⊗ 𝟙_ℛ`;
* `placePass_key`: the passage of the lift at `c` through a string `T`, on `i_X x ⊗ 𝟙 ⊗ t`, is the passage `R̲_{X,T}` of
  the bundle read on the free module: `R_{X^♮_c,T} (i_X ⊗ 𝟙) = freeLA (1 ⊗ i_X) R̲_{X,T}`.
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

section Generic

variable {F : CodeFamily Bool}

/-- `x ↦ x ⊗ 𝟙_ℛ`. -/
def onesInsR (L R : Type) [DecidableEq L] : Matrix (L × R) L ℂ := Matrix.of fun p x => if p.1 = x then 1 else 0

/-- **`w^* (𝟙 ⊗ ·) = 1`**: the unit of `𝒪` is the sum of its points. -/
theorem baseW_adj_unitIns (hM : MixedLiteral F) {L : Type} [Fintype L] [DecidableEq L]
    (Bm : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L) :
    (baseW Bm.l)ᴴ * unitIns (F := F) bundleSort L = 1 := by
  have hs : ∑ q, Bm.l (Pi.single q 1) = 1 := by
    rw [← Bm.isLeftActionOf.unit, Bm.isLeftActionOf.expand (F.frameUnit bundleSort)]; simp [CodeFamily.frameUnit]
  ext x y
  have e := congrFun (congrFun hs y) x
  rw [Matrix.sum_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, baseW_apply, unitIns,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hh : ∀ q, star (Bm.l (Pi.single q 1) y x) = Bm.l (Pi.single q 1) x y := by
    intro q
    have := congrFun (congrFun (bimod_l_point_herm hM Bm q) x) y
    rw [Matrix.conjTranspose_apply] at this
    exact this
  simp only [hh]
  have e' := congrFun (congrFun hs x) y
  rw [Matrix.sum_apply] at e'
  rw [e']

variable {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ} (hβ : ListIso β)
  {Y : Type} [Fintype Y] [DecidableEq Y]

include hβ in
theorem renumW_mul_unitIns : renumW β Y * unitIns (F := F) sA Y = unitIns (F := F) sB Y := by
  have hu := hβ.unit
  ext ⟨w, y⟩ y'
  have e := congrFun hu w
  simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, renumW, Matrix.kroneckerMap_apply, unitIns, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : y = y' <;> simp [h, e]

include hβ in
theorem renumW_adj_mul_unitIns : (renumW β Y)ᴴ * unitIns (F := F) sB Y = unitIns (F := F) sA Y := by
  rw [← renumW_mul_unitIns hβ, ← Matrix.mul_assoc, renumW_iso hβ, Matrix.one_mul]

/-- **A passage on the free unit is the passage read on the free modules, carried back.** -/
theorem pass_unitIns_eq_freeLA {M' : ℕ} (s : Fin M' → Bool) (P : F.Carrier Y) {L : Type} [Fintype L] [DecidableEq L]
    {r l : (F.Tup s → ℂ) → Matrix L L ℂ} (hr : IsRightActionOf s r) (hl : IsLeftActionOf s l)
    (Rm : Matrix ((F.Tup s × Y) × L) (L × (F.Tup s × Y)) ℂ)
    (hs : Rmᴴ * Rm = balanceWith s r (adjLeft (Y := Y) F s))
    (ht : Rm * Rmᴴ = balanceWith s (adjRight F s P) l) :
    Rm * ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := F) s Y) =
      freeLA s Y P l * ((freeLA s Y P l)ᴴ * Rm * freeRA s Y r) := by
  have hBh : (balanceWith s (adjRight F s P) l)ᴴ = balanceWith s (adjRight F s P) l := by
    rw [← ht, conjTranspose_mul, conjTranspose_conjTranspose]
  have hsrc : Rm * balanceWith s r (adjLeft (Y := Y) F s) = Rm := by
    refine mul_gram_eq_self Rm _ hs (balanceWith_idem hr isLeftActionOf_adjLeft) ?_
    rw [← hs, conjTranspose_mul, conjTranspose_conjTranspose]
  have htgt : balanceWith s (adjRight F s P) l * Rm = Rm := by
    rw [← ht, Matrix.mul_assoc, mul_gram_of_idem Rm (by rw [hs]; exact balanceWith_idem hr isLeftActionOf_adjLeft)]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, freeLA_range s Y P hl hBh, htgt, freeRA, ← Matrix.mul_assoc, hsrc]

/-- **The free reading on the generators `x ↦ x ⊗ 𝟙_ℛ`**: if the free reading of a passage is `R̲` beside the passage
`c` of `ℛ` through `T`, which carries the unit of `ℛ` across, then on `x ⊗ 𝟙_ℛ ⊗ t` it is `R̲` followed by `t ⊗ x ↦
t ⊗ x ⊗ 𝟙_ℛ`. -/
theorem free_onesIns {T L R : Type} [Fintype T] [DecidableEq T] [Fintype L] [DecidableEq L] [Fintype R]
    [DecidableEq R] (Mm : Matrix (T × (L × R)) ((L × R) × T) ℂ) (Rb : Matrix (T × L) (L × T) ℂ)
    (c : Matrix (T × R) (R × T) ℂ) (hc : UnitAcross c)
    (h : Mm.submatrix (Equiv.prodAssoc T L R) (Equiv.prodAssoc L R T).symm =
      (Rb ⊗ₖ (1 : Matrix R R ℂ)) * ((1 : Matrix L L ℂ) ⊗ₖ c).submatrix (Equiv.prodAssoc L T R) id) :
    Mm * (onesInsR L R ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ onesInsR L R) * Rb := by
  ext ⟨t, x, r⟩ ⟨x', t'⟩
  have hM : ∀ r'', Mm (t, (x, r)) ((x', r''), t') = ∑ t₃, Rb (t, x) (x', t₃) * c (t₃, r) (r'', t') := by
    intro r''
    have e := congrFun (congrFun h ((t, x), r)) (x', (r'', t'))
    simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply] at e
    rw [e, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, id,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hc' : ∀ w r w', ∑ a, c (w, r) (a, w') = if w = w' then 1 else 0 := hc
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, onesInsR, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [hM]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hc', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [onesInsR]

end Generic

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
    (d := d) hpc) {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) (rest : Fin (k + 1) → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))

include hβ in
theorem placeW_iso :
    (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
      placeW M xfer roots conj keep positive d B sort rest (β := β) = 1 :=
  renumPart_iso hβ _ (frontPart_bimodule M xfer roots conj keep positive d B rest).1

theorem placeW_left (η : (shoreFamily M).Tup sort → ℂ) :
    placeW M xfer roots conj keep positive d B sort rest (β := β) *
        (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l η =
      adjLeft (Y := B.L) (shoreFamily M) sort η * placeW M xfer roots conj keep positive d B sort rest (β := β) :=
  renumPart_left hβ _ _ (frontPart_bimodule M xfer roots conj keep positive d B rest).2.2.1 η

theorem placeW_right (η : (shoreFamily M).Tup sort → ℂ) :
    placeW M xfer roots conj keep positive d B sort rest (β := β) *
        (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r η =
      adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B) η *
        placeW M xfer roots conj keep positive d B sort rest (β := β) :=
  renumPart_right hβ _ _ (renumPasses_of_natural hn _) _
    (frontPart_bimodule M xfer roots conj keep positive d B rest).2.2.2 η

include hβ in
/-- **The part `Θ_c = W_c W_c^*` commutes with the left action of `𝒩`.** -/
theorem placeW_range_left (η : (shoreFamily M).Tup sort → ℂ) :
    placeW M xfer roots conj keep positive d B sort rest (β := β) *
        (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ * adjLeft (Y := B.L) (shoreFamily M) sort η =
      adjLeft (Y := B.L) (shoreFamily M) sort η * (placeW M xfer roots conj keep positive d B sort rest (β := β) *
        (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have h2 := (frontPart_bimodule M xfer roots conj keep positive d B rest).2.1
  rw [placeW, renumPart_range hβ _ _ h2]
  have hL := renumW_adjLeft hβ (Y := B.L) (βᴴ *ᵥ η)
  rw [Matrix.mulVec_mulVec, hβ.coiso, Matrix.one_mulVec] at hL
  have hL' : (renumW β B.L)ᴴ * adjLeft (Y := B.L) (shoreFamily M) sort η =
      adjLeft (Y := B.L) (shoreFamily M) (CodeFamily.appendSort rest bundleSort) (βᴴ *ᵥ η) * (renumW β B.L)ᴴ := by
    calc (renumW β B.L)ᴴ * adjLeft (Y := B.L) (shoreFamily M) sort η
        = (renumW β B.L)ᴴ * (adjLeft (Y := B.L) (shoreFamily M) sort η * renumW β B.L) * (renumW β B.L)ᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, renumW_coiso hβ, Matrix.mul_one]
      _ = _ := by rw [← hL, ← Matrix.mul_assoc, renumW_iso hβ, Matrix.one_mul]
  have hT := bundleTheta_adjLeft (partBim M xfer roots conj keep positive d B) hM
    (sort := CodeFamily.appendSort rest bundleSort) (l := longPos (P := k + 1) (0 : Fin 2))
    (r := longPos (P := k + 1) (1 : Fin 2)) (hl := frontSort_zero rest) (hr := frontSort_one rest) (βᴴ *ᵥ η)
  calc renumW β B.L * bundleTheta (CodeFamily.appendSort rest bundleSort) (longPos (P := k + 1) (0 : Fin 2))
        (longPos (P := k + 1) (1 : Fin 2)) (frontSort_zero rest) (frontSort_one rest)
        (partBim M xfer roots conj keep positive d B) * (renumW β B.L)ᴴ * adjLeft (Y := B.L) (shoreFamily M) sort η
      = renumW β B.L * (bundleTheta (CodeFamily.appendSort rest bundleSort) (longPos (P := k + 1) (0 : Fin 2))
        (longPos (P := k + 1) (1 : Fin 2)) (frontSort_zero rest) (frontSort_one rest)
        (partBim M xfer roots conj keep positive d B) *
          adjLeft (Y := B.L) (shoreFamily M) (CodeFamily.appendSort rest bundleSort) (βᴴ *ᵥ η)) * (renumW β B.L)ᴴ := by
        rw [Matrix.mul_assoc _ (renumW β B.L)ᴴ, hL']; simp only [Matrix.mul_assoc]
    _ = (renumW β B.L * adjLeft (Y := B.L) (shoreFamily M) (CodeFamily.appendSort rest bundleSort) (βᴴ *ᵥ η)) *
        bundleTheta (CodeFamily.appendSort rest bundleSort) (longPos (P := k + 1) (0 : Fin 2))
        (longPos (P := k + 1) (1 : Fin 2)) (frontSort_zero rest) (frontSort_one rest)
        (partBim M xfer roots conj keep positive d B) * (renumW β B.L)ᴴ := by
        rw [hT]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hL]; simp only [Matrix.mul_assoc]

theorem placeD_left (η : (shoreFamily M).Tup sort → ℂ) :
    (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ * adjLeft (Y := B.L) (shoreFamily M) sort η =
      (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l η *
        (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ :=
  partAdj_left sort _ (placeW_iso M xfer roots conj keep positive d B sort rest hβ)
    (placeW_left M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB)
    (placeW_range_left M xfer roots conj keep positive d B sort rest hβ) η

theorem placeD_right (η : (shoreFamily M).Tup sort → ℂ) :
    (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
        adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B) η =
      (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r η *
        (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ :=
  partAdj_right sort _ (fun η => listLeft_star_pos sort η) _
    (placeW_iso M xfer roots conj keep positive d B sort rest hβ)
    (placeW_right M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) η

include hβ in
/-- **The generators of the part at `c` are `x ↦ x ⊗ 𝟙_ℛ`**: `W_c^* (𝟙 ⊗ ·) = i_X`. -/
theorem placeIns_eq :
    partIns sort (placeW M xfer roots conj keep positive d B sort rest (β := β)) =
      onesInsR B.L ((shoreFamily M).Tup rest) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  rw [partIns, placeW, conjTranspose_mul, Matrix.mul_assoc, renumW_adj_mul_unitIns hβ, partW, frontW,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, longOut_mul_unitIns]
  have hb := baseW_adj_unitIns hM (partBim M xfer roots conj keep positive d B)
  ext ⟨x, r⟩ y
  rw [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_one, mul_zero, mul_ite, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Matrix.mul_apply, hb]
  simp [onesInsR, Matrix.one_apply]

/-- **The passage of the lift over `𝒪 ⊗ ℛ` on the generators**: `R (i_X ⊗ 𝟙) = freeLA (1 ⊗ i_X) R̲_{X,T}`. -/
theorem frontPass_key (T : List Bool) :
    frontPass M xfer roots conj keep positive d B rest T *
        (onesInsR B.L ((shoreFamily M).Tup rest) ⊗ₖ
          unitIns (F := shoreFamily M) (CodeFamily.appendSort rest bundleSort) (strType q T)) =
      freeLA (CodeFamily.appendSort rest bundleSort) (strType q T) ((shoreKindCharts M).strCarrier T)
          (frontBim M xfer roots conj keep positive d B rest).l *
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ onesInsR B.L ((shoreFamily M).Tup rest)) *
        (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) := by
  have hF := frontLift_pass_free M xfer roots conj keep positive d B rest T
  have hO := free_onesIns _ _ _ (framePassage_unitAcross (shoreFamily M) rest ((shoreKindCharts M).strCarrier T)) hF
  have hU := pass_unitIns_eq_freeLA (CodeFamily.appendSort rest bundleSort) ((shoreKindCharts M).strCarrier T)
    (frontBim M xfer roots conj keep positive d B rest).isRightActionOf
    (frontBim M xfer roots conj keep positive d B rest).isLeftActionOf
    (frontPass M xfer roots conj keep positive d B rest T)
    ((frontLift M xfer roots conj keep positive d B rest).isPass T).1
    ((frontLift M xfer roots conj keep positive d B rest).isPass T).2.1
  have e : onesInsR B.L ((shoreFamily M).Tup rest) ⊗ₖ
      unitIns (F := shoreFamily M) (CodeFamily.appendSort rest bundleSort) (strType q T) =
      ((1 : Matrix (B.L × (shoreFamily M).Tup rest) (B.L × (shoreFamily M).Tup rest) ℂ) ⊗ₖ
        unitIns (F := shoreFamily M) (CodeFamily.appendSort rest bundleSort) (strType q T)) *
      (onesInsR B.L ((shoreFamily M).Tup rest) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e, ← Matrix.mul_assoc, hU, Matrix.mul_assoc, hO, ← Matrix.mul_assoc]

/-- **The passage of the lift at `c` on the generators** (proof of Lemma 15.59):
`R_{X^♮_c,T} (i_X ⊗ 𝟙) = freeLA (1 ⊗ i_X) R̲_{X,T}`. -/
theorem placePass_key (T : List Bool) :
    conjLR (renumW β (strType q T)) (renumW β (strType q T)) (frontPass M xfer roots conj keep positive d B rest T) *
        (onesInsR B.L ((shoreFamily M).Tup rest) ⊗ₖ unitIns (F := shoreFamily M) sort (strType q T)) =
      freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T)
          (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l *
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ onesInsR B.L ((shoreFamily M).Tup rest)) *
        (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T) := by
  have hP : ∀ T, RenumPasses β ((shoreKindCharts M).strCarrier T) := fun T => renumPasses_of_natural hn _
  have hbal := balance_renum_right hβ hP (frontBim M xfer roots conj keep positive d B rest) T
  rw [conjLR]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, renumW_adj_mul_unitIns hβ, frontPass_key, freeLA, freeLA,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hbal, Matrix.mul_assoc _ (renumW β (strType q T) ⊗ₖ _), ← mul_kronecker_mul, Matrix.one_mul,
    renumW_mul_unitIns hβ]
  rfl

end Bundle

end SymPlGH.Paper.Section15Steps
