module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreLetters
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMerge
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreRanges
public import SymPlGH.Evaluation.Odd.Record.ChargedCouponBank
public import SymPlGH.Evaluation.Odd.Structure.ShoreWirePin
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The pin of the outer codes inside the wire and its dual is a member (Lemmas 15.17 and 15.16 and Section 15)

Lemmas 15.17 and 15.16 (the reader `ρ := (I ⊗ p_0^*) c_0` is actual), Section 15
(the caps of the carriers are actual).

At the matrices `M` of the left shore, with the wire `V = W 1` and its dual `Vᵛ = W (N − 1)` as charged base letters
(`wireBaseV`, `wireBaseVd`):

* `wirePinReader_mem`: **the reader of `V` by the one-slot algebra at its copied point pair** is a member from
  `(O_L ⊗ O_R) ⊗ V` to `V`: the passage of the one-slot algebra through `V` followed by the adjoint of the indicator
  state of the copied point pair;
* `wirePairCup_mem`: the cup of `V Vᵛ` is a member up to a nonzero scalar;
* `wirePinRaw_mem`: **the raw pin `c ↦ z_c` is a member** up to a nonzero scalar from the one-slot algebra
  `O_L ⊗ O_R` at its chart to `V ⊗ Vᵛ` at the pin charts: `(ρ ⊗ 1) (1 ⊗ cup)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  (M : pair.ShoreMatrices C finite S.charts)

open scoped Notation.Lp

/-- **The wire `V = W 1` as a charged base letter.** -/
def wireBaseV : ChargedBase S := ⟨false, 1, M.L1, leftL1_eq M⟩

/-- **The dual of the wire `Vᵛ = W (N − 1)` as a charged base letter.** -/
def wireBaseVd : ChargedBase S := ⟨false, period - 1, M.Lv, leftLv_eq M⟩

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n) (positive : 0 < q)

include xfer conj keep roots positive in
/-- **The reader of the wire by the one-slot algebra at its copied point pair is a member** (Lemma 15.16): from
`(O_L ⊗ O_R) ⊗ V` to `V ⊗ 𝟙`, the passage of the one-slot algebra through `V` followed by the adjoint of the indicator
state of the copied point pair. -/
theorem wirePinReader_mem :
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (pointColumn (oneSlotRefPt S))ᴴ) * pairPassage (S := S) M.L1 ∈
      (Lp).currentCodeMapBank (Fin.append (shores (oneSlotWord D period)) (shores (wireBaseV M).word))
        (Fin.append (shores (wireBaseV M).word) (shores (.empty : Word (Letter Lp))))
        (Fin.append (currents (oneSlotWord D period)) (currents (wireBaseV M).word))
        (Fin.append (currents (wireBaseV M).word) (currents (.empty : Word (Letter Lp))))
        (orderedProductChart (oneSlotChart S) (wordPinChart (wireBaseV M).word))
        (orderedProductChart (wordPinChart (wireBaseV M).word) (emptyChart q)) := by
  have h1 := pairPassage_mem xfer S C conj keep (wordPinChart_iso (wireBaseV M).word) (wireBaseV M).car
    (fun o => (wireBaseV M).pass_mem xfer o)
  have hpt := local_adjoint C conj keep (oneSlot_refPoint_mem S xfer C finite roots)
  have hV := one_mem_bank_pinChart (thetaData C positive)
    (wireBaseV M).word (Equiv.refl _)
  rw [Equiv.coe_refl, Matrix.submatrix_id_id] at hV
  have h2 := (Lp).currentCodeMapBank_parallel hV hpt
  exact (Lp).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (wordPinChart_iso (wireBaseV M).word) (oneSlotChart_iso S)) h1 h2

/-- The current of the dual of the wire is the opposite of the current of the wire. -/
theorem wireCurrent_dual :
    baseCurrent D period false (period - 1) = -baseCurrent D period false 1 :=
  SymPlGH.Evaluation.Odd.Record.baseCurrent_left_pred_neg ..

include positive in
/-- **The cup of the wire and its dual is a member** up to a nonzero scalar (Section 15: the caps of the carriers are
actual): `Σ_y e_y ⊗ e_y` from the empty word to `V Vᵛ` at the pin charts. -/
theorem wirePairCup_mem : ∃ c : ℂ, c ≠ 0 ∧
    c • (Matrix.of fun (yy : Fin q × Fin q) (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0) ∈
      (Lp).currentCodeMapBank (shores (.empty : Word (Letter Lp)))
        (Fin.append (shores (wireBaseV M).word) (shores (wireBaseVd M).word))
        (currents (.empty : Word (Letter Lp)))
        (Fin.append (currents (wireBaseV M).word) (currents (wireBaseVd M).word))
        (emptyChart q) (orderedProductChart (wordPinChart (wireBaseV M).word) (wordPinChart (wireBaseVd M).word)) := by
  obtain ⟨Mi⟩ := exists_localComplexMirror (D := D) C
  have key : ∀ w : (Lp).PortCurrent, w = -baseCurrent D period false 1 → ∃ c : ℂ, c ≠ 0 ∧
      c • (Matrix.of fun (yy : Fin q × Fin q) (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0) ∈
        (Lp).currentCodeMapBank (shores (.empty : Word (Letter Lp)))
          (Fin.append (shores (wireBaseV M).word) (shores (.letter (false, w) : Word (Letter Lp))))
          (currents (.empty : Word (Letter Lp)))
          (Fin.append (currents (wireBaseV M).word) (currents (.letter (false, w) : Word (Letter Lp))))
          (emptyChart q) (orderedProductChart (wordPinChart (wireBaseV M).word)
            (wordPinChart (.letter (false, w) : Word (Letter Lp)))) := by
    rintro w rfl
    have hcup := isPaletteMap_cup (thetaData C positive) false (baseCurrent D period false 1)
    rcases mem_bank_of_isPaletteMap (thetaData C positive) Mi (typedChart_wordPinChart .empty)
        (typedChart_wordPinChart _) (wordPinChart_typed _) (wordPinChart_typed _) hcup with h0 | ⟨c, hc, h⟩
    · exfalso
      have e := congrFun (congrFun h0 ((⟨0, positive⟩ : Fin q), (⟨0, positive⟩ : Fin q))) ()
      simp at e
    · refine ⟨c, hc, ?_⟩
      rw [shores_tensor, currents_tensor] at h
      exact h
  exact key _ wireCurrent_dual

/-- The reader of the wire at the copied point pair. -/
abbrev wirePinReader : Matrix (Fin q × Unit) (oneSlotPt S × Fin q) ℂ :=
  ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (pointColumn (oneSlotRefPt S))ᴴ) * pairPassage (S := S) M.L1

/-- The cup of the wire and its dual. -/
abbrev wirePairCup : Matrix (Fin q × Fin q) Unit ℂ := Matrix.of fun yy _ => if yy.1 = yy.2 then (1 : ℂ) else 0

/-- **The raw pin is the reader beside the dual after the cup beside the one-slot algebra.** -/
theorem wirePinRaw_eq_read :
    (((wirePinReader M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ wirePairCup).submatrix (Equiv.prodAssoc _ _ _) id).submatrix
      (fun yy : Fin q × Fin q => ((yy.1, ()), yy.2)) (fun c : oneSlotPt S => (c, ()))) =
      M.wirePinRaw := by
  have hρ : ∀ (y : Fin q) (c : oneSlotPt S) (z : Fin q), wirePinReader M (y, ()) (c, z) =
      passageBlock (pairPassage (S := S) M.L1) (oneSlotRefPt S) c y z := by
    intro y c z
    show (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (pointColumn (oneSlotRefPt S))ᴴ) * pairPassage (S := S) M.L1)
      (y, ()) (c, z) = _
    rw [Matrix.mul_apply, Fintype.sum_eq_single (y, oneSlotRefPt S)]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply, pointColumn,
        Matrix.of_apply, ite_true, star_one, mul_one, one_mul]
      rfl
    · rintro ⟨y', c'⟩ hb
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, pointColumn,
        Matrix.of_apply]
      by_cases h1 : y = y'
      · subst h1
        have hc : c' ≠ oneSlotRefPt S := fun h => hb (by rw [h])
        simp [hc]
      · simp [h1]
  ext ⟨y₁, y₂⟩ ⟨l, r⟩
  show ((wirePinReader M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
      ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ wirePairCup (q := q)).submatrix
        (Equiv.prodAssoc (oneSlotPt S) (Fin q) (Fin q)) id) ((y₁, ()), y₂) ((l, r), ()) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply, id, Matrix.one_apply,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, hρ]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rfl

include xfer conj keep roots positive in
/-- **The raw pin of the outer codes in the wire and its dual is a member** up to a nonzero scalar (Section 15):
from the one-slot algebra `O_L ⊗ O_R` at its chart to `V ⊗ Vᵛ` at the pin charts, as the reader of `V` beside `Vᵛ`
after the cup of `V Vᵛ` beside the one-slot algebra. -/
theorem wirePinRaw_mem : ∃ c : ℂ, c ≠ 0 ∧ c • M.wirePinRaw ∈
    (Lp).currentCodeMapBank (shores (oneSlotWord D period))
      (Fin.append (shores (wireBaseV M).word) (shores (wireBaseVd M).word))
      (currents (oneSlotWord D period))
      (Fin.append (currents (wireBaseV M).word) (currents (wireBaseVd M).word))
      (oneSlotChart S) (orderedProductChart (wordPinChart (wireBaseV M).word) (wordPinChart (wireBaseVd M).word)) := by
  obtain ⟨c, hc, hcup⟩ := wirePairCup_mem M positive
  have m4 := (Lp).currentCodeMapBank_parallel (oneSlot_wire S xfer) hcup
  have m5 := (Lp).currentCodeMapBank_assocOutputLeft m4
  have hρ := wirePinReader_mem M xfer conj keep roots positive
  have hVd := one_mem_bank_pinChart (thetaData C positive) (wireBaseVd M).word (Equiv.refl _)
  rw [Equiv.coe_refl, Matrix.submatrix_id_id] at hVd
  have m6 := (Lp).currentCodeMapBank_parallel hρ hVd
  have m7 := (Lp).currentCodeMapBank_series (by
    convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ (oneSlotChart_iso S)
      (wordPinChart_iso (wireBaseV M).word)) (wordPinChart_iso (wireBaseVd M).word)) m5 m6
  have m8 := (Lp).currentCodeMapBank_recastCuts m7 (u' := shores (oneSlotWord D period))
    (v' := Fin.append (shores (wireBaseV M).word) (shores (wireBaseVd M).word))
    (p' := currents (oneSlotWord D period))
    (q' := Fin.append (currents (wireBaseV M).word) (currents (wireBaseVd M).word))
    (A' := oneSlotChart S)
    (B' := orderedProductChart (wordPinChart (wireBaseV M).word) (wordPinChart (wireBaseVd M).word))
    rfl rfl (funext fun i => Fin.append_left _ _ i) (by funext i; fin_cases i <;> rfl)
    (funext fun i => Fin.append_left _ _ i) (by funext i; fin_cases i <;> rfl)
    (Equiv.prodPUnit (oneSlotPt S)).symm ((Equiv.prodPUnit (Fin q)).symm.prodCongr (Equiv.refl (Fin q)))
    (by ext z x; exact mul_one _)
    (by
      ext z ⟨x, y⟩
      simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.prodPUnit_symm_apply, Equiv.refl_apply, id_eq]
      erw [Matrix.kroneckerMap_apply, mul_one]
      rfl)
  refine ⟨c, hc, ?_⟩
  refine Set.mem_of_eq_of_mem ?_ m8
  ext i j
  have key := congrFun (congrFun (wirePinRaw_eq_read M) i) j
  change c * M.wirePinRaw i j = ((wirePinReader M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
    ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ (c • wirePairCup (q := q))).submatrix
      (Equiv.prodAssoc (oneSlotPt S) (Fin q) (Fin q)) id) ((i.1, ()), i.2) (j, ())
  rw [← key]
  change c * ((wirePinReader M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
    ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ wirePairCup (q := q)).submatrix
      (Equiv.prodAssoc (oneSlotPt S) (Fin q) (Fin q)) id) ((i.1, ()), i.2) (j, ()) = _
  simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

end SymPlGH.Evaluation.Odd.Record
