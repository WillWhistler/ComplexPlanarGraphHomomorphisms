module

public import SymPlGH.Paper.Section15StepsBundlesLongerLists
public import SymPlGH.Paper.Section15StepsBothSidesRows
public import SymPlGH.Paper.Section15StepsBothSidesColumns
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableRange
public import SymPlGH.Paper.Section15StepsStringPassagesProofRealisable

/-!
# Section 15.11, Lemma 15.56: the further lists pass an object of grade zero by a realisable map

Let `𝒩' = 𝒩 ⊗ ℛ` be a list algebra with further numbers. An object of grade zero, read in the chart of its string,
passes the list wire `ℛ` by a realisable map, letter by letter.

* `codeSymm_fineCarrier`, `rhoFine_block_herm`: the passages of the coarse codes through a fine wire are symmetric
  in the two code labels, so `ℛ` passes a dual letter as the letter.
* `rhoWord_eq_stringPass`, `rhoWord_realisable`, `objRho_realisable`: a string of fine classes, and an object of grade zero in the chart of
  its string, pass `ℛ` by a realisable map.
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Paper.Section15 (tupCarrier)
open SymPlGH.Evaluation.Odd.Opened (cableBlocks)
open WordChart
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Passages symmetric in the code labels -/

section Symm

variable {Y U : Type} [Fintype Y] [DecidableEq Y]

/-- **A passage symmetric in the code labels**: `p((y, u), (u', y')) = conj p((y, u'), (u, y'))`. -/
def CodeSymm (p : Matrix (Y × U) (U × Y) ℂ) : Prop :=
  ∀ y u u' y', p (y, u) (u', y') = star (p (y, u') (u, y'))

theorem codeSymm_coordinateCodeExchange [DecidableEq U] :
    CodeSymm (coordinateCodeExchange (D := U) (X := Y)) := by
  intro y u u' y'
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : u = u' <;> by_cases h2 : y = y' <;> simp [h1, h2, eq_comm]

theorem codeSymm_carrierPower_zero [Fintype U] [DecidableEq U] (T : Matrix (Y × U) (U × Y) ℂ) :
    CodeSymm (carrierPowerPassage T 0) := by
  intro y u u' y'
  simp only [carrierPowerPassage, Matrix.of_apply, supportedCarrierPower_zero, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem codeSymm_restrictPass {Z : Type} [Fintype Z] [DecidableEq Z] {p : Matrix (Y × U) (U × Y) ℂ}
    (hp : CodeSymm p) (J : Matrix Y Z ℂ) (hJ : ∀ y z, star (J y z) = J y z) :
    CodeSymm (Carrier.restrictPass p J) := by
  intro z u u' z'
  simp only [Carrier.restrictPass, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock, star_sum,
    star_mul', star_star, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hp y u u' y', hJ, hJ]

end Symm

section Cable

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A cable of passages symmetric in the code labels is symmetric in the tuples.** -/
theorem cableBlocks_codeSymm (P : F.Carrier Y) (hP : ∀ s, CodeSymm (P.pass s)) :
    ∀ {N : ℕ} (w : Fin N → σ) (z z' : F.Tup w) (a b : Y),
      cableBlocks (fun i => P.pass (w i)) z z' a b = star (cableBlocks (fun i => P.pass (w i)) z' z a b)
  | 0, w, z, z', a, b => by
    simp only [cableBlocks, List.ofFn_zero, List.prod_nil, Matrix.one_apply]
    split_ifs <;> simp
  | N + 1, w, z, z', a, b => by
    rw [F.cableBlocks_head w, F.cableBlocks_head w, Matrix.mul_apply, Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul']
    have e := cableBlocks_codeSymm P hP (Fin.tail w) (Fin.tail z) (Fin.tail z') y b
    exact congrArg₂ (· * ·) (hP (w 0) a (z 0) (z' 0) y) e

/-- **The blocks of the passage of a symmetric carrier through the lists are self-adjoint.** -/
theorem rhoPass_block_herm_of_codeSymm (P : F.Carrier Y) (hP : ∀ s, CodeSymm (P.pass s)) {N : ℕ} (w : Fin N → σ)
    (a b : Y) : (passageBlock (listRhoPass F w P) a b)ᴴ = passageBlock (listRhoPass F w P) a b := by
  ext z z'
  rw [Matrix.conjTranspose_apply, passageBlock_rhoPass, passageBlock_rhoPass, star_star]
  exact cableBlocks_codeSymm P hP w z z' b a

end Cable

/-! ### The passages at the shores -/

section Shores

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

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "K" => shoreKindCharts M

theorem star_hadamardIncidence_sub {I Dc Lc : Type} [Fintype Dc] [DecidableEq Lc] (e : I → Dc × Lc) (y : I)
    (z : Lc) : star ((hadamardClassIncidence : Matrix (Dc × Lc) Lc ℂ).submatrix e id y z) =
      (hadamardClassIncidence : Matrix (Dc × Lc) Lc ℂ).submatrix e id y z := by
  simp only [Matrix.submatrix_apply, hadamardClassIncidence, Matrix.of_apply, id]
  split_ifs
  · exact hadamardClassScale_adjoint
  · exact star_zero _

theorem codeSymm_DL (s : Bool) : CodeSymm (M.DL.pass s) := by
  cases s
  · rw [M.DL_false, mul_zero]
    apply codeSymm_restrictPass
    · exact codeSymm_carrierPower_zero _
    · intro y z
      exact star_hadamardIncidence_sub _ y z
  · rw [M.DL_true]
    exact codeSymm_coordinateCodeExchange

theorem codeSymm_DR (s : Bool) : CodeSymm (M.DR.pass s) := by
  cases s
  · rw [M.DR_false]
    exact codeSymm_coordinateCodeExchange
  · rw [M.DR_true]
    apply codeSymm_restrictPass
    · exact codeSymm_carrierPower_zero _
    · intro y z
      exact star_hadamardIncidence_sub _ y z

/-- **The passages of the coarse codes through a fine wire are symmetric in the code labels.** -/
theorem codeSymm_fineCarrier (b : Bool) (s : Bool) : CodeSymm ((fineCarrier M d b).pass s) := by
  cases b
  · exact codeSymm_DL M s
  · exact codeSymm_DR M s

/-- **The fine classes pass the further lists by self-adjoint blocks**, so a dual letter passes as the letter. -/
theorem rhoFine_block_herm {Pt : ℕ} (t : Fin Pt → Bool) (b : Bool) (a a' : fineWire d b) :
    (passageBlock (listRhoPass (shoreFamily M) t (fineCarrier M d b)) a a')ᴴ =
      passageBlock (listRhoPass (shoreFamily M) t (fineCarrier M d b)) a a' :=
  rhoPass_block_herm_of_codeSymm _ (codeSymm_fineCarrier M d b) t a a'

/-- **A string of fine classes passes the further lists letter by letter**, by the passages of its fine classes. -/
theorem rhoWord_eq_stringPass {Pt : ℕ} (t : Fin Pt → Bool) :
    ∀ L : List FineLetter, listRhoPass (shoreFamily M) t (wordCarrier M d L) =
      stringPass d (fun b => listRhoPass (shoreFamily M) t (fineCarrier M d b)) L
  | [] => by
    show listRhoPass (shoreFamily M) t (CodeFamily.Carrier.unitC (shoreFamily M)) = _
    rw [listRhoPass_unitC]
    rfl
  | ⟨b, du⟩ :: L => by
    have e : listRhoPass (shoreFamily M) t (wordCarrier M d ((b, du) :: L)) =
        successiveCablePassage (listRhoPass (shoreFamily M) t (objLetterCarrier M d (b, du)))
          (listRhoPass (shoreFamily M) t (wordCarrier M d L)) := by
      ext ⟨r, x⟩ ⟨x', r'⟩
      exact congrFun (congrFun (listRhoPass_tensor (shoreFamily M) t (objLetterCarrier M d (b, du))
        (wordCarrier M d L)) (r, x)) (x', r')
    rw [e, rhoWord_eq_stringPass t L]
    show _ = successiveCablePassage (letterPass d _ (b, du)) _
    congr 1
    cases du
    · simp only [letterPass, objLetterCarrier, Bool.false_eq_true, ite_false]
    · simp only [letterPass, objLetterCarrier, ite_true]
      rw [letterPassDual_listRhoPass]

variable {Pt : ℕ} (t : Fin (Pt + 1) → Bool)

include xfer roots conj keep positive in
/-- **A fine wire passes the further lists by a realisable map.** -/
theorem rhoFine_realisable (b : Bool) :
    ((fineWordAt M d b).tensor ((K).listChart t)).Realisable (((K).listChart t).tensor (fineWordAt M d b))
      (listRhoPass (shoreFamily M) t (fineCarrier M d b)) := by
  cases b
  · exact Corner.listRhoPass_realisable M xfer roots conj keep positive d t
  · exact Corner.listRhoPassR_realisable M xfer roots conj keep positive d t

include xfer roots conj keep positive in
/-- **A string of fine classes passes the further lists by a realisable map.** -/
theorem rhoWord_realisable (L : List FineLetter) :
    ((stringWC M (d := d) L).tensor ((K).listChart t)).Realisable (((K).listChart t).tensor (stringWC M (d := d) L))
      (listRhoPass (shoreFamily M) t (wordCarrier M d L)) := by
  rw [rhoWord_eq_stringPass M d t L]
  exact stringPass_realisable_of M xfer conj keep d (kindList_one_realisable M xfer t) _
    (fun b a a' => rhoFine_block_herm M d t b a a')
    (fun b => rhoFine_realisable M xfer roots conj keep positive d t b) L

include xfer roots conj keep positive in
/-- **An object of grade zero, read in the chart of its string, passes the further lists by a realisable map**:
`(1 ⊗ ι^*) ρ_W (ι ⊗ 1)`. -/
theorem objRho_realisable {n : ℕ} {s : Fin (n + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ}
    {FP : ∀ T : List Bool, FinePasses (K) s (shoreFineWires M d) pc (padded T)} (X : GradeZeroRange M d s pc FP) :
    ((rangeChart (stringWC M (d := d) X.word) X.incl X.iso).tensor ((K).listChart t)).Realisable
      (((K).listChart t).tensor (rangeChart (stringWC M (d := d) X.word) X.incl X.iso))
      (objRhoOf M d X.word X.incl t) := by
  have hPr := GradeZeroRange.inclProj_realisable M xfer d s X
  have hι := rangeChart_incl X.iso hPr
  have hιa := rangeChart_incl_adjoint X.iso hPr
  have hL := kindList_one_realisable M xfer t
  have r1 := hι.tensor hL
  have r2 := rhoWord_realisable M xfer roots conj keep positive d t X.word
  have r3 := hL.tensor hιa
  exact ((r1.comp r2).comp r3).of_eq (by unfold objRhoOf; simp only [Matrix.mul_assoc])

end Shores

end SymPlGH.Paper.Section15Steps
