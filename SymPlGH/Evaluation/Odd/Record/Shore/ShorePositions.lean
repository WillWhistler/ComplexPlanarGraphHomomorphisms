module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreLetters
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootFrame
public import SymPlGH.Evaluation.Odd.Fine.FrameCentralUnits
public import SymPlGH.Evaluation.Odd.Structure.OuterCodeInputs
public import SymPlGH.Evaluation.Odd.Structure.PositionLaws
public import SymPlGH.Evaluation.Odd.Structure.WireSupportAt
public import SymPlGH.Evaluation.Odd.Structure.ShoreHostAt
public import SymPlGH.Evaluation.Frames.PaletteFrameCorollaries
public import SymPlGH.Problem.Spectator.SpectatorWalshClassCharts
public import SymPlGH.Problem.RouteSOddSupportEntrance
public import SymPlGH.Problem.Cyclic.CyclicCheckerboardRawType

@[expose] public section

attribute [local simp] Function.swap

/-!
# The positions of the joint old opening are actual (Section 15, Theorems 13.16 and 15.11 and Lemma 13.19)

Section 15 (the point projections `z_c = z^L_l z^R_r`), Theorem 15.11 (the
point projections of the opening datum of the outer codes), Theorem 13.16 (slot products, units, adjoints and
permutations on the full frame are actual), Lemma 13.19 (opened points).

* `currentCodeMapBank_rightPlacedState`: a placed unary field of grade zero on the right shore, read as a state, is a
  member at the right pin chart; with the actual neutral mask of Lemma 15.8 it reads the support indicator.
* `currentCodeMapBank_rightClassPoint`: the copied point of the right outer code (its reference class) at the class
  chart is a member: the class restriction of the support indicator is `|S|^(1/2)` times the point
  (Corollary 15.10: the support is the reference class), the factor read by a square root of the field.
* `currentCodeMapBank_leftClassPoint`: the same for the left outer code, through the transposed palette.
* `outerCode_pointRight`, `outerCode_pointLeft`: the copied points of `O_R` and `O_L` at the local palette.
* `frameLeft_mem_bank`: the left multiplication of the frame by a member frame state, beside the empty word, is a
  member of the bank of palette frame data.
* `outerSlotPoint_mem`: the literal slot column of a point, the slot embedding of the point state, is a member frame
  state of the outer codes.
* `baseAct_unitPos`: the position of a point with point flips at a slot of its sort is an actual endomorphism of the
  empty word in the base letters (`Fine.frameAct_centralUnit`): the compression of the left multiplication by the literal
  slot column is the position (`Fine.compress_frameLeft`, `Fine.compSlotImage_literal`).
* `actual_unitLeft`, `actual_unitRight`: the left and right actions of an actual endomorphism of the unit on any
  object are actual.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart unitColumn frameCableWord frameCableChart)
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Kronecker

section Actions

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} (act : ActualClass d)

/-- The inverse left unitor is actual. -/
theorem actual_leftUnitor_inv (X : C) : (λ_ X).inv ∈ act.actual := by
  have h := act.adjoint_mem (act.leftUnitor_mem X)
  rwa [d.adjoint_leftUnitor] at h

/-- The inverse right unitor is actual. -/
theorem actual_rightUnitor_inv (X : C) : (ρ_ X).inv ∈ act.actual := by
  have h := act.adjoint_mem (act.rightUnitor_mem X)
  rwa [d.adjoint_rightUnitor] at h

/-- **The left action of an actual endomorphism of the unit is actual** on every object. -/
theorem actual_unitLeft {z : 𝟙_ C ⟶ 𝟙_ C} (hz : z ∈ act.actual) (X : C) :
    Chains.unitLeft z X ∈ act.actual :=
  act.comp_mem (actual_leftUnitor_inv act X) (act.comp_mem (act.whiskerRight_mem X hz) (act.leftUnitor_mem X))

/-- **The right action of an actual endomorphism of the unit is actual** on every object. -/
theorem actual_unitRight {z : 𝟙_ C ⟶ 𝟙_ C} (hz : z ∈ act.actual) (X : C) :
    Chains.unitRight z X ∈ act.actual :=
  act.comp_mem (actual_rightUnitor_inv act X) (act.comp_mem (act.whiskerLeft_mem X hz) (act.rightUnitor_mem X))

end Actions

section Placed

variable {q : ℕ} {Q : Presentation q q} (R' : ResiduePalette Q)

/-- **A placed unary field of grade zero on the right shore, read as a state, is a member** at the right pin chart. -/
theorem currentCodeMapBank_rightPlacedState {g : Fin q → Q.field.K} (A : PlacedUnaryField R' true 0 (g ∘ rightUnaryIndex)) :
    (Matrix.of fun (a : Fin q) (_ : Unit) => Q.field.complexEmbedding (g a)) ∈ R'.currentCodeMapBank
      (shores (.empty : Word (Letter R'))) (shores (.letter ((true, 0) : Letter R')))
      (currents (.empty : Word (Letter R'))) (currents (.letter ((true, 0) : Letter R')))
      (emptyChart q) (rightPinChart q) := by
  have neutral : R'.CurrentNeutral true (A.gadget.portCurrent 0 - 0) := by
    have h := A.compensated
    rw [ResidueBoundaryGadget.unaryCurrent_right] at h
    change (A.gadget.portCurrent 0 - 0).2 = 0
    rw [sub_zero]
    exact neg_eq_zero.mp h
  let G := stateOp A.gadget (0 : R'.PortCurrent) neutral
  have h1 : G.table = (stateCore A.gadget 0 neutral).table :=
    MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _
  have key : ∀ (y : Fin 1 → Fin q ⊕ Fin q) (x : Fin 0 → Fin q ⊕ Fin q), G.table y x = A.gadget.tensor y :=
    fun y x => by rw [h1]; exact table_stateCore A.gadget 0 neutral y x
  refine ⟨G, A.scale, A.scaleLive, ?_⟩
  funext (y : Fin 1 → Fin q ⊕ Fin q) (x : Fin 0 → Fin q ⊕ Fin q)
  change Q.field.complexEmbedding (G.table y x) =
    Q.field.complexEmbedding A.scale * ((rightPinChart q * Matrix.of fun (a : Fin q) (_ : Unit) =>
      Q.field.complexEmbedding (g a)) * (emptyChart q)ᴴ) y x
  rw [key y x, Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply]
  simp only [Matrix.of_apply, emptyChart, Matrix.conjTranspose_apply, star_one, mul_one]
  rcases hy : y 0 with c | c
  · have wrong : ¬ ∀ j, shoreSide (y j) = shores (.letter ((true, 0) : Letter R')) j := by
      intro h
      have := h 0
      rw [hy] at this
      simp [shores, flat, shoreSide] at this
    have z := G.table_eq_zero_of_wrong_output x y wrong
    rw [key] at z
    rw [z, map_zero]
    symm
    rw [Finset.sum_eq_zero fun d _ => ?_, mul_zero]
    simp only [rightPinChart, physicalPinChart, Matrix.of_apply, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro e
    have := congrFun e 0
    rw [hy] at this
    exact absurd this (fun h => Sum.inl_ne_inr h)
  · have yeq : y = fun _ => shoreColour true c := by
      funext j
      rw [Subsingleton.elim j 0, hy]
      rfl
    have r := A.read ⟨shoreColour true c, shoreSide_shoreColour true c⟩
    rw [yeq]
    change Q.field.complexEmbedding (A.gadget.tensor (fun _ => (⟨shoreColour true c,
      shoreSide_shoreColour true c⟩ : UnmarkedUnary.Colour q q true).val)) = _
    rw [r, map_mul]
    congr 1
    rw [Finset.sum_eq_single c]
    · simp [rightPinChart, physicalPinChart, singleHostNumbering, shoreColour, rightUnaryIndex]
    · intro d _ hd
      simp only [rightPinChart, physicalPinChart, Matrix.of_apply, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
      intro e
      exact absurd (Sum.inr_injective (congrFun e 0)).symm hd
    · simp

/-- **The copied point of the right outer code at its class chart is a member** (Corollary 15.10 and
Theorem 15.11): the support indicator, restricted to the classes, is `|S|^(1/2)` times the indicator of the
reference class, the factor read by a field element. -/
theorem currentCodeMapBank_rightClassPoint {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
    (CR : MaskedHadamardClassNumbering H S) {g : Fin q → Q.field.K}
    (A : PlacedUnaryField R' true 0 (g ∘ rightUnaryIndex))
    (maskRead : ∀ a, Q.field.complexEmbedding (g a) = if a ∈ S then 1 else 0)
    (root : Q.field.K) (readRoot : Q.field.complexEmbedding root = hadamardClassScale S * S.card)
    (wire : (1 : Matrix (Fin (Fintype.card (Fin q) / S.card)) (Fin (Fintype.card (Fin q) / S.card)) ℂ) ∈
      R'.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) 0 0
      (rightPinChart q * CR.classInclusion) (rightPinChart q * CR.classInclusion)) :
    (Matrix.of fun (d : Fin (Fintype.card (Fin q) / S.card)) (_ : Unit) =>
        if d = CR.referenceClass then (1 : ℂ) else 0) ∈ R'.currentCodeMapBank
      (shores (.empty : Word (Letter R'))) (fun _ : Fin 1 => true)
      (currents (.empty : Word (Letter R'))) 0
      (emptyChart q) (rightPinChart q * CR.classInclusion) := by
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨_, CR.anchor.property⟩
  have hsc : hadamardClassScale S ≠ 0 := by
    unfold hadamardClassScale
    have : (0 : ℝ) < Real.sqrt (Fintype.card S : ℝ) := Real.sqrt_pos.mpr (by
      rw [Fintype.card_coe]; exact_mod_cast hS)
    exact_mod_cast (inv_pos.mpr this).ne'
  have rootLive : root ≠ 0 := by
    intro h
    rw [h, map_zero] at readRoot
    exact mul_ne_zero hsc (by exact_mod_cast hS.ne') readRoot.symm
  have value : CR.classInclusionᴴ * (Matrix.of fun (a : Fin q) (_ : Unit) => Q.field.complexEmbedding (g a)) =
      Q.field.complexEmbedding root • (Matrix.of fun (d : Fin (Fintype.card (Fin q) / S.card)) (_ : Unit) =>
        if d = CR.referenceClass then (1 : ℂ) else 0) := by
    ext d u
    rw [readRoot, Matrix.mul_apply, Matrix.smul_apply]
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply, MaskedHadamardClassNumbering.classInclusion_apply,
      maskRead, apply_ite star, star_zero, hadamardClassScale_adjoint, smul_eq_mul]
    have e : ∀ i : Fin q, (if (CR.column i).1 = d then hadamardClassScale S else 0) * (if i ∈ S then (1 : ℂ) else 0) =
        if d = CR.referenceClass then (if i ∈ S then hadamardClassScale S else 0) else 0 := by
      intro i
      by_cases hi : i ∈ S
      · have hc := (CR.maskClass i).mpr hi
        by_cases hd : d = CR.referenceClass
        · subst hd
          simp [hi, hc]
        · have hne : ¬ (CR.column i).1 = d := fun h => hd (h ▸ hc)
          simp [hi, hd, hne]
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ => e i]
    by_cases hd : d = CR.referenceClass
    · simp only [hd, ite_true, mul_one]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    · simp [hd]
  have ones := currentCodeMapBank_rightPlacedState R' A
  have restrict := currentCodeMapBank_classRestrict R' wire
  have ones' := R'.currentCodeMapBank_recastCuts (u' := shores (.empty : Word (Letter R')))
    (v' := fun _ : Fin 1 => true) (p' := currents (.empty : Word (Letter R'))) (q' := 0)
    (A' := emptyChart q) (B' := rightPinChart q) ones rfl rfl rfl
    (by funext j; rfl) rfl (by funext j; rfl) (Equiv.refl Unit) (Equiv.refl (Fin q)) rfl rfl
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at ones'
  have series := R'.currentCodeMapBank_series
    (by convert physicalPinChart_isometry (singleHostNumbering
      (⟨Sum.inr, Sum.inr_injective⟩ : Fin q ↪ Fin q ⊕ Fin q))) ones' restrict
  rw [value] at series
  exact currentCodeMapBank_of_smul_read R' rootLive series

/-- **The copied point of the left outer code at its class chart is a member**: the right statement at the transposed
palette, read back through the exchange of shores. -/
theorem currentCodeMapBank_leftClassPoint {H : Matrix (Fin q) (Fin q) ℂ} {T : Finset (Fin q)}
    (CL : MaskedHadamardClassNumbering Hᵀ T) {g : Fin q → Q.field.K}
    (A : PlacedUnaryField R' false 0 (g ∘ leftUnaryIndex))
    (maskRead : ∀ a, Q.field.complexEmbedding (g a) = if a ∈ T then 1 else 0)
    (root : Q.field.K) (readRoot : Q.field.complexEmbedding root = hadamardClassScale T * T.card)
    (wire : (1 : Matrix (Fin (Fintype.card (Fin q) / T.card)) (Fin (Fintype.card (Fin q) / T.card)) ℂ) ∈
      R'.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0
      ((rightPinChart q * CL.classInclusion).submatrix (fun x => Sum.swap ∘ x) id)
      ((rightPinChart q * CL.classInclusion).submatrix (fun x => Sum.swap ∘ x) id)) :
    (Matrix.of fun (d : Fin (Fintype.card (Fin q) / T.card)) (_ : Unit) =>
        if d = CL.referenceClass then (1 : ℂ) else 0) ∈ R'.currentCodeMapBank
      (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => false) (Fin.elim0 : Fin 0 → R'.PortCurrent) 0
      ((emptyChart q).submatrix (fun x => Sum.swap ∘ x) id)
      ((rightPinChart q * CL.classInclusion).submatrix (fun x => Sum.swap ∘ x) id) := by
  have back : ∀ {n : ℕ} (z : Fin n → Fin q ⊕ Fin q), Sum.swap ∘ (Sum.swap ∘ z) = z := fun z => by
    funext j; simp
  have wireT := ResiduePalette.currentCodeMapBank_swapShores wire
  have wireT' := R'.transpose.currentCodeMapBank_recastCuts (u' := fun _ : Fin 1 => true)
    (v' := fun _ : Fin 1 => true) (p' := 0) (q' := 0)
    (A' := rightPinChart q * CL.classInclusion) (B' := rightPinChart q * CL.classInclusion) wireT rfl rfl
    (by funext j; rfl) (by funext j; rfl) (by funext j; rfl) (by funext j; rfl)
    (Equiv.refl _) (Equiv.refl _)
    (by ext z d; simp [Matrix.submatrix_apply, back]) (by ext z d; simp [Matrix.submatrix_apply, back])
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at wireT'
  have pointT := currentCodeMapBank_rightClassPoint R'.transpose CL A.swapShores maskRead root readRoot wireT'
  have back' := ResiduePalette.currentCodeMapBank_of_transpose pointT
  have fin := R'.currentCodeMapBank_recastCuts (u' := (Fin.elim0 : Fin 0 → Bool)) (v' := fun _ : Fin 1 => false)
    (p' := (Fin.elim0 : Fin 0 → R'.PortCurrent)) (q' := 0)
    (A' := (emptyChart q).submatrix (fun x => Sum.swap ∘ x) id)
    (B' := (rightPinChart q * CL.classInclusion).submatrix (fun x => Sum.swap ∘ x) id)
    back' rfl rfl (by funext j; exact j.elim0) (by funext j; rfl)
    (by funext j; exact j.elim0) (by funext j; rfl) (Equiv.refl _) (Equiv.refl _) rfl rfl
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at fin
  exact fin

end Placed

section Local

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)
  (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
  (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

include xfer roots C finite in
/-- **The copied point of `O_R` at its class chart is a member** (Corollary 15.10, Theorem 15.11 and
Lemma 15.8). -/
theorem outerCode_pointRight :
    (Matrix.of fun (d : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) (_ : Unit) =>
        if d = charts.right.referenceClass then (1 : ℂ) else 0) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (outerCodeWord D period true))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (outerCodeWord D period true)) (emptyChart q) (outerCodeChart charts true) := by
  obtain ⟨mask⟩ := pair.right.nonempty_rightMask
    (pair.right.flatSupportResources_of_finiteRawType (C.finite_markedRays_of_rawType finite _))
  obtain ⟨root, hroot⟩ := roots _ (card_le_q pair.rightSupport)
  have w := outerCode_wire xfer charts true
  change _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => true)
    (fun _ : Fin 1 => true) 0 0 (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion)
    (physicalPinChart (controlEmbedding q q) * charts.right.classInclusion) at w
  rw [← rightPinChart_eq] at w
  have u := currentCodeMapBank_rightClassPoint (FramedCyclicPresentation.localPalette D period) charts.right mask
    (fun a => pair.right.rightMaskTable_read _ a) root
    (hroot.trans (hadamardClassScale_mul_card _ (card_rightSupport_pos xfer)).symm) w
  rw [rightPinChart_eq] at u
  exact u

include xfer roots C finite in
/-- **The copied point of `O_L` at its class chart is a member** (Corollary 15.10, Theorem 15.11 and
Lemma 15.8). -/
theorem outerCode_pointLeft :
    (Matrix.of fun (d : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) (_ : Unit) =>
        if d = charts.left.referenceClass then (1 : ℂ) else 0) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (outerCodeWord D period false))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (outerCodeWord D period false)) (emptyChart q) (outerCodeChart charts false) := by
  obtain ⟨mask⟩ := pair.nonempty_leftMask (C.finite_markedRays_of_rawType finite _)
  obtain ⟨root, hroot⟩ := roots _ (card_le_q pair.leftSupport)
  have w := outerCode_wire xfer charts false
  change (1 : Matrix _ _ ℂ) ∈ _ at w
  change _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => false)
    (fun _ : Fin 1 => false) 0 0 (physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion)
    (physicalPinChart (leftColourEmbedding q q) * charts.left.classInclusion) at w
  rw [← leftPinChart_swap] at w
  have u := currentCodeMapBank_leftClassPoint (FramedCyclicPresentation.localPalette D period) charts.left mask
    (fun a => pair.leftMaskTable_read a) root
    (hroot.trans (hadamardClassScale_mul_card _ (card_leftSupport_pos xfer)).symm) w
  rw [leftPinChart_swap] at u
  rw [shores_empty_eq, currents_empty_eq]
  exact u

end Local


section FrameLeft

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (Dd : Fine.PaletteFrameData Pal F Y) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- **The left multiplication of the frame by a member frame state is a member** beside the empty word (Theorem 13.16:
slot products and states on the full frame are actual). -/
theorem frameLeft_mem_bank
    (mul : F.frameMul sort ∈ Pal.currentCodeMapBank (Fin.append (Dd.frameShores sort) (Dd.frameShores sort))
      (Dd.frameShores sort) (Fin.append (Dd.frameCurrents sort) (Dd.frameCurrents sort)) (Dd.frameCurrents sort)
      (orderedProductChart (Dd.frameChart sort) (Dd.frameChart sort)) (Dd.frameChart sort))
    {w : Matrix (F.Tup sort) Unit ℂ}
    (hw : w ∈ Pal.currentCodeMapBank (shores (.empty : Word (Letter Pal))) (Dd.frameShores sort)
      (currents (.empty : Word (Letter Pal))) (Dd.frameCurrents sort) (emptyChart q) (Dd.frameChart sort)) :
    (frobeniusLeftAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∈ Dd.bank sort .empty .empty := by
  have h1 := Pal.currentCodeMapBank_parallel hw (Dd.frame_wire sort)
  have h2 := Pal.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (Dd.frame_iso sort) (Dd.frame_iso sort)) h1 mul
  have h3 := bank_emptyInputLeft_drop (shores (.empty : Word (Letter Pal))) (currents (.empty : Word (Letter Pal))) h2
  have e : (F.frameMul sort * (w ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ))).submatrix id
      (Equiv.punitProd (F.Tup sort)).symm = frobeniusLeftAction (F.frameMul sort) w := rfl
  rw [e] at h3
  exact Pal.currentCodeMapBank_parallel h3 (Dd.pal_wire .empty)

end FrameLeft

section Positions

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

include xfer roots in
/-- **The literal slot column of a point is a member frame state** of the outer codes (Lemma 13.19, the opened points):
the slot embedding `γ_j` of the point state, the units of the codes at the other slots. -/
theorem outerSlotPoint_mem {N : ℕ} (sort : Fin (N + 1) → Bool) (j : Fin (N + 1)) (x : S.outer.X (sort j))
    (point : (Matrix.of fun (y : S.outer.X (sort j)) (_ : Unit) => if y = x then (1 : ℂ) else 0) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (outerCodeWord D period (sort j)))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (outerCodeWord D period (sort j))) (emptyChart q) (outerCodeChart S.charts (sort j))) :
    (S.outer.slotColumn sort j (sort j)).submatrix id (fun _ : Unit => x) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (frameCableWord fun i => outerCodeWord D period (sort i)))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (frameCableWord fun i => outerCodeWord D period (sort i))) (emptyChart q)
      (frameCableChart (fun i => outerCodeWord D period (sort i)) (fun i => outerCodeChart S.charts (sort i))) := by
  have emb := palette_slotEmbedding (W := fun i => outerCodeWord D period (sort i))
    (χ := fun i => outerCodeChart S.charts (sort i)) (fun i => outerCode_wire xfer S.charts (sort i))
    (fun i => outerCode_unit xfer S.charts roots (sort i)) j
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert outerCodeChart_iso S.charts (sort j); rfl) point emb
  have e : slotEmbedding (C := fun i => S.outer.X (sort i)) j *
      (Matrix.of fun (y : S.outer.X (sort j)) (_ : Unit) => if y = x then (1 : ℂ) else 0) =
      (S.outer.slotColumn sort j (sort j)).submatrix id (fun _ : Unit => x) := by
    rw [S.outer.slotColumn_self sort j]
    ext t u
    simp [slotEmbedding, Matrix.mul_apply]
  rw [← e]
  exact h

variable {A B : Type} (cb : A → ChargedBase S) (fb : B → FineBase S)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : Fine.CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (passL : ∀ x, Fine.CPass O.res V (baseCar cb fb x))

include xfer roots in
/-- **The positions are actual** (Section 15, Theorems 15.11 and 13.16 and Lemma 13.19): the position of a point with
point flips at a slot of its sort, as an endomorphism of the empty word in the base letters, is actual, when the point
state of the point is a member at the class chart of its code. -/
theorem baseAct_unitPos (finite : C.HasFiniteRawType) {s : Bool} {x : S.outer.X s}
    (flips : S.outer.PointFlips s x) (i : Fin (O.n + 2)) (hi : O.sort i = s)
    (point : (Matrix.of fun (y : S.outer.X s) (_ : Unit) => if y = x then (1 : ℂ) else 0) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (outerCodeWord D period s))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (outerCodeWord D period s)) (emptyChart q) (outerCodeChart S.charts s)) :
    (InducedCategory.homMk (O.unitPos hV flips i) :
        @Quiver.Hom (Chains.ReadWords.Words (Fine.letterRead O.res hV hp (baseCar cb fb)
          (Fine.passesCarrier_word O.res hV hp _ passL))) _ .empty .empty) ∈
      (baseAct cb fb xfer C positive conj keep roots O.res hV hp passL finite).actual := by
  subst hi
  have hw := outerSlotPoint_mem S xfer roots O.sort i x point
  have mem := frameLeft_mem_bank (baseFrameData cb fb xfer C positive conj keep roots) O.sort
    (outerFrame_mul S xfer roots O.sort) hw
  have central := O.position_central flips i
  rw [Fine.compSlotImage_literal] at central
  have hcz : ((O.cornerPos hV x i : Fine.cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) =
      Vᴴ * frobeniusLeftAction (S.outer.compMulOf O.sort O.res.ι)
        (O.res.ιᴴ * (S.outer.slotColumn O.sort i (O.sort i)).submatrix id (fun _ : Unit => x)) * V := by
    change Fine.cornerHom hV (O.position x i) = _
    rw [Fine.cornerHom_apply]
    change Vᴴ * frobeniusLeftAction O.mul (S.outer.compSlotImage O.sort O.res ⟨O.sort i, x⟩ i) * V = _
    rw [Fine.compSlotImage_literal]
  exact Fine.frameAct_centralUnit O.res hV hp (baseCar cb fb) _ _ _ mem central _ _ hcz

end Positions


section Joint

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (cR1 cRv : ChargedBase S) (fR : FineBase S)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : Fine.CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : Fine.CPass O.res V M.DL) (pAR : Fine.CPass O.res V M.AR) (pL1 : Fine.CPass O.res V M.L1)
  (pLv : Fine.CPass O.res V M.Lv) (pAL : Fine.CPass O.res V M.AL) (pR1 : Fine.CPass O.res V cR1.car)
  (pRv : Fine.CPass O.res V cRv.car) (pDR : Fine.CPass O.res V fR.car) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The right positions `z^R_r` are actual** in the base letters of the two shores (Section 15 and Theorem 15.11). -/
theorem jointAct_rightPosS (j : Fin (M.outerFamily.slotCount O.sort true)) :
    (InducedCategory.homMk (M.rightPosS O hV j) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR))
          _ .empty .empty) ∈
      (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite).actual :=
  baseAct_unitPos S xfer C positive conj keep roots (shoreCharged M cR1 cRv) (shoreFine M xfer fR) O hV hp
    (jointPass M xfer cR1 cRv fR O pDL pAR pL1 pLv pAL pR1 pRv pDR) finite M.flipsR _
    (S.outer.sort_slotAt (sort := O.sort) true j) (outerCode_pointRight xfer S.charts C finite roots)

/-- **The left positions `z^L_l` are actual** in the base letters of the two shores (Section 15 and Theorem 15.11). -/
theorem jointAct_leftPosS (l : Fin (M.outerFamily.slotCount O.sort false)) :
    (InducedCategory.homMk (M.leftPosS O hV l) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR))
          _ .empty .empty) ∈
      (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite).actual :=
  baseAct_unitPos S xfer C positive conj keep roots (shoreCharged M cR1 cRv) (shoreFine M xfer fR) O hV hp
    (jointPass M xfer cR1 cRv fR O pDL pAR pL1 pLv pAL pR1 pRv pDR) finite M.flipsL _
    (S.outer.sort_slotAt (sort := O.sort) false l) (outerCode_pointLeft xfer S.charts C finite roots)

/-- **The right position at a right slot is actual** in the base letters of the two shores (Section 15 and Lemma 15.16:
the cut of the wire). -/
theorem jointAct_posUnit (i : Fin (O.n + 2)) (hi : O.sort i = true) :
    (InducedCategory.homMk (M.posUnit O hV i) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR))
          _ .empty .empty) ∈
      (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite).actual :=
  baseAct_unitPos S xfer C positive conj keep roots (shoreCharged M cR1 cRv) (shoreFine M xfer fR) O hV hp
    (jointPass M xfer cR1 cRv fR O pDL pAR pL1 pLv pAL pR1 pRv pDR) finite M.flipsR i hi
    (outerCode_pointRight xfer S.charts C finite roots)

end Joint

end SymPlGH.Evaluation.Odd.Record
