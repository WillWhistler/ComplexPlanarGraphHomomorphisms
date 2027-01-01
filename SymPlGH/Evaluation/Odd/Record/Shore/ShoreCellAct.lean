module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMirrorInputs
public import SymPlGH.Evaluation.Odd.Fine.FrameRightUnits

/-!
# The opened words over the members opened by the slots before the last pair (Section 15)

Section 15 (an opened map is actual when it is a composite of openings of actual maps of the
palette that are natural for the passages of the reference; the point projections `z_c = z^L_l z^R_r`),
Lemma 15.16 (in its proof, the realisation `F_B(U X)` of a lift at a pair of slots; the argument also works for one
slot of each sort kept last together).

At a joint old opening whose last two slots carry the two outer codes, the actual class of the opened words in the
base letters over the members opened by the slots before the last two (`cellOpenedAct`) has the base memberships of
the joint opening (`jointBase_cellOpenedAct`): the opening `1 ⊗ g` of a natural member is opened by every slot, and a
nonzero scalar of the field keeps a member opened. The positions of the copied points at the last two slots are actual
there (`cellOpenedAct_unitPos`; the left shore at the last slot, `cellOpenedAct_posUnit`, and the mirror shore at the
slot before it, `cellOpenedAct_posUnitL`): the central element of a copied point at a slot is the compression of the
right multiplication by its literal slot column (`frameRight_mem_bank`), and at the last two slots that column is
placed there, so the right multiplication is opened by the slots before them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

section FrameRight

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (Dd : Fine.PaletteFrameData Pal F Y) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- **The right multiplication of the frame by a member frame state is a member** beside the empty word (Theorem 13.16:
slot products and states on the full frame are actual). -/
theorem frameRight_mem_bank
    (mul : F.frameMul sort ∈ Pal.currentCodeMapBank (Fin.append (Dd.frameShores sort) (Dd.frameShores sort))
      (Dd.frameShores sort) (Fin.append (Dd.frameCurrents sort) (Dd.frameCurrents sort)) (Dd.frameCurrents sort)
      (orderedProductChart (Dd.frameChart sort) (Dd.frameChart sort)) (Dd.frameChart sort))
    {w : Matrix (F.Tup sort) Unit ℂ}
    (hw : w ∈ Pal.currentCodeMapBank (shores (.empty : Word (Letter Pal))) (Dd.frameShores sort)
      (currents (.empty : Word (Letter Pal))) (Dd.frameCurrents sort) (emptyChart q) (Dd.frameChart sort)) :
    (frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∈ Dd.bank sort .empty .empty := by
  have h1 := Pal.currentCodeMapBank_parallel (Dd.frame_wire sort) hw
  have h2 := Pal.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (Dd.frame_iso sort) (Dd.frame_iso sort)) h1 mul
  have h3 := bank_emptyInputRight_drop (shores (.empty : Word (Letter Pal))) (currents (.empty : Word (Letter Pal))) h2
  have e : (F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ w)).submatrix id
      (Equiv.prodPUnit (F.Tup sort)).symm = frobeniusRightAction (F.frameMul sort) w := rfl
  rw [e] at h3
  exact Pal.currentCodeMapBank_parallel h3 (Dd.pal_wire .empty)

end FrameRight

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The actual class of the opened words over the members opened by the slots before the last
two** (for Lemma 15.17): at the joint old opening, the compressions of the members of the bank of
the outer codes with the letters of
the form `F_B(f)`. -/
abbrev cellOpenedAct (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :=
  Fine.pairOpenedAct O.res hV hp
    (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)))
    (Fine.passesCarrier_word O.res hV hp _
      (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR))
    (baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C
      positive conj keep roots finite O.sort)

/-- **The actual class over the opened members has the base memberships** (for Lemma 15.17): the opening of a
natural member is opened by every slot, and a nonzero scalar of the field keeps a member opened. -/
theorem jointBase_cellOpenedAct :
    JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
    where
  wordHom hg mem := Fine.frameAct_wordHom O.res hV hp _ _
    (baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C
      positive conj keep roots finite O.sort).pairOpened hg
    ⟨(jointFrameData M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) positive conj keep roots).bank_opening
      O.sort mem, _, Fine.pairOpened_one_kron _ O.sort⟩
  smul ht := fun hf => frameAct_smul_mem O.res hV hp _ _
    (baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C
      positive conj keep roots finite O.sort).pairOpened
    (fun hM => ⟨currentCodeMapBank_read_smul ht hM.1, _, hM.2.choose_spec.smul _⟩) hf

/-- **The positions of the copied points at the last two slots are actual over the opened members** (Section 15 and
Lemma 15.16): the central unit of a point with point flips at one of the last two slots, when its point state is a
member at the class chart of its code. -/
theorem cellOpenedAct_unitPos {s : Bool} {x : S.outer.X s} (flips : S.outer.PointFlips s x)
    (i : Fin (O.n + 2)) (hi : O.sort i = s) (hcell : i = Fin.last (O.n + 1) ∨ i = Fin.castSucc (Fin.last O.n))
    (point : (Matrix.of fun (y : S.outer.X s) (_ : Unit) => if y = x then (1 : ℂ) else 0) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (outerCodeWord D period s))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (outerCodeWord D period s)) (emptyChart q) (outerCodeChart S.charts s)) :
    (InducedCategory.homMk (O.unitPos hV flips i) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual := by
  subst hi
  have hw := outerSlotPoint_mem S xfer roots O.sort i x point
  have mem := frameRight_mem_bank
    (baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
      conj keep roots) O.sort (outerFrame_mul S xfer roots O.sort) hw
  have central := O.position_central flips i
  rw [Fine.compSlotImage_literal] at central
  have hLR := O.res.compSlotImage_central (S.outer.card_pt_of_full O.sort O.full) flips i
  rw [Fine.compSlotImage_literal] at hLR
  have hcz : ((O.cornerPos hV x i : Fine.cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) =
      Vᴴ * frobeniusLeftAction (S.outer.compMulOf O.sort O.res.ι)
        (O.res.ιᴴ * (S.outer.slotColumn O.sort i (O.sort i)).submatrix id (fun _ : Unit => x)) * V := by
    change Fine.cornerHom hV (O.position x i) = _
    rw [Fine.cornerHom_apply]
    change Vᴴ * frobeniusLeftAction O.mul (S.outer.compSlotImage O.sort O.res ⟨O.sort i, x⟩ i) * V = _
    rw [Fine.compSlotImage_literal]
  have hopen : ∃ f, PairOpened O.sort (frobeniusRightAction (S.outer.frameMul O.sort)
      ((S.outer.slotColumn O.sort i (O.sort i)).submatrix id (fun _ : Unit => x)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) f := by
    rcases hcell with rfl | rfl
    · rw [slotColumn_last_eq_placeLast]
      exact ⟨_, pairOpened_frameRight O.sort _⟩
    · rw [slotColumn_castSucc_eq_placeLast]
      exact ⟨_, pairOpened_frameRight O.sort _⟩
  exact Fine.pairOpenedAct_centralUnit O.res hV hp _ _ _ _ mem hopen central hLR _ _ hcz

/-- **The position of the left shore at the last slot is actual over the opened members.** -/
theorem cellOpenedAct_posUnit (hlast : O.sort (Fin.last (O.n + 1)) = true) :
    (InducedCategory.homMk (M.leftSide.posUnit O hV (Fin.last (O.n + 1))) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual :=
  cellOpenedAct_unitPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots M.flipsR _ hlast
    (Or.inl rfl) (outerCode_pointRight xfer S.charts C finite roots)

/-- **The position of the mirror shore at the slot before the last is actual over the opened members.** -/
theorem cellOpenedAct_posUnitL (hcs : O.sort (Fin.castSucc (Fin.last O.n)) = false) :
    (InducedCategory.homMk (M.rightSide.posUnit O hV (Fin.castSucc (Fin.last O.n))) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual :=
  cellOpenedAct_unitPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots M.flipsL _ hcs
    (Or.inr rfl) (outerCode_pointLeft xfer S.charts C finite roots)

end SymPlGH.Evaluation.Odd.Record
