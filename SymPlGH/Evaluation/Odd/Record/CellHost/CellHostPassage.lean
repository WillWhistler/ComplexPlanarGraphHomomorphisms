module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCentre
public import SymPlGH.Evaluation.Odd.Structure.BlockMoves
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage laws of the uncut host of the cell through every word (Section 15)

Section 15 (each strand passes its unit and its product through every letter, and the braid
identity), Section 15 (the structural maps are natural for the passages through `W` and `Wᵛ`),
Lemma 15.17 (the unitary passage of the vacuum through a carrier, natural for the unit and the
product and braided with the self-passage).

The twisted host of the two vacua of the lifts passes its product and its unit through every word over the alphabet
(`liftVacuaNative_mulFlip_word`, `liftVacuaNative_unitFlip_word`: from the letters by the cable of the passages over
tensor products, and literally through the unit). With the components of the identity, its passage through every word
satisfies the passage laws of its range vacuum at the projection `1` (`LiftCentres.wholeRange_passageLaws`):
supported, unitary on both sides, natural for the product and the unit, and carrying the self-passage. At the cell of
the last pair of slots: `cellHost_passageLaws`, in particular at the wire letters `W` and `Wᵛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section Words

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The twisted host of the vacua passes its product through every word** (Section 15): through the letters
(`liftVacuaNative_mulFlip`), over tensor products by the cable of the passages, and through the unit. -/
theorem liftVacuaNative_mulFlip_word : ∀ T : AWords (lobj X),
    (liftVacuaNative real ru X hru fix hut law V symm).hostDetector.MulFlip
      (liftVacuaNative real ru X hru fix hut law V symm).host.mul T
  | .of l => liftVacuaNative_mulFlip real ru X hru fix hut law V symm l
  | .unit => DetectorPassage.mulFlip_unit _ _
  | .tensor A B => DetectorPassage.MulFlip.tensor (liftVacuaNative_mulFlip_word A) (liftVacuaNative_mulFlip_word B)

/-- **The twisted host of the vacua passes its unit literally through every word** (Section 15). -/
theorem liftVacuaNative_unitFlip_word : ∀ T : AWords (lobj X),
    (liftVacuaNative real ru X hru fix hut law V symm).hostDetector.UnitFlip
      (liftVacuaNative real ru X hru fix hut law V symm).host.unit T
  | .of l => liftVacuaNative_unitFlip real ru X hru fix hut law V symm l
  | .unit => DetectorPassage.unitFlip_unit _ _
  | .tensor A B =>
    DetectorPassage.UnitFlip.tensor (liftVacuaNative_unitFlip_word A) (liftVacuaNative_unitFlip_word B)

end Words

namespace LiftCentres

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  {real : ∀ b, ProbeRealization D (S b)} {ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C}
  {side : Bool → Pk} {X : ∀ x, TotalZeroLift (S (side x))}
  {hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _}
  {fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n}
  {hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl)}
  {law : ∀ x, AnchorLaw (X x).wordPassage} {V : ∀ x, LiftVacuum X x} {symm : LiftSymm real X}
  (L : LiftCentres real ru X hru fix hut law V symm (𝟙 _))

/-- **The passage of the whole host through every word satisfies the passage laws of its range
vacuum** (Lemma 15.17): at
the projection `1` it is supported and unitary on both sides (a detector passage), natural for the product and the
unit (the product and unit flips through the word), and it carries the self-passage
(`BraidedStrands.hostCable_flips`). -/
theorem wholeRange_passageLaws (T : AWords (lobj X)) :
    L.wholeRange.PassageLaws ((liftVacuaNative real ru X hru fix hut law V symm).hostDetector.pass T) where
  supp := by
    change (𝟙 _ ▷ T) ≫ _ ≫ (T ◁ 𝟙 _) = _
    rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact Category.comp_id _
  unitary := by
    change _ = 𝟙 _ ▷ T
    rw [id_whiskerRight]
    exact (liftVacuaNative real ru X hru fix hut law V symm).hostDetector.unitary' T
  unitary' := by
    change _ = T ◁ 𝟙 _
    rw [MonoidalCategory.whiskerLeft_id]
    exact (liftVacuaNative real ru X hru fix hut law V symm).hostDetector.unitary T
  mul := by
    have h := liftVacuaNative_mulFlip_word real ru X hru fix hut law V symm T
    unfold DetectorPassage.MulFlip DetectorPassage.cablePass at h
    simp only [Category.assoc] at h
    exact h
  unit := by
    have h := liftVacuaNative_unitFlip_word real ru X hru fix hut law V symm T
    unfold DetectorPassage.UnitFlip at h
    change ((liftVacuaNative real ru X hru fix hut law V symm).host.unit ▷ T) ≫ _ =
      (λ_ T).hom ≫ (ρ_ T).inv ≫ (T ◁ (liftVacuaNative real ru X hru fix hut law V symm).host.unit)
    rw [← h, Iso.hom_inv_id_assoc]
  braid := by
    have h := (liftVacuaNative real ru X hru fix hut law V symm).hostCable_flips T
    unfold DetectorPassage.Flips at h
    exact h

end LiftCentres

end SymPlGH.Evaluation.Odd.Detectors.Alpha

/-! ### At the cell of the last pair of slots -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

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
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

open scoped Notation.ExtC RNatCell.Notation.Corec RNatCell.Notation.EDagC Notation.Lifts_cellJ Notation.UReal_cellJ Notation.Fix_cellJ
  Notation.Hut_cellJ Notation.Vac RNatCell.Notation.LObj RNatCell.Notation.AW Notation.Strand_2 RNatCell.Notation.BraidedN
  RNatCell.Notation.HostN RNatCell.Notation.HostR

/-- **The passage of the uncut host of the cell through every word satisfies the passage laws of its range vacuum**
(Lemma 15.17), in particular through the wire letters `W` (`.inl false`) and `Wᵛ` (`.inl true`). -/
theorem cellHost_passageLaws (T : Detectors.Alpha.AWords (LObj)) :
    (HostR).PassageLaws ((BraidedN).hostDetector.pass T) :=
  (cellHostCentresOne M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    vacLaw symm).wholeRange_passageLaws T

end SymPlGH.Evaluation.Odd.Record
