module

public import SymPlGH.Evaluation.Odd.Record.FineCutDiagComm
public import SymPlGH.Evaluation.Odd.Record.FineCutLaws
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJFine
public import SymPlGH.Evaluation.Odd.Record.FineCutJBraid
public import SymPlGH.Decision.Spaces.Pair.RangeDetector

/-!
# The braided commutative diagonal ideal with the compressed cable (Lemma 15.17)

Lemma 15.17 (the grade projections, the Z controls and the crossed-commutant projections
are kept by the crossings), Lemma 15.17 (the diagonal components are even commutative ideals).

With `c3ᵀ = (P_0 ▷ C) c3 (C ◁ P_0)` the cable of a pair through a host letter compressed to the total-zero range and
`χᵀ` the passage of a pair through a pair cabled from it (on the carriers `FineCut.cJCross`):

* `CutVacuumCentre.jUncutRange_pairCross`: the range `J′` keeps the passage of a pair through a pair;
* `CutVacuumCentre.jUncutRange_pairCrossT`: on `J′` the compressed passage is the passage;
* `FineCut.cJRange_cJCross_jDiagMul`: **the braided commutativity of the diagonal ideal on the carriers, with the
  compressed cable in both the passage and the product**, the form read at the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric

universe u v

section Strand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- The cable of a pair through a host letter, compressed to the total-zero range. -/
abbrev hostCable3T : (K.hostObj ⊗ K.hostObj) ⊗ K.hostObj ⟶ K.hostObj ⊗ (K.hostObj ⊗ K.hostObj) :=
  (K.totalZero ▷ K.hostObj) ≫ Cr.hostCable3 ≫ (K.hostObj ◁ K.totalZero)

/-- **The passage of a pair through a pair cabled from the compressed cable.** -/
abbrev pairCrossT : (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) ⟶
    (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) :=
  (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ (Cr.hostCable3T ▷ K.hostObj) ≫
    (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable3T) ≫
    (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv

/-- The product before scaling with the compressed cable. -/
abbrev pairMulRawT : (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) ⟶ K.hostObj ⊗ K.hostObj :=
  (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ (Cr.hostCable3T ▷ K.hostObj) ≫
    (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫ (K.hostObj ◁ (α_ K.hostObj K.hostObj K.hostObj).hom) ≫
    (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫ (K.hostMul ⊗ₘ K.hostMul)

end CutCrossingsCore

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossings K} (W : CutVacuumCentre Cr.toCutCrossingsCore)

/-- **The range `J′` passes a host letter in the passing slot of the pair.** -/
theorem jUncutRange_flips (hP : Cr.PairsPass) :
    DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
      (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) W.jUncutRange K.hostObj :=
  DetectorPassage.Flips.comp (DetectorPassage.Flips.cable W.loopProjH_flips W.loopProjH_flips)
    (Cr.totalZero_flips hP K.hostObj)

/-- The range `J′` is natural for the pair detector. -/
theorem jUncutRange_natural :
    (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).Natural W.jUncutRange := by
  have hΛ : Cr.hostDetector.Natural W.whole.loopProjH := Cr.hostDetector_natural fun p => W.loopProjH_natural p
  have hz : (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).Natural K.totalZero := by
    unfold CutStrands.totalZero
    refine DetectorPassage.natural_sum _ fun g _ => ?_
    exact DetectorPassage.cable_natural
      (DetectorPassage.natural_tensorHom (Cr.hostDetector_natural fun p => Cr.strand_natural_hostProj p g)
        (Cr.hostDetector_natural fun p => Cr.strand_natural_hostProj p (-g)))
      (DetectorPassage.natural_tensorHom (Cr.hostDetector_natural fun p => Cr.strand_natural_hostProj p g)
        (Cr.hostDetector_natural fun p => Cr.strand_natural_hostProj p (-g)))
  exact DetectorPassage.natural_comp (DetectorPassage.cable_natural (DetectorPassage.natural_tensorHom hΛ hΛ)
    (DetectorPassage.natural_tensorHom hΛ hΛ)) hz

/-- **The range `J′` on both pairs is kept by the passage of a pair through a pair.** -/
theorem jUncutRange_pairCross (hP : Cr.PairsPass) :
    (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairCross = Cr.pairCross ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) := by
  have hX : DetectorPassage.EndoFlip (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) W.jUncutRange
      (K.hostObj ⊗ K.hostObj) :=
    DetectorPassage.EndoFlip.tensor (W.jUncutRange_flips hP) (W.jUncutRange_flips hP)
  exact tensor_pass_of_sides' _ _ _ hX W.jUncutRange_natural

/-- On the range `J′` of the passing pair the compressed cable is the cable. -/
theorem jUncutRange_cable3T (hP : Cr.PairsPass) :
    (W.jUncutRange ▷ K.hostObj) ≫ Cr.hostCable3T = (W.jUncutRange ▷ K.hostObj) ≫ Cr.hostCable3 := by
  have hz : W.jUncutRange ≫ K.totalZero = W.jUncutRange := by
    unfold jUncutRange
    rw [Category.assoc, K.totalZero_idem]
  have hc := W.jUncutRange_cable3 hP
  unfold CutCrossingsCore.hostCable3T
  rw [← comp_whiskerRight_assoc, hz, ← Category.assoc, hc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hz]

/-- A cable of a pair through two letters, on `J′`, depends only on the cable on `J′`. -/
theorem jUncutRange_cable_eq (hP : Cr.PairsPass)
    (K3 : (K.hostObj ⊗ K.hostObj) ⊗ K.hostObj ⟶ K.hostObj ⊗ (K.hostObj ⊗ K.hostObj))
    (hK : (W.jUncutRange ▷ K.hostObj) ≫ K3 = (W.jUncutRange ▷ K.hostObj) ≫ Cr.hostCable3) :
    (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ (K3 ▷ K.hostObj) ≫
      (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫ (K.hostObj ◁ K3) ≫
      (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv =
    ((K.hostObj ⊗ K.hostObj) ◁ W.jUncutRange) ≫ (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫
      (Cr.hostCable3 ▷ K.hostObj) ≫ (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫
      (K.hostObj ◁ (Cr.hostCable3 ≫ (K.hostObj ◁ W.jUncutRange))) ≫
      (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv := by
  have hc := W.jUncutRange_cable3 hP
  rw [MonoidalCategory.tensorHom_def', Category.assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, hK, hc, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hK, hc]

/-- **On `J′` the compressed passage of a pair through a pair is the passage.** -/
theorem jUncutRange_pairCrossT (hP : Cr.PairsPass) :
    (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairCrossT = (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairCross := by
  have e : Cr.pairCross = (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ (Cr.hostCable3 ▷ K.hostObj) ≫
      (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫ (K.hostObj ◁ Cr.hostCable3) ≫
      (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv :=
    (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).tensor K.hostObj K.hostObj
  rw [e, W.jUncutRange_cable_eq hP _ rfl]
  exact W.jUncutRange_cable_eq hP _ (W.jUncutRange_cable3T hP)

/-- **The product with the diagonal on the left, with the compressed cable, is the insertion of the diagonal.** -/
theorem jDiag_pairMulRawT (hP : Cr.PairsPass) :
    (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRawT = W.jDiagMul := by
  have hq : W.jDiag ≫ W.jUncutRange = W.jDiag := W.jDiag_range
  have hx : (W.jDiag ▷ K.hostObj) ≫ Cr.hostCable3T = (W.jDiag ▷ K.hostObj) ≫ Cr.hostCable3 := by
    rw [← hq, comp_whiskerRight, Category.assoc, Category.assoc, W.jUncutRange_cable3T hP]
  have e : (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫ (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫
      (Cr.hostCable3T ▷ K.hostObj) = (W.jDiag ▷ (K.hostObj ⊗ K.hostObj)) ≫
      (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ (Cr.hostCable3 ▷ K.hostObj) := by
    rw [associator_inv_naturality_left_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      ← comp_whiskerRight, hx]
  have h := W.jDiag_pairMulRaw
  unfold CutCrossingsCore.pairMulRaw at h
  unfold CutCrossingsCore.pairMulRawT
  rw [reassoc_of% e]
  exact h

end CutVacuumCentre

end Strand

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- The crossing of the pairs with the compressed cable opens to the carrier map `cJCross`. -/
theorem opens_pairCrossT : c.Op c.crossings.pairCrossT c.cJCross := by
  unfold CutCrossingsCore.pairCrossT CutCrossingsCore.hostCable3T FineCut.cJCross FineCut.cPair3T
  have h3 := (c.opens_totalZero.whiskerRight _).comp (c.opens_hostCable3.comp (c.opens_totalZero.whiskerLeft _))
  have hh := (Opens.associator_inv _ _ _).comp ((h3.whiskerRight _).comp
    ((Opens.associator _ _ _).comp ((h3.whiskerLeft _).comp (Opens.associator_inv _ _ _))))
  exact hh

/-- `J′` on both pairs is kept by the passage of a pair through a pair, on the carriers. -/
theorem cJRange_pairCross :
    (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairCross = c.cPairCross ≫ (c.cJRange ⊗ₘ c.cJRange) :=
  Opens.eq c.r_pos ((c.opens_jUncutRange.tensor c.opens_jUncutRange).comp c.opens_pairCross)
    (c.opens_pairCross.comp (c.opens_jUncutRange.tensor c.opens_jUncutRange))
    (c.vacuum.jUncutRange_pairCross c.pairsPass)

/-- On `J′` the compressed passage is the passage, on the carriers. -/
theorem cJRange_cJCross :
    (c.cJRange ⊗ₘ c.cJRange) ≫ c.cJCross = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairCross :=
  Opens.eq c.r_pos ((c.opens_jUncutRange.tensor c.opens_jUncutRange).comp c.opens_pairCrossT)
    ((c.opens_jUncutRange.tensor c.opens_jUncutRange).comp c.opens_pairCross)
    (c.vacuum.jUncutRange_pairCrossT c.pairsPass)


/-- The raw product of the pairs with the compressed cable opens to the carrier map `cPairMulRawT`. -/
theorem opens_pairMulRawT : c.Op c.crossings.pairMulRawT c.cPairMulRawT := by
  unfold CutCrossingsCore.pairMulRawT CutCrossingsCore.hostCable3T FineCut.cPairMulRawT
  have h3 := (c.opens_totalZero.whiskerRight _).comp (c.opens_hostCable3.comp (c.opens_totalZero.whiskerLeft _))
  have hh := (Opens.associator_inv _ _ _).comp ((h3.whiskerRight _).comp ((Opens.associator _ _ _).comp
    (((Opens.associator _ _ _).whiskerLeft _).comp ((Opens.associator_inv _ _ _).comp
      (c.opens_hostMul.tensor c.opens_hostMul)))))
  exact hh

/-- **The product with the diagonal on the left, with the compressed cable, is the insertion of the diagonal**, on
the carriers. -/
theorem cJDiag_pairMulRawT : (λ_ (c.cHost ⊗ c.cHost)).inv ≫ (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫ c.cPairMulRawT =
    c.cJDiagMul := by
  have h1 := (Opens.leftUnitor_inv (c.strands.hostObj ⊗ c.strands.hostObj)).comp
    ((c.opens_jDiag.whiskerRight (c.strands.hostObj ⊗ c.strands.hostObj)).comp c.opens_pairMulRawT)
  exact Opens.eq c.r_pos h1 c.opens_jDiagMul (c.vacuum.jDiag_pairMulRawT c.pairsPass)

/-- **The diagonal ideal is braided commutative on the carriers, with the compressed cable in the passage and in the
product** (Lemma 15.17). -/
theorem cJRange_cJCross_jDiagMul :
    (c.cJRange ⊗ₘ c.cJRange) ≫ c.cJCross ≫ c.cPairMulRawT ≫ c.cJDiagMul =
      (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJDiagMul := by
  have hRR : c.cJRange ≫ c.cJRange = c.cJRange :=
    Opens.eq c.r_pos (c.opens_jUncutRange.comp c.opens_jUncutRange) c.opens_jUncutRange c.vacuum.jUncutRange_idem
  have h2 : ∀ {Z} (f : _ ⟶ Z), (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairCross ≫ f =
      (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairCross ≫ (c.cJRange ⊗ₘ c.cJRange) ≫ f := fun f => by
    rw [← reassoc_of% c.cJRange_pairCross, ← Category.assoc (c.cJRange ⊗ₘ c.cJRange) (c.cJRange ⊗ₘ c.cJRange),
      tensorHom_comp_tensorHom, hRR]
  have e3 := c.cJRange_pairMulRawT
  calc (c.cJRange ⊗ₘ c.cJRange) ≫ c.cJCross ≫ c.cPairMulRawT ≫ c.cJDiagMul
      = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairCross ≫ c.cPairMulRawT ≫ c.cJDiagMul := by
        rw [reassoc_of% c.cJRange_cJCross]
    _ = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairCross ≫ (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJDiagMul :=
        h2 _
    _ = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairCross ≫ (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJDiagMul := by
        rw [reassoc_of% e3]
    _ = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairCross ≫ c.cPairMulRaw ≫ c.cJDiagMul := (h2 _).symm
    _ = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJDiagMul := c.cJRange_pairCross_jDiagMul
    _ = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJDiagMul := by rw [reassoc_of% e3]

end FineCut

end SymPlGH.Evaluation.Odd.Fine
