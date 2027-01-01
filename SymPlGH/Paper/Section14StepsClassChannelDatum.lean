module

public import SymPlGH.Paper.Section14StepsClassChannelAt
public import SymPlGH.Paper.Section14StepsSquareClassLeft
public import SymPlGH.Paper.Section14StepsSquareClassRight

/-!
# The passage of the square classes through a displacement wire of the left side, at the datum
(Lemma 14.24 (C), Step C (i))

The wire `𝔻` of the square classes and the left colour wire are self-dual with real charts
(`classWire_dualWord`, `classWire_dualChart`, `controlWire_chart_mapStar`). For `c ∈ 𝒱` and a displacement wire
`𝕄 = W 𝒜` of the left side read off a channel whose map is that of `W E_g`, the maps
`ĉ_{J'J}(Z) = ∑_{J''} c_{J''J} Z c_{J''J'}` carry `𝕄` into itself, and the compression of `ĉ` to `𝕄` is a
realisable passage of `𝔻_c` through `𝕄` whose entries are orthogonal projections with sum `1` in every row and
column (`classPassage_through_displacementWire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsClassChannelDatum

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsSquareClassWire SymPlGH.Paper.StepsClassChannel
  SymPlGH.Paper.StepsClassChannelAt SymPlGH.Paper.StepsChannelWire
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {period : ℕ}
  (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
  (rightDivides : D.residuePalette.rightOrder ∣ period) (positive : 0 < q)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (Q : SquareClasses (blockMatrix D) Cl)

theorem classWire_dualWord :
    (classWire D wide leftDivides rightDivides positive torsion had Q).dualWord =
      (classWire D wide leftDivides rightDivides positive torsion had Q).word := by
  funext i; fin_cases i; rfl

theorem classWire_dualChart :
    (classWire D wide leftDivides rightDivides positive torsion had Q).dualChart =
      (classWire D wide leftDivides rightDivides positive torsion had Q).chart :=
  reverseDualProbeChart_oneSite _ fun p i => by
    simp only [classWire_chart, Matrix.mul_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · simp only [physicalPinChart, Matrix.of_apply]
      split_ifs <;> simp
    · simp only [SquareClasses.eD, Matrix.of_apply]
      split_ifs
      · rw [star_inv₀, st_real]
      · simp

theorem controlWire_chart_mapStar {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (controlWire D c).chart.map star = (controlWire D c).chart := by
  ext p i
  have h := congrFun (congrFun (controlWire_dualChart D c) p) i
  change star ((controlWire D c).chart (p ∘ Fin.rev) i) = _ at h
  have e : p ∘ Fin.rev = p := by funext k; fin_cases k; rfl
  rw [e] at h
  exact h

/-- The entries of `c ∈ 𝒱` carry `𝟙` across: `c_{J'J} 𝟙 = [J' = J] 𝟙`. -/
theorem classPassage_ones {V : FramedWire D Cl} {W : FramedWire D (Fin q)} {c : Matrix (Fin q × Cl) (Cl × Fin q) ℂ}
    (hc : IsClassPassage D V W c) (J' J : Cl) :
    passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : Fin q → ℂ) := by
  funext a
  have h := congrFun (hc.unitColours J) (a, J')
  simp only [mulVec, dotProduct, Fintype.sum_prod_type] at h
  rw [Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)] at h
  simp only [ite_true, mul_one] at h
  show ∑ b, c (a, J') (J, b) * 1 = (if J' = J then (fun _ => (1 : ℂ)) else (0 : Fin q → ℂ)) a
  simp only [mul_one]
  rw [h]
  split_ifs <;> rfl

variable {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}

include wide positive in
/-- **Step C (i)** (Lemma 14.24 (C)) at the datum: for a passage `c` of `𝔻` through a colour wire between
label wires (for the left colour, `c ∈ 𝒱`) and a displacement wire `𝕄 = W 𝒜` of that side read off a channel whose map is that of `W E_g`, every `ĉ_{J'J}` carries `𝕄` into itself, and the
compression of `ĉ` to `𝕄` is a realisable passage of `𝔻_c` through `𝕄` whose entries are orthogonal projections
with sum `1` in every row and column. -/
theorem classPassage_through_displacementWire
    [Nonempty (Fin q)] {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (lc : CheckerboardEncoderControl D.residuePalette side colour emb)
    {c : Matrix (Fin q × Cl) (Cl × Fin q) ℂ}
    (hc : IsClassPassage D (classWire D wide leftDivides rightDivides positive torsion had Q) (controlWire D lc) c)
    (finite : FiniteAt D (controlWire D lc).matricesWord) (hA : IsSideAlgebra D (controlWire D lc) A)
    (M : DisplacementWire A) (proj : RealisableOnMatrices (controlWire D lc) (StepsDisplacementFrame.dispProj M))
    {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix (Fin q) (Fin q) ℂ}
    (hG : IsChannel D (controlWire D lc) G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X) :
    (∀ z x g, chat (passageBlock c) z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) ∧
      RealisablePassage (classWire D wide leftDivides rightDivides positive torsion had Q)
        (StepsDisplacementFrame.dispFrame (controlWire D lc) M proj)
        (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) ∧
      CheckerboardBlockProjections
        (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) := by
  have : Nonempty Cl := ⟨Q.clR ⟨0, positive⟩⟩
  exact passage_through_displacementWire period (by omega) torsion (controlWire_dualWord D lc)
    (controlWire_dualChart D lc) (controlWire_chart_mapStar D lc)
    (classWire_dualWord D wide leftDivides rightDivides positive torsion had Q)
    (classWire_dualChart D wide leftDivides rightDivides positive torsion had Q) hc.realisable hc.copyLabels
    (classPassage_ones D hc) finite hA M proj hG hk

include wide leftDivides rightDivides torsion had in
/-- **Step C (ii)** (Lemma 14.24 (C)): for a displacement wire `𝕄` of the right side, the induced passage
of the entries of the passage `c'` of `𝔻` through the right colour wire (the inverse of `R^𝔻`, Lemma 14.25(iii);
it does not depend on `c ∈ 𝒱`) carries `𝕄` into itself, and its compression is a realisable passage of `𝔻`
through `𝕄` whose entries are orthogonal projections with sum `1` in every row and column. -/
theorem classPassage_through_rightDisplacementWire [Nonempty (Fin q)]
    (lctrl : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rctrl : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (chordC : ChordCols (blockMatrix D) Q.clL)
    (finiteW : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (squareWire D positive lctrl Q).matrices.word
        (squareWire D positive lctrl Q).matrices.word)).Finite)
    (finite : FiniteAt D (controlWire D rctrl).matricesWord) (hA : IsSideAlgebra D (controlWire D rctrl) A)
    (M : DisplacementWire A) (proj : RealisableOnMatrices (controlWire D rctrl) (StepsDisplacementFrame.dispProj M))
    {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix (Fin q) (Fin q) ℂ}
    (hG : IsChannel D (controlWire D rctrl) G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X) :
    (∀ z x g, chat (passageBlock (RDmat D Q)ᴴ) z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) ∧
      RealisablePassage (classWire D wide leftDivides rightDivides positive torsion had Q)
        (StepsDisplacementFrame.dispFrame (controlWire D rctrl) M proj)
        (dispCompress (inducedPass (passageBlock (RDmat D Q)ᴴ)) (StepsDisplacementFrame.dispBasis M)) ∧
      CheckerboardBlockProjections
        (dispCompress (inducedPass (passageBlock (RDmat D Q)ᴴ)) (StepsDisplacementFrame.dispBasis M)) :=
  classPassage_through_displacementWire D wide leftDivides rightDivides positive torsion had Q rctrl
    (labelWire_right D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordC finiteW).2.2.2.2.2.2
    finite hA M proj hG hk

end SymPlGH.Paper.StepsClassChannelDatum
