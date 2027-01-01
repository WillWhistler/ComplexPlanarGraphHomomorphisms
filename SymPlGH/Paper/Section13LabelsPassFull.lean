module

public import SymPlGH.Paper.Section13ConjugateClosedTransfer
public import SymPlGH.Paper.Section13LabelsPassAt
public import SymPlGH.Paper.Section13LabelsPassWord
public import SymPlGH.Paper.Section13PassageInverse
public import SymPlGH.Paper.Section13DiagonalFull
public import SymPlGH.Paper.Section13LabelsPassUniqueness
public import SymPlGH.Paper.Section13LabelsPassPrinted
public import SymPlGH.Paper.Section13LabelsEntriesPrinted
public import SymPlGH.Even.Direct.EntranceControl
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments
public import SymPlGH.Problem.NativeRight.NativeRightFineHostPayments
public import SymPlGH.Problem.Native.NativeCodeHostCup
public import SymPlGH.Problem.Placed.PlacedDoubleFineCycle
public import SymPlGH.Problem.Marked.MarkedBoundaryUnitPadding
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnComposition

/-!
# Corollary 13.8 and Lemma 13.13 for a weighted matrix of framed product tables

Corollary 13.8 (both parts) and Lemma 13.13, for the colour wire of a side and for a label wire `V`
(chart `J`) closed under conjugation, of the weighted matrix of framed product tables whose entries
are roots of unity of a common period, with finitely many lines at four legs of the wire, and a
realisable passage `h = W.operator` of the wire through a wire `X`. All hypotheses are taken for the
given weighted matrix, with its scalars in the given number field. The scalars of the realisable
maps that the conclusions provide (the least realisable expectation, the passage of the label wire,
the unitaries of the uniqueness clause) are read in a number field `L` that contains the given one
and is closed under complex conjugation, for the same gadgets (`ResiduePalette.coefficientExtend`):
every such map is a nonzero complex multiple of the value of a gadget of the given weighted matrix
(`exists_of_mem_currentCodeMapBank_coefficientExtend`), as realisability asks in the paper.

The label wire of `V` is a label wire by the paragraph after Theorem 13.6
(`ResiduePalette.labelWireOfWire_structure`). The colour wire of a side is a label wire closed under
conjugation (Section 13.3): its identity is the equality path of the Hadamard matrix (Lemma 6.4),
its copying tensor and vector `1` are realisable (`colourWire_labelData`).

* `corollary_13_8_labelWire_full`, `corollary_13_8_colourWire_full`, `corollary_13_8_everyField_full`;
* `labelWire_labelsEntries_labelWire_full`, `labelWire_labelsEntries_colourWire_full`,
  `labelWire_labelsEntries_everyField_full`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Structural
  SymPlGH.Paper.LabelWireLabels SymPlGH.Paper.LabelWirePasses SymPlGH.TwoSorted.LabelWireRigidity
  SymPlGH.Paper.LabelsPassMatrices SymPlGH.Paper.LabelsEntries
open SymPlGH.ChannelProjection (entries)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

section ColourData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool} {I : Type} [Fintype I]
  [DecidableEq I] {colour : I ↪ Fin l ⊕ Fin r}

local notation "site" => (fun _ : Fin 1 => side)
local notation "word" => neutralChannelWord side
local notation "CJ" => physicalPinChart (singleHostNumbering colour)

/-- **The colour wire of a side is a label wire closed under conjugation** (Section 13.3): for the
encoder control of a side, its identity, its copying tensor and its vector `1` (the value of a single
terminal without edges) are realisable in the chart of the colours, and the complex conjugate of a
realisable map of its tensor square to itself is realisable (the conjugate of a gadget, Lemma 6.6;
the chart is real). -/
theorem colourWire_labelData [Nonempty I]
    (c : CheckerboardEncoderControl R side colour P.field.complexEmbedding)
    (typed : ∀ i, shoreSide (colour i) = side) :
    (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 CJ CJ ∧
      copyingTensor I ∈ R.currentCodeMapBank site word 0 0 CJ (orderedProductChart CJ CJ) ∧
      (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
        R.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart CJ ∧
      (∀ Y, Y ∈ R.currentCodeMapBank word word 0 0 (orderedProductChart CJ CJ) (orderedProductChart CJ CJ) →
        Y.map (starRingEnd ℂ) ∈
          R.currentCodeMapBank word word 0 0 (orderedProductChart CJ CJ) (orderedProductChart CJ CJ)) := by
  refine ⟨c.hostPacketCut.one_mem_bank, ?_, ?_, ?_⟩
  · have copyEq : copyingTensor I = coordinateCopy (C := I) := by
      ext p a
      simp [copyingTensor, coordinateCopy, Prod.ext_iff]
    let F := c.paidHostCopy
    have h : coordinateCopy (C := I) ∈ R.currentCodeMapBank site (Fin.append site site) 0
        (Fin.append 0 0) CJ (orderedProductChart CJ CJ) := by
      refine ⟨F.placed, F.scale, F.scale.ne_zero, ?_⟩
      rw [F.read]
      congr 1
      simp [NativePacketCut.multiplier, CheckerboardEncoderControl.hostPacketCut, NativePacketCut.tensor]
    rw [SymPlGH.Evaluation.Frames.append_zero_portCurrent R] at h
    rw [copyEq]
    exact h
  · let U : MarkedRectangularOperator R Fin.elim0 site 0 0 :=
      ⟨ResidueBoundaryGadget.unitBoundary R (operatorContour Fin.elim0 site), fun i => i.elim0, fun i => by
        rw [ResidueBoundaryGadget.unitBoundary_portCurrent]
        simp [ResiduePalette.CurrentNeutral]⟩
    refine ⟨U, 1, one_ne_zero, ?_⟩
    ext y x
    have full := U.table_map_nullaryNumberedSupport (singleHostNumbering colour)
      (singleHostNumbering_complete _ c.complete) P.field.complexEmbedding 1 (fun _ => 1) (fun i => by
        have literal : U.table (singleHostNumbering colour i) Fin.elim0 = 1 := by
          change (ResidueBoundaryGadget.unitBoundary R (operatorContour Fin.elim0 site)).tensor
            (operatorContour Fin.elim0 (singleHostNumbering colour i)) = 1
          rw [ResidueBoundaryGadget.unitBoundary_tensor]
          intro j
          fin_cases j
          exact typed i
        rw [literal, map_one, one_mul]) y x
    rw [Matrix.map_apply, full, Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, emptyPacketChart]
  · intro Y hY
    have h := ResiduePalette.currentCodeMapBank_conjugate R c.mirror c.conjugate c.compatible
      c.edge c.left c.right hY
    have hA : (CJ).map (starRingEnd ℂ) = CJ := by
      ext p i
      simp only [Matrix.map_apply, physicalPinChart, Matrix.of_apply]
      split_ifs <;> simp
    have hm : ∀ {n m : ℕ} {X' Y' : Type} (A : Matrix (Fin n → Fin l ⊕ Fin r) X' ℂ)
        (B : Matrix (Fin m → Fin l ⊕ Fin r) Y' ℂ),
        (orderedProductChart A B).map (starRingEnd ℂ) = orderedProductChart (A.map (starRingEnd ℂ))
          (B.map (starRingEnd ℂ)) := by
      intro n m X' Y' A B
      ext p i
      simp [orderedProductChart]
    rw [neg_zero, hm, hA] at h
    exact h

end ColourData

section Core

variable {l r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)

variable {X : Type} [Fintype X] [DecidableEq X] {b' : ℕ} {u' : Fin b' → Bool}
variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {p' : Fin b' → D₀.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}

/-- **Corollary 13.8 over a number field closed under conjugation**: the conclusions of
Corollary 13.8 for a label wire `V` (chart `J`) whose equality structure is realisable, closed under
conjugation, with finitely many lines at four legs, all read over the field `L`. -/
theorem corollary_13_8_core [Nonempty X] {L : ExactFieldPresentation}
    (lift : D₀.presentation.field.K →+* L.K)
    (keep : ∀ z, L.complexEmbedding (lift z) = D₀.presentation.field.complexEmbedding z)
    (Mi : BankAdjointData (D₀.residuePalette.coefficientExtend lift))
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank site word 0 0 J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (conjugate : ∀ Y, Y ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word 0 0 pair pair →
      Y.map (starRingEnd ℂ) ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word 0 0 pair pair)
    (finite : FiniteLinesAt (D₀.residuePalette.coefficientExtend lift) word word 0 0)
    (W : LabelPacketPassage A₀ side J) :
    -- (a): the identity matrix passes unchanged
      (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ matIn (1 : Matrix I I ℂ) ξ =
        matOut ξ 1) ∧
      -- the matrix `𝟙𝟙^*` passes unchanged
      (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ
          matIn (Matrix.of fun (_ _ : I) => (1 : ℂ)) ξ = matOut ξ (Matrix.of fun _ _ => 1)) ∧
      -- the product of matrices is respected (second condition of (13.passage))
      (∀ (Y Z : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' z' : I),
        (successiveCablePassage W.operator W.operator *ᵥ matIn (Y * Z) ξ) (w, (x', z')) =
          ∑ u, ∑ y'', (successiveCablePassage W.operator W.operator *ᵥ
              matIn Y (Pi.single u 1)) (w, (x', y'')) *
            (successiveCablePassage W.operator W.operator *ᵥ matIn Z ξ) (u, (y'', z'))) ∧
      -- adjoints are respected
      (∀ (ζ ξ : X → ℂ) (Y : Matrix I I ℂ),
        (matrixSlice W.operator ζ ξ Y)ᴴ = matrixSlice W.operator ξ ζ Yᴴ) ∧
      -- (13.applied)
      (∀ (Y : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' : I),
        ∑ z', (successiveCablePassage W.operator W.operator *ᵥ matIn Y ξ) (w, (x', z')) =
          (W.operator *ᵥ fun p : I × X => (Y *ᵥ fun _ => (1 : ℂ)) p.1 * ξ p.2) (w, x')) ∧
      -- the least realisable expectation, its split model and the atom `root`
      ∃ E, SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word 0 pair E ∧
        (∀ A', SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word 0 pair A' → E * A' = E ∧ A' * E = E) ∧
        ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
          (∀ a b, D.size a = D.size b) ∧
          D.commutantChannel ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word 0 0 pair pair ∧
          ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
            let T := successiveCablePassage W.operator W.operator
            let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
            (T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
                ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
              CheckerboardBlockProjections f ∧
              (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
              f ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append 0 p')
                (Fin.append p' 0) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                (orderedProductChart A₀.chart (pair * D.uniformAtomChart root))) ∧
              -- (b): for a passage `h` between label wires (its inverse `h^*` is a passage of `X`
              -- through the wire), the restriction is a passage between label wires
              (CheckerboardBlockProjections W.operatorᴴ →
                CheckerboardBlockProjections fᴴ ∧
                (∀ k i, passageBlock f k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) ∧
                ProbeExchangeUnits f ∧
                (coordinateCopy (C := X) ∈ D₀.residuePalette.currentCodeMapBank u' (Fin.append u' u') p'
                    (Fin.append p' p') A₀.chart (orderedProductChart A₀.chart A₀.chart) →
                  onesColumn X ∈ D₀.residuePalette.currentCodeMapBank Fin.elim0 u' 0 p' emptyPacketChart A₀.chart →
                  FiniteLinesAt D₀.residuePalette (Fin.append word word) (Fin.append word word) 0 0 →
                  -- the only realisable unitary carrying both vectors `1` across and `e_root` past `X`
                  (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                    gᴴ * g = 1 → g * gᴴ = 1 → ProbeExchangeUnits g →
                    g ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append 0 p')
                      (Fin.append p' 0) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                      (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                    (∀ x, g *ᵥ Pi.single (root, x) 1 = Pi.single (x, root) 1) → g = f) ∧
                  -- in particular the only realisable passage between label wires with `e_root`
                  -- passing unchanged
                  (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                    CheckerboardBlockProjections g →
                    (∀ k i, passageBlock g k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) →
                    g ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append 0 p')
                      (Fin.append p' 0) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                      (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                    (∀ k, passageBlock g k root = if k = root then 1 else 0) → g = f))) := by
  let R₁ := D₀.residuePalette.coefficientExtend lift
  have up {a b : ℕ} {I' J' : Type} [Fintype I'] [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool}
      {p : Fin a → D₀.residuePalette.PortCurrent} {q : Fin b → D₀.residuePalette.PortCurrent}
      {A : Matrix (Fin a → Fin l ⊕ Fin r) I' ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J' ℂ}
      {M : Matrix J' I' ℂ} (h : M ∈ D₀.residuePalette.currentCodeMapBank u v p q A B) :
      M ∈ R₁.currentCodeMapBank u v p q A B :=
    currentCodeMapBank_lift (R := D₀.residuePalette) lift keep h
  let A₁ : NativePacketCut R₁ L.complexEmbedding u' p' X := A₀.coefficientExtend lift keep
  let W₁ : LabelPacketPassage A₁ side J := W.coefficientExtend lift keep
  obtain ⟨h1, h2, h3, h4, h5⟩ := matrices_pass W.blocks
  obtain ⟨E, actual, least, D, one, size, placedQ, root, line, rest⟩ :=
    exists_labelCodePassage_of_conjugate_at (R := R₁) (A := A₁) iso inhabited wire
      (wireCup_mem_bank_of_copy iso copy ones) conjugate finite
      ⟨1, SupportedAnchoredExpectation.ofWire J wire⟩ Mi W₁
  refine ⟨h1, h2, h3, h4, h5, E, actual, least, D, one, size, placedQ, root, line, ?_⟩
  intro T f
  obtain ⟨g1, g2, g3, g4⟩ := rest
  refine ⟨⟨g1, g2, g3, g4⟩, ?_⟩
  intro between
  have wOnes := SymPlGH.Paper.LabelsEntries.passageBlock_ones_of_inverse between
  have bIso := D.uniformAtomChart_isometry root one (fun a => size a root)
  have jIso : (pair * D.uniformAtomChart root)ᴴ * (pair * D.uniformAtomChart root) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc pairᴴ,
      orderedProductChart_isometry J J iso iso, Matrix.one_mul, bIso]
  have fOnes := restrictToAtoms_ones D root bIso W.operator wOnes
  have fUnits := probeUnits_of_blocks g2 fOnes
  have tEq : (successiveCablePassage W.operator W.operator)ᴴ = inducedPassage W.operatorᴴ := by
    rw [(bothLegs_eq_inducedPassage_inverse W.blocks between).1, Matrix.conjTranspose_conjTranspose]
  have fInv : CheckerboardBlockProjections fᴴ :=
    SymPlGH.Paper.LabelsEntries.blocks_conjTranspose_of_restriction T (D.uniformAtomChart root) f bIso g1
      g2.unitary.1 g2.unitary.2
      (fun x x' => by
        change (passageBlock (successiveCablePassage W.operator W.operator)ᴴ x x').IsHermitian
        rw [tEq]; exact SymPlGH.Paper.LabelsEntries.inducedPassage_block_hermitian between x x')
      (fun x x' => by
        change IsIdempotentElem (passageBlock (successiveCablePassage W.operator W.operator)ᴴ x x')
        rw [tEq]; exact SymPlGH.Paper.LabelsEntries.inducedPassage_block_idempotent between x x')
  refine ⟨fInv, fOnes, fUnits, ?_⟩
  intro copyX onesX finiteL
  obtain ⟨wireA, cupA, projA⟩ := ResiduePalette.labelWireOfWire_structure J iso wire copy ones Mi D root
    one (fun a => size a root) placedQ
  obtain ⟨Gf, sf, lf, rf⟩ := g4
  obtain ⟨Gx, sx, lx, rx⟩ := up copyX
  obtain ⟨Gy, sy, ly, ry⟩ := up onesX
  have finiteL₁ : FiniteLinesAt R₁ (Fin.append word word) (Fin.append word word)
      (Fin.append (0 : Fin 2 → R₁.PortCurrent) 0) (Fin.append (0 : Fin 2 → R₁.PortCurrent) 0) := by
    rw [SymPlGH.Evaluation.Frames.append_zero_portCurrent]
    exact finiteLinesAt_coefficientExtend (R := D₀.residuePalette) lift finiteL
  have cupA' : (coordinateCupColumn : Matrix (Fin D.blockCount × Fin D.blockCount) Unit ℂ) ∈
      R₁.currentCodeMapBank Fin.elim0 (Fin.append word word) 0
        (Fin.append (0 : Fin 2 → R₁.PortCurrent) 0) emptyPacketChart
        (orderedProductChart (pair * D.uniformAtomChart root) (pair * D.uniformAtomChart root)) := by
    rw [SymPlGH.Evaluation.Frames.append_zero_portCurrent]
    exact cupA
  have projA' : coordinateCopy (C := Fin D.blockCount) * (coordinateCopy (C := Fin D.blockCount))ᴴ ∈
      R₁.currentCodeMapBank (Fin.append word word) (Fin.append word word)
        (Fin.append (0 : Fin 2 → R₁.PortCurrent) 0) (Fin.append (0 : Fin 2 → R₁.PortCurrent) 0)
        (orderedProductChart (pair * D.uniformAtomChart root) (pair * D.uniformAtomChart root))
        (orderedProductChart (pair * D.uniformAtomChart root) (pair * D.uniformAtomChart root)) := by
    rw [SymPlGH.Evaluation.Frames.append_zero_portCurrent]
    exact projA
  have : Nonempty (Fin D.blockCount) := ⟨root⟩
  let Uf : LabelWireRigidityCurrents.UnitaryPlacementAt R₁ L.complexEmbedding word u' 0 p'
      (pair * D.uniformAtomChart root) A₀.chart :=
    ⟨f, g2.unitary.1, g2.unitary.2, fUnits, Gf, sf, lf, rf⟩
  have unitaryUnique : ∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
      gᴴ * g = 1 → g * gᴴ = 1 → ProbeExchangeUnits g →
      g ∈ R₁.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
        (Fin.append 0 p') (Fin.append p' 0)
        (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
        (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
      (∀ x, g *ᵥ Pi.single (root, x) 1 = Pi.single (x, root) 1) → g = f := by
    intro g gIso gCoiso gUnits gMem gRoot
    obtain ⟨Gg, sg, lg, rg⟩ := gMem
    let Ug : LabelWireRigidityCurrents.UnitaryPlacementAt R₁ L.complexEmbedding word u' 0 p'
        (pair * D.uniformAtomChart root) A₀.chart :=
      ⟨g, gIso, gCoiso, gUnits, Gg, sg, lg, rg⟩
    exact ((Uf.eq_of_root_passes_cup_at Ug jIso A₀.isometry cupA' wireA projA' Gx sx lx rx Gy sy ly ry
      Mi.mirror Mi.conj Mi.compatible Mi.edge Mi.left Mi.right finiteL₁ root
      (mulVec_single_of_rootBlock root g3) gRoot).1).symm
  refine ⟨unitaryUnique, fun g gBlocks gOnes gMem gRoot => ?_⟩
  exact unitaryUnique g gBlocks.unitary.1 gBlocks.unitary.2 (probeUnits_of_blocks gBlocks gOnes) gMem
    (mulVec_single_of_rootBlock root gRoot)

end Core

section WordCore

variable {l r a : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {u : Fin a → Bool}

variable {X : Type} [Fintype X] [DecidableEq X] {b' : ℕ} {u' : Fin b' → Bool}
variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {κ : Fin a → D₀.residuePalette.PortCurrent}
  (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)
  {p' : Fin b' → D₀.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}

local notation "pair" => orderedProductChart J J
local notation "word" => Fin.append u u
local notation "charge" => Fin.append κ κ

/-- **Corollary 13.8 over a number field closed under conjugation, for a label wire on a string**:
the conclusions of Corollary 13.8 for a label wire `V` on the string `u` with the degree classes `κ`
(chart `J`) whose equality structure is realisable, closed under conjugation, with finitely many
lines at four legs, all read over the field `L`. -/
theorem corollary_13_8_wordCore [Nonempty X] {L : ExactFieldPresentation}
    (lift : D₀.presentation.field.K →+* L.K)
    (keep : ∀ z, L.complexEmbedding (lift z) = D₀.presentation.field.complexEmbedding z)
    (Mi : BankAdjointData (D₀.residuePalette.coefficientExtend lift))
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank u u κ κ J J)
    (copy : copyingTensor I ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank u word κ charge J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
    (conjugate : ∀ Y, Y ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word charge charge
        pair pair →
      Y.map (starRingEnd ℂ) ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word charge
        charge pair pair)
    (finite : FiniteLinesAt (D₀.residuePalette.coefficientExtend lift) word word charge charge)
    (W : LabelWordPassage A₀ u κ J) :
      -- (a): the identity matrix passes unchanged
      (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ matIn (1 : Matrix I I ℂ) ξ =
        matOut ξ 1) ∧
      -- the matrix `𝟙𝟙^*` passes unchanged
      (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ
          matIn (Matrix.of fun (_ _ : I) => (1 : ℂ)) ξ = matOut ξ (Matrix.of fun _ _ => 1)) ∧
      -- the product of matrices is respected (second condition of (13.passage))
      (∀ (Y Z : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' z' : I),
        (successiveCablePassage W.operator W.operator *ᵥ matIn (Y * Z) ξ) (w, (x', z')) =
          ∑ u, ∑ y'', (successiveCablePassage W.operator W.operator *ᵥ
              matIn Y (Pi.single u 1)) (w, (x', y'')) *
            (successiveCablePassage W.operator W.operator *ᵥ matIn Z ξ) (u, (y'', z'))) ∧
      -- adjoints are respected
      (∀ (ζ ξ : X → ℂ) (Y : Matrix I I ℂ),
        (matrixSlice W.operator ζ ξ Y)ᴴ = matrixSlice W.operator ξ ζ Yᴴ) ∧
      -- (13.applied)
      (∀ (Y : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' : I),
        ∑ z', (successiveCablePassage W.operator W.operator *ᵥ matIn Y ξ) (w, (x', z')) =
          (W.operator *ᵥ fun p : I × X => (Y *ᵥ fun _ => (1 : ℂ)) p.1 * ξ p.2) (w, x')) ∧
      -- the least realisable expectation, its split model and the atom `root`
      ∃ E, SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word charge pair E ∧
        (∀ A', SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word charge pair A' → E * A' = E ∧ A' * E = E) ∧
        ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
          (∀ a b, D.size a = D.size b) ∧
          D.commutantChannel ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word charge charge pair pair ∧
          ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
            let T := successiveCablePassage W.operator W.operator
            let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
            (T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
                ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
              CheckerboardBlockProjections f ∧
              (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
              f ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append charge p')
                (Fin.append p' charge) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                (orderedProductChart A₀.chart (pair * D.uniformAtomChart root))) ∧
              -- (b): for a passage `h` between label wires (its inverse `h^*` is a passage of `X`
              -- through the wire), the restriction is a passage between label wires
              (CheckerboardBlockProjections W.operatorᴴ →
                CheckerboardBlockProjections fᴴ ∧
                (∀ k i, passageBlock f k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) ∧
                ProbeExchangeUnits f ∧
                (coordinateCopy (C := X) ∈ D₀.residuePalette.currentCodeMapBank u' (Fin.append u' u') p'
                    (Fin.append p' p') A₀.chart (orderedProductChart A₀.chart A₀.chart) →
                  onesColumn X ∈ D₀.residuePalette.currentCodeMapBank Fin.elim0 u' 0 p' emptyPacketChart A₀.chart →
                  FiniteLinesAt D₀.residuePalette (Fin.append word word) (Fin.append word word) (Fin.append charge charge) (Fin.append charge charge) →
                  -- the only realisable unitary carrying both vectors `1` across and `e_root` past `X`
                  (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                    gᴴ * g = 1 → g * gᴴ = 1 → ProbeExchangeUnits g →
                    g ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append charge p')
                      (Fin.append p' charge) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                      (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                    (∀ x, g *ᵥ Pi.single (root, x) 1 = Pi.single (x, root) 1) → g = f) ∧
                  -- in particular the only realisable passage between label wires with `e_root`
                  -- passing unchanged
                  (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                    CheckerboardBlockProjections g →
                    (∀ k i, passageBlock g k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) →
                    g ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append charge p')
                      (Fin.append p' charge) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                      (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                    (∀ k, passageBlock g k root = if k = root then 1 else 0) → g = f))) := by
  let R₁ := D₀.residuePalette.coefficientExtend lift
  have up {a b : ℕ} {I' J' : Type} [Fintype I'] [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool}
      {p : Fin a → D₀.residuePalette.PortCurrent} {q : Fin b → D₀.residuePalette.PortCurrent}
      {A : Matrix (Fin a → Fin l ⊕ Fin r) I' ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J' ℂ}
      {M : Matrix J' I' ℂ} (h : M ∈ D₀.residuePalette.currentCodeMapBank u v p q A B) :
      M ∈ R₁.currentCodeMapBank u v p q A B :=
    currentCodeMapBank_lift (R := D₀.residuePalette) lift keep h
  let A₁ : NativePacketCut R₁ L.complexEmbedding u' p' X := A₀.coefficientExtend lift keep
  let W₁ : LabelWordPassage A₁ u κ J := W.coefficientExtend lift keep
  obtain ⟨h1, h2, h3, h4, h5⟩ := matrices_pass W.blocks
  obtain ⟨E, actual, least, D, one, size, placedQ, root, line, rest⟩ :=
    exists_labelCodePassage_word (R := R₁) (A := A₁) iso inhabited wire copy ones conjugate finite Mi W₁
  refine ⟨h1, h2, h3, h4, h5, E, actual, least, D, one, size, placedQ, root, line, ?_⟩
  intro T f
  obtain ⟨g1, g2, g3, g4⟩ := rest
  refine ⟨⟨g1, g2, g3, g4⟩, ?_⟩
  intro between
  have wOnes := SymPlGH.Paper.LabelsEntries.passageBlock_ones_of_inverse between
  have bIso := D.uniformAtomChart_isometry root one (fun a => size a root)
  have jIso : (pair * D.uniformAtomChart root)ᴴ * (pair * D.uniformAtomChart root) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc pairᴴ,
      orderedProductChart_isometry J J iso iso, Matrix.one_mul, bIso]
  have fOnes := restrictToAtoms_ones D root bIso W.operator wOnes
  have fUnits := probeUnits_of_blocks g2 fOnes
  have tEq : (successiveCablePassage W.operator W.operator)ᴴ = inducedPassage W.operatorᴴ := by
    rw [(bothLegs_eq_inducedPassage_inverse W.blocks between).1, Matrix.conjTranspose_conjTranspose]
  have fInv : CheckerboardBlockProjections fᴴ :=
    SymPlGH.Paper.LabelsEntries.blocks_conjTranspose_of_restriction T (D.uniformAtomChart root) f bIso g1
      g2.unitary.1 g2.unitary.2
      (fun x x' => by
        change (passageBlock (successiveCablePassage W.operator W.operator)ᴴ x x').IsHermitian
        rw [tEq]; exact SymPlGH.Paper.LabelsEntries.inducedPassage_block_hermitian between x x')
      (fun x x' => by
        change IsIdempotentElem (passageBlock (successiveCablePassage W.operator W.operator)ᴴ x x')
        rw [tEq]; exact SymPlGH.Paper.LabelsEntries.inducedPassage_block_idempotent between x x')
  refine ⟨fInv, fOnes, fUnits, ?_⟩
  intro copyX onesX finiteL
  obtain ⟨wireA, cupA, projA⟩ := labelWireOfWire_structure_word J iso wire copy ones Mi D root
    one (fun a => size a root) placedQ
  obtain ⟨Gf, sf, lf, rf⟩ := g4
  obtain ⟨Gx, sx, lx, rx⟩ := up copyX
  obtain ⟨Gy, sy, ly, ry⟩ := up onesX
  have finiteL₁ : FiniteLinesAt R₁ (Fin.append word word) (Fin.append word word)
      (Fin.append charge charge) (Fin.append charge charge) :=
    finiteLinesAt_coefficientExtend (R := D₀.residuePalette) lift finiteL
  have : Nonempty (Fin D.blockCount) := ⟨root⟩
  let Uf : LabelWireRigidityCurrents.UnitaryPlacementAt R₁ L.complexEmbedding word u' charge p'
      (pair * D.uniformAtomChart root) A₀.chart :=
    ⟨f, g2.unitary.1, g2.unitary.2, fUnits, Gf, sf, lf, rf⟩
  have unitaryUnique : ∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
      gᴴ * g = 1 → g * gᴴ = 1 → ProbeExchangeUnits g →
      g ∈ R₁.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
        (Fin.append charge p') (Fin.append p' charge)
        (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
        (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
      (∀ x, g *ᵥ Pi.single (root, x) 1 = Pi.single (x, root) 1) → g = f := by
    intro g gIso gCoiso gUnits gMem gRoot
    obtain ⟨Gg, sg, lg, rg⟩ := gMem
    let Ug : LabelWireRigidityCurrents.UnitaryPlacementAt R₁ L.complexEmbedding word u' charge p'
        (pair * D.uniformAtomChart root) A₀.chart :=
      ⟨g, gIso, gCoiso, gUnits, Gg, sg, lg, rg⟩
    exact ((Uf.eq_of_root_passes_cup_at Ug jIso A₀.isometry cupA wireA projA Gx sx lx rx Gy sy ly ry
      Mi.mirror Mi.conj Mi.compatible Mi.edge Mi.left Mi.right finiteL₁ root
      (mulVec_single_of_rootBlock root g3) gRoot).1).symm
  refine ⟨unitaryUnique, fun g gBlocks gOnes gMem gRoot => ?_⟩
  exact unitaryUnique g gBlocks.unitary.1 gBlocks.unitary.2 (probeUnits_of_blocks gBlocks gOnes) gMem
    (mulVec_single_of_rootBlock root gRoot)


/-- **Corollary 13.8 (the labels pass every wire the colour passes), for a label wire on a string.**
Let `𝒲` be given by framed product tables whose entries are roots of unity of a common period. Let
the label wire `V` (the range of a realisable projection on the string `u` with the degree classes
`κ`, chart `J`, with its equality structure) be closed under conjugation, with finitely many lines at
the boundary of four legs of `V`, two in and two out, and let it pass a wire `X` (on a word at any
currents `p'`) by a realisable passage `h = W.operator`. Then, with the scalars of realisable maps
read in a number field `L` closed under conjugation that contains the given one (`lift`, `keep`):
* (a) `T = (h ⊗ 1)(1 ⊗ h)` carries the identity matrix and `𝟙𝟙^*` across unchanged, respects the
  product of matrices (the second condition of (13.passage)) and adjoints, and satisfies
  (13.applied); for the least realisable expectation `E`, its split model `D` and the atom `root`
  whose projection fixes `1`, `T` restricts through the atom chart to a realisable passage `f` of the
  label wire of `V` through `X`, and `e_root` passes unchanged;
* (b) if `h` is a passage between label wires (its inverse `h^*` is a passage of `X` through `V`),
  then `f` is a passage between label wires: its inverse `f^*` is a passage of `X` through the label
  wire of `V`, and `f` carries both vectors `1` across; and if moreover `X` is a label wire and `𝒲`
  has finitely many lines at four legs of the label wire of `V`, then `f` is the only realisable
  unitary from the label wire of `V` tensor `X` to the tensor product in the other order that carries
  both vectors `1` across and has `U (e_root ⊗ x) = x ⊗ e_root`, and in particular the only realisable
  passage between label wires for which `e_root` passes unchanged. -/
theorem corollary_13_8_labelWire_full [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank u u κ κ J J)
    (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank u word κ charge J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      D₀.residuePalette.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
    (conjugate : ∀ Y, Y ∈ D₀.residuePalette.currentCodeMapBank word word charge charge pair pair →
      Y.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank word word charge charge pair pair)
    (finite : FiniteLinesAt D₀.residuePalette word word charge charge)
    (W : LabelWordPassage A₀ u κ J) :
    ∃ (L : ExactFieldPresentation) (lift : D₀.presentation.field.K →+* L.K)
      (_keep : ∀ z, L.complexEmbedding (lift z) = D₀.presentation.field.complexEmbedding z),
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      -- (a): the identity matrix passes unchanged
      (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ matIn (1 : Matrix I I ℂ) ξ =
        matOut ξ 1) ∧
      -- the matrix `𝟙𝟙^*` passes unchanged
      (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ
          matIn (Matrix.of fun (_ _ : I) => (1 : ℂ)) ξ = matOut ξ (Matrix.of fun _ _ => 1)) ∧
      -- the product of matrices is respected (second condition of (13.passage))
      (∀ (Y Z : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' z' : I),
        (successiveCablePassage W.operator W.operator *ᵥ matIn (Y * Z) ξ) (w, (x', z')) =
          ∑ u, ∑ y'', (successiveCablePassage W.operator W.operator *ᵥ
              matIn Y (Pi.single u 1)) (w, (x', y'')) *
            (successiveCablePassage W.operator W.operator *ᵥ matIn Z ξ) (u, (y'', z'))) ∧
      -- adjoints are respected
      (∀ (ζ ξ : X → ℂ) (Y : Matrix I I ℂ),
        (matrixSlice W.operator ζ ξ Y)ᴴ = matrixSlice W.operator ξ ζ Yᴴ) ∧
      -- (13.applied)
      (∀ (Y : Matrix I I ℂ) (ξ : X → ℂ) (w : X) (x' : I),
        ∑ z', (successiveCablePassage W.operator W.operator *ᵥ matIn Y ξ) (w, (x', z')) =
          (W.operator *ᵥ fun p : I × X => (Y *ᵥ fun _ => (1 : ℂ)) p.1 * ξ p.2) (w, x')) ∧
      -- the least realisable expectation, its split model and the atom `root`
      ∃ E, SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word charge pair E ∧
        (∀ A', SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word charge pair A' → E * A' = E ∧ A' * E = E) ∧
        ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
          (∀ a b, D.size a = D.size b) ∧
          D.commutantChannel ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word charge charge pair pair ∧
          ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
            let T := successiveCablePassage W.operator W.operator
            let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
            (T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
                ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
              CheckerboardBlockProjections f ∧
              (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
              f ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append charge p')
                (Fin.append p' charge) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                (orderedProductChart A₀.chart (pair * D.uniformAtomChart root))) ∧
              -- (b): for a passage `h` between label wires (its inverse `h^*` is a passage of `X`
              -- through the wire), the restriction is a passage between label wires
              (CheckerboardBlockProjections W.operatorᴴ →
                CheckerboardBlockProjections fᴴ ∧
                (∀ k i, passageBlock f k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) ∧
                ProbeExchangeUnits f ∧
                (coordinateCopy (C := X) ∈ D₀.residuePalette.currentCodeMapBank u' (Fin.append u' u') p'
                    (Fin.append p' p') A₀.chart (orderedProductChart A₀.chart A₀.chart) →
                  onesColumn X ∈ D₀.residuePalette.currentCodeMapBank Fin.elim0 u' 0 p' emptyPacketChart A₀.chart →
                  FiniteLinesAt D₀.residuePalette (Fin.append word word) (Fin.append word word) (Fin.append charge charge) (Fin.append charge charge) →
                  -- the only realisable unitary carrying both vectors `1` across and `e_root` past `X`
                  (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                    gᴴ * g = 1 → g * gᴴ = 1 → ProbeExchangeUnits g →
                    g ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append charge p')
                      (Fin.append p' charge) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                      (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                    (∀ x, g *ᵥ Pi.single (root, x) 1 = Pi.single (x, root) 1) → g = f) ∧
                  -- in particular the only realisable passage between label wires with `e_root`
                  -- passing unchanged
                  (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                    CheckerboardBlockProjections g →
                    (∀ k i, passageBlock g k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) →
                    g ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append charge p')
                      (Fin.append p' charge) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                      (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                    (∀ k, passageBlock g k root = if k = root then 1 else 0) → g = f))) := by
  obtain ⟨L, lift, keep, conj, compatible⟩ := exists_conjugateClosedExtension D₀.presentation.field
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData_coefficientExtend entryPeriod positive periodic lift keep conj
    compatible
  exact ⟨L, lift, keep, ⟨conj, compatible⟩, corollary_13_8_wordCore D₀ J lift keep Mi iso inhabited
    (currentCodeMapBank_lift (R := D₀.residuePalette) lift keep wire)
    (currentCodeMapBank_lift (R := D₀.residuePalette) lift keep copy)
    (currentCodeMapBank_lift (R := D₀.residuePalette) lift keep ones)
    (conjugate_lift (R := D₀.residuePalette) lift keep conj compatible conjugate)
    (finiteLinesAt_coefficientExtend (R := D₀.residuePalette) lift finite) W⟩

/-- **Lemma 13.13 (the passage of the labels by its entries on the other wire), for a label wire on
a string.** Let `𝒲` be given by framed product tables whose entries are roots of unity of a common
period, let the label wire `V` (on the string `u` with the degree classes `κ`, chart `J`) be as in
Corollary 13.8, closed under conjugation with finitely many lines at four legs, and let
`h = W.operator` be a realisable passage of `V` through `X` between label wires, so that the entries
of `h^{-1} = h^*` on `V` are a magic unitary as well. Then the map `T = (h ⊗ 1)(1 ⊗ h)`, on all
matrices of `V` tensor `X`, is the inverse of the passage `f̃` that `h^{-1}` induces
(`T = f̃^*`, `T f̃ = 1`, `f̃ T = 1`); and, with the scalars of realisable maps read in a number field
`L` closed under conjugation that contains the given one, the restriction `f` of `T` to the atoms of
the least realisable expectation is the passage of the label wire of `V` through `X` of
Corollary 13.8(a), and `f` is the restriction of `f̃^{-1}`. -/
theorem labelWire_labelsEntries_labelWire_full [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank u u κ κ J J)
    (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank u word κ charge J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      D₀.residuePalette.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
    (conjugate : ∀ Y, Y ∈ D₀.residuePalette.currentCodeMapBank word word charge charge pair pair →
      Y.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank word word charge charge pair pair)
    (finite : FiniteLinesAt D₀.residuePalette word word charge charge)
    (W : LabelWordPassage A₀ u κ J)
    (between : CheckerboardBlockProjections W.operatorᴴ) :
    (successiveCablePassage W.operator W.operator = (inducedPassage W.operatorᴴ)ᴴ ∧
      successiveCablePassage W.operator W.operator * inducedPassage W.operatorᴴ = 1 ∧
      inducedPassage W.operatorᴴ * successiveCablePassage W.operator W.operator = 1) ∧
    ∃ (L : ExactFieldPresentation) (lift : D₀.presentation.field.K →+* L.K)
      (_keep : ∀ z, L.complexEmbedding (lift z) = D₀.presentation.field.complexEmbedding z),
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      -- the least realisable expectation, its split model and the atom `root`
      ∃ E, SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word charge pair E ∧
        (∀ A', SupportedAnchoredExpectation (I := I) (D₀.residuePalette.coefficientExtend lift) word charge pair A' → E * A' = E ∧ A' * E = E) ∧
        ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
          (∀ a b, D.size a = D.size b) ∧
          D.commutantChannel ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word charge charge pair pair ∧
          ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
            let T := successiveCablePassage W.operator W.operator
            let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
            (T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
                ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
              CheckerboardBlockProjections f ∧
              (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
              f ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append charge p')
                (Fin.append p' charge) (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                (orderedProductChart A₀.chart (pair * D.uniformAtomChart root))) ∧
            f = SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root (inducedPassage W.operatorᴴ)ᴴ := by
  refine ⟨bothLegs_eq_inducedPassage_inverse W.blocks between, ?_⟩
  obtain ⟨L, lift, keep, conjugation, -, -, -, -, -, E, actual, least, D, one, size, placedQ, root, line,
    rest⟩ := corollary_13_8_labelWire_full D₀ J entryPeriod positive periodic iso inhabited wire copy ones
      conjugate finite W
  exact ⟨L, lift, keep, conjugation, E, actual, least, D, one, size, placedQ, root, line, rest.1,
    restrict_inducedPassage_inverse W.blocks between D root⟩

end WordCore

section Colour

variable {q : ℕ} {side : Bool}

/-- The colours of a side: the rows (`side = false`) or the columns (`side = true`). -/
def colourWireColour (q : ℕ) : Bool → (Fin q ↪ Fin q ⊕ Fin q)
  | false => ⟨Sum.inl, Sum.inl_injective⟩
  | true => SymPlGH.TwoSorted.FieldReaderCycle.rightCarryColour q q

/-- The chart of the colour wire of a side, in the basis of its colours. -/
def colourWireChart (q : ℕ) (side : Bool) : Matrix (Fin 1 → Fin q ⊕ Fin q) (Fin q) ℂ :=
  physicalPinChart (singleHostNumbering (colourWireColour q side))

theorem colourWireColour_typed (q : ℕ) (side : Bool) (i : Fin q) :
    shoreSide (colourWireColour q side i) = side := by
  cases side <;> rfl

/-- The encoder control of the colour wire of a side (Theorem 14.1), from the Hadamard laws, the
mirror placement and a conjugation of the field. -/
def colourWireControl {P : Presentation q q} {R : ResiduePalette P} (side : Bool) (positive : 0 < q)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.field.complexEmbedding (P.block x y ^ (M.period-1)) =
      star (P.field.complexEmbedding (P.block x y)))
    (left : ∀ m x, P.field.complexEmbedding (P.leftFields.get (M.leftLabel m) x) =
      star (P.field.complexEmbedding (P.leftFields.get m x)))
    (right : ∀ m y, P.field.complexEmbedding (P.rightFields.get (M.rightLabel m) y) =
      star (P.field.complexEmbedding (P.rightFields.get m y)))
    (hadamard : P.complexMatrix.IsHadamard) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, P.field.complexEmbedding (conjugate z) = star (P.field.complexEmbedding z)) :
    CheckerboardEncoderControl R side (colourWireColour q side) P.field.complexEmbedding :=
  match side with
  | false => leftControl positive M edge left right hadamard conjugate compatible
  | true => rightControl positive M edge left right hadamard conjugate compatible

local notation "CJ" => colourWireChart q side
local notation "word" => neutralChannelWord side

variable {X : Type} [Fintype X] [DecidableEq X] {b' : ℕ} {u' : Fin b' → Bool}
variable {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {p' : Fin b' → D₀.residuePalette.PortCurrent}
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}

/-- The colour wire of a side, read over a number field closed under conjugation, is a label wire
closed under conjugation. -/
theorem colourWire_labelData_coefficientExtend [Nonempty (Fin q)] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (hadamard : D₀.presentation.complexMatrix.IsHadamard)
    {L : ExactFieldPresentation} (lift : D₀.presentation.field.K →+* L.K)
    (keep : ∀ z, L.complexEmbedding (lift z) = D₀.presentation.field.complexEmbedding z)
    (conj : L.K →+* L.K) (compatible : ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank
        (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0 CJ CJ ∧
      copyingTensor (Fin q) ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank
        (fun _ : Fin 1 => side) word 0 0 CJ (orderedProductChart CJ CJ) ∧
      (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) ∈
        (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank Fin.elim0 (fun _ : Fin 1 => side) 0 0
          emptyPacketChart CJ ∧
      (∀ Y, Y ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word 0 0
          (orderedProductChart CJ CJ) (orderedProductChart CJ CJ) →
        Y.map (starRingEnd ℂ) ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word 0 0
          (orderedProductChart CJ CJ) (orderedProductChart CJ CJ)) := by
  have qPos : 0 < q := Fin.pos_iff_nonempty.mpr inferInstance
  obtain ⟨M, edge, left, right⟩ := D₀.exists_markedConjugatePlacement entryPeriod positive periodic
  obtain ⟨edge', left', right'⟩ :=
    MarkedMirrorPlacement.coefficientExtend_complexRead lift keep M edge left right
  have sameMatrix : (D₀.presentation.coefficientExtend lift).complexMatrix =
      D₀.presentation.complexMatrix := by
    ext x y
    exact keep _
  have hadamard' : (D₀.presentation.coefficientExtend lift).complexMatrix.IsHadamard := by
    rw [sameMatrix]
    exact hadamard
  exact colourWire_labelData (colourWireControl (R := D₀.residuePalette.coefficientExtend lift) side qPos
    (M.coefficientExtend lift) edge' left' right' hadamard' conj compatible) (colourWireColour_typed q side)

/-- **Corollary 13.8 (the labels pass every wire the colour passes), for the colour wire of a side.**
Let `𝒲` be given by framed product tables whose entries are roots of unity of a common period, with
the Hadamard matrix `C`, let `𝒲` have finitely many lines at four legs of the colour wire `V` of the
side `side` (chart `colourWireChart q side`), and let `V` pass a wire `X` (on a word at any currents
`p'`) by a realisable passage `h = W.operator`. Then the conclusions (a) and (b) of Corollary 13.8
hold, with the scalars of realisable maps read in a number field `L` closed under conjugation that
contains the given one. -/
theorem corollary_13_8_colourWire_full [Nonempty (Fin q)] [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (hadamard : D₀.presentation.complexMatrix.IsHadamard)
    (finite : FiniteLinesAt D₀.residuePalette word word 0 0)
    (W : LabelPacketPassage A₀ side CJ) :
    ∃ (L : ExactFieldPresentation) (lift : D₀.presentation.field.K →+* L.K)
      (_keep : ∀ z, L.complexEmbedding (lift z) = D₀.presentation.field.complexEmbedding z),
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      -- (a): the identity matrix passes unchanged
      (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ matIn (1 : Matrix (Fin q) (Fin q) ℂ) ξ =
        matOut ξ 1) ∧
      -- the matrix `𝟙𝟙^*` passes unchanged
      (∀ ξ : X → ℂ, successiveCablePassage W.operator W.operator *ᵥ
          matIn (Matrix.of fun (_ _ : (Fin q)) => (1 : ℂ)) ξ = matOut ξ (Matrix.of fun _ _ => 1)) ∧
      -- the product of matrices is respected (second condition of (13.passage))
      (∀ (Y Z : Matrix (Fin q) (Fin q) ℂ) (ξ : X → ℂ) (w : X) (x' z' : (Fin q)),
        (successiveCablePassage W.operator W.operator *ᵥ matIn (Y * Z) ξ) (w, (x', z')) =
          ∑ u, ∑ y'', (successiveCablePassage W.operator W.operator *ᵥ
              matIn Y (Pi.single u 1)) (w, (x', y'')) *
            (successiveCablePassage W.operator W.operator *ᵥ matIn Z ξ) (u, (y'', z'))) ∧
      -- adjoints are respected
      (∀ (ζ ξ : X → ℂ) (Y : Matrix (Fin q) (Fin q) ℂ),
        (matrixSlice W.operator ζ ξ Y)ᴴ = matrixSlice W.operator ξ ζ Yᴴ) ∧
      -- (13.applied)
      (∀ (Y : Matrix (Fin q) (Fin q) ℂ) (ξ : X → ℂ) (w : X) (x' : (Fin q)),
        ∑ z', (successiveCablePassage W.operator W.operator *ᵥ matIn Y ξ) (w, (x', z')) =
          (W.operator *ᵥ fun p : (Fin q) × X => (Y *ᵥ fun _ => (1 : ℂ)) p.1 * ξ p.2) (w, x')) ∧
      -- the least realisable expectation, its split model and the atom `root`
      ∃ E, SupportedAnchoredExpectation (I := (Fin q)) (D₀.residuePalette.coefficientExtend lift) word 0 (orderedProductChart CJ CJ) E ∧
        (∀ A', SupportedAnchoredExpectation (I := (Fin q)) (D₀.residuePalette.coefficientExtend lift) word 0 (orderedProductChart CJ CJ) A' → E * A' = E ∧ A' * E = E) ∧
        ∃ D : SplitExpectationModel (Fin q) E, (∀ a, D.multiplicity a = 1) ∧
          (∀ a b, D.size a = D.size b) ∧
          D.commutantChannel ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word 0 0 (orderedProductChart CJ CJ) (orderedProductChart CJ CJ) ∧
          ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : (Fin q) → ℂ) = if a = root then 1 else 0) ∧
            let T := successiveCablePassage W.operator W.operator
            let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
            (T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
                ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
              CheckerboardBlockProjections f ∧
              (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
              f ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append 0 p')
                (Fin.append p' 0) (orderedProductChart ((orderedProductChart CJ CJ) * D.uniformAtomChart root) A₀.chart)
                (orderedProductChart A₀.chart ((orderedProductChart CJ CJ) * D.uniformAtomChart root))) ∧
              -- (b): for a passage `h` between label wires (its inverse `h^*` is a passage of `X`
              -- through the wire), the restriction is a passage between label wires
              (CheckerboardBlockProjections W.operatorᴴ →
                CheckerboardBlockProjections fᴴ ∧
                (∀ k i, passageBlock f k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) ∧
                ProbeExchangeUnits f ∧
                (coordinateCopy (C := X) ∈ D₀.residuePalette.currentCodeMapBank u' (Fin.append u' u') p'
                    (Fin.append p' p') A₀.chart (orderedProductChart A₀.chart A₀.chart) →
                  onesColumn X ∈ D₀.residuePalette.currentCodeMapBank Fin.elim0 u' 0 p' emptyPacketChart A₀.chart →
                  FiniteLinesAt D₀.residuePalette (Fin.append word word) (Fin.append word word) 0 0 →
                  -- the only realisable unitary carrying both vectors `1` across and `e_root` past `X`
                  (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                    gᴴ * g = 1 → g * gᴴ = 1 → ProbeExchangeUnits g →
                    g ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append 0 p')
                      (Fin.append p' 0) (orderedProductChart ((orderedProductChart CJ CJ) * D.uniformAtomChart root) A₀.chart)
                      (orderedProductChart A₀.chart ((orderedProductChart CJ CJ) * D.uniformAtomChart root)) →
                    (∀ x, g *ᵥ Pi.single (root, x) 1 = Pi.single (x, root) 1) → g = f) ∧
                  -- in particular the only realisable passage between label wires with `e_root`
                  -- passing unchanged
                  (∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                    CheckerboardBlockProjections g →
                    (∀ k i, passageBlock g k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) →
                    g ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append 0 p')
                      (Fin.append p' 0) (orderedProductChart ((orderedProductChart CJ CJ) * D.uniformAtomChart root) A₀.chart)
                      (orderedProductChart A₀.chart ((orderedProductChart CJ CJ) * D.uniformAtomChart root)) →
                    (∀ k, passageBlock g k root = if k = root then 1 else 0) → g = f))) := by
  obtain ⟨L, lift, keep, conj, compatible⟩ := exists_conjugateClosedExtension D₀.presentation.field
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData_coefficientExtend entryPeriod positive periodic lift keep conj
    compatible
  obtain ⟨wire, copy, ones, conjugate⟩ := colourWire_labelData_coefficientExtend (side := side) D₀ entryPeriod
    positive periodic hadamard lift keep conj compatible
  exact ⟨L, lift, keep, ⟨conj, compatible⟩, corollary_13_8_core CJ D₀ lift keep Mi
    (physicalPinChart_isometry _) inferInstance wire copy ones conjugate
    (finiteLinesAt_coefficientExtend (R := D₀.residuePalette) lift finite) W⟩

/-- **Lemma 13.13 (the passage of the labels by its entries on the other wire), for the colour wire
of a side.** In the setting of `corollary_13_8_colourWire_full`, for a realisable passage
`h = W.operator` of the colour wire `V` through `X` between label wires (the entries of `h^{-1} = h^*`
on `V` are a magic unitary as well): `T = (h ⊗ 1)(1 ⊗ h)` is the inverse of the passage `f̃` that
`h^{-1}` induces, and the restriction `f` of `T` to the atoms of the least realisable expectation is
the passage of the label wire of `V` through `X` of Corollary 13.8(a), the restriction of `f̃^{-1}`. -/
theorem labelWire_labelsEntries_colourWire_full [Nonempty (Fin q)] [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (hadamard : D₀.presentation.complexMatrix.IsHadamard)
    (finite : FiniteLinesAt D₀.residuePalette word word 0 0)
    (W : LabelPacketPassage A₀ side CJ)
    (between : CheckerboardBlockProjections W.operatorᴴ) :
    (successiveCablePassage W.operator W.operator = (inducedPassage W.operatorᴴ)ᴴ ∧
      successiveCablePassage W.operator W.operator * inducedPassage W.operatorᴴ = 1 ∧
      inducedPassage W.operatorᴴ * successiveCablePassage W.operator W.operator = 1) ∧
    ∃ (L : ExactFieldPresentation) (lift : D₀.presentation.field.K →+* L.K)
      (_keep : ∀ z, L.complexEmbedding (lift z) = D₀.presentation.field.complexEmbedding z),
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      -- the least realisable expectation, its split model and the atom `root`
      ∃ E, SupportedAnchoredExpectation (I := (Fin q)) (D₀.residuePalette.coefficientExtend lift) word 0 (orderedProductChart CJ CJ) E ∧
        (∀ A', SupportedAnchoredExpectation (I := (Fin q)) (D₀.residuePalette.coefficientExtend lift) word 0 (orderedProductChart CJ CJ) A' → E * A' = E ∧ A' * E = E) ∧
        ∃ D : SplitExpectationModel (Fin q) E, (∀ a, D.multiplicity a = 1) ∧
          (∀ a b, D.size a = D.size b) ∧
          D.commutantChannel ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank word word 0 0 (orderedProductChart CJ CJ) (orderedProductChart CJ CJ) ∧
          ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : (Fin q) → ℂ) = if a = root then 1 else 0) ∧
            let T := successiveCablePassage W.operator W.operator
            let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
            (T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
                ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
              CheckerboardBlockProjections f ∧
              (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
              f ∈ (D₀.residuePalette.coefficientExtend lift).currentCodeMapBank (Fin.append word u') (Fin.append u' word) (Fin.append 0 p')
                (Fin.append p' 0) (orderedProductChart ((orderedProductChart CJ CJ) * D.uniformAtomChart root) A₀.chart)
                (orderedProductChart A₀.chart ((orderedProductChart CJ CJ) * D.uniformAtomChart root))) ∧
            f = SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root (inducedPassage W.operatorᴴ)ᴴ := by
  refine ⟨bothLegs_eq_inducedPassage_inverse W.blocks between, ?_⟩
  obtain ⟨L, lift, keep, conjugation, -, -, -, -, -, E, actual, least, D, one, size, placedQ, root, line,
    rest⟩ := corollary_13_8_colourWire_full D₀ entryPeriod positive periodic hadamard finite W
  exact ⟨L, lift, keep, conjugation, E, actual, least, D, one, size, placedQ, root, line, rest.1,
    restrict_inducedPassage_inverse W.blocks between D root⟩

end Colour

section EveryField

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)

/-- **Corollary 13.8 (the labels pass every wire the colour passes).** Let `𝒲` be given by framed
product tables whose entries are roots of unity of a common period. The conclusions (a) and (b) of
Corollary 13.8 hold for every label wire closed under conjugation, on any string with any degree
classes, with finitely many lines at four legs (`corollary_13_8_labelWire_full`) and, when the table is a Hadamard matrix, for the colour wire
of either side with finitely many lines at four legs (`corollary_13_8_colourWire_full`), and every
realisable passage of the wire through a wire `X`. -/
theorem corollary_13_8_everyField_full (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1) :
    (∀ {a : ℕ} {I : Type} [Fintype I] [DecidableEq I] (u : Fin a → Bool)
      (κ : Fin a → D₀.residuePalette.PortCurrent) (J : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ)
      {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {b' : ℕ} {u' : Fin b' → Bool}
      {p' : Fin b' → D₀.residuePalette.PortCurrent}
      {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}
      (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
      (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank u u κ κ J J)
      (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank u (Fin.append u u) κ
        (Fin.append κ κ) J (orderedProductChart J J))
      (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
        D₀.residuePalette.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
      (conjugate : ∀ Y, Y ∈ D₀.residuePalette.currentCodeMapBank (Fin.append u u) (Fin.append u u)
          (Fin.append κ κ) (Fin.append κ κ) (orderedProductChart J J) (orderedProductChart J J) →
        Y.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank (Fin.append u u) (Fin.append u u)
          (Fin.append κ κ) (Fin.append κ κ) (orderedProductChart J J) (orderedProductChart J J))
      (finite : FiniteLinesAt D₀.residuePalette (Fin.append u u) (Fin.append u u) (Fin.append κ κ)
        (Fin.append κ κ))
      (W : LabelWordPassage A₀ u κ J),
      type_of% (corollary_13_8_labelWire_full D₀ J entryPeriod positive periodic iso inhabited wire copy ones
        conjugate finite W)) ∧
    (∀ (hadamard : D₀.presentation.complexMatrix.IsHadamard) [Nonempty (Fin q)] {side : Bool}
      {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {b' : ℕ} {u' : Fin b' → Bool}
      {p' : Fin b' → D₀.residuePalette.PortCurrent}
      {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}
      (finite : FiniteLinesAt D₀.residuePalette (neutralChannelWord side) (neutralChannelWord side) 0 0)
      (W : LabelPacketPassage A₀ side (colourWireChart q side)),
      type_of% (corollary_13_8_colourWire_full D₀ entryPeriod positive periodic hadamard finite W)) :=
by
  refine ⟨?_, ?_⟩
  · intro a I _ _ u κ J X _ _ _ b' u' p' A₀ iso inhabited wire copy ones conjugate finite W
    exact corollary_13_8_labelWire_full D₀ J entryPeriod positive periodic iso inhabited wire copy ones
      conjugate finite W
  · intro hadamard _ side X _ _ _ b' u' p' A₀ finite W
    exact corollary_13_8_colourWire_full D₀ entryPeriod positive periodic hadamard finite W

/-- **Corollary 13.8 (the labels pass every wire the colour passes).** The printed statement: `corollary_13_8_everyField_full`. -/
alias corollary_13_8_everyField := corollary_13_8_everyField_full

/-- **Lemma 13.13 (the passage of the labels by its entries on the other wire).** For every passage
`h` of a label wire through a label wire between label wires, `T = (h ⊗ 1)(1 ⊗ h)` is the inverse of
the passage that `h^{-1}` induces. Let `𝒲` be given by framed product tables whose entries are roots
of unity of a common period. The conclusions of Lemma 13.13 hold for every label wire as in Corollary 13.8 (`labelWire_labelsEntries_labelWire_full`)
and, when the table is a Hadamard matrix, for the colour wire of either side
(`labelWire_labelsEntries_colourWire_full`), with finitely many lines at four legs, and every
realisable passage of the wire through a wire `X` between label wires. -/
theorem labelWire_labelsEntries_everyField_full (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1) :
    -- the first sentence: for any passage `h` between label wires, with no realisability
    (∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] (h : Matrix (X × I) (I × X) ℂ),
      CheckerboardBlockProjections h → CheckerboardBlockProjections hᴴ →
      successiveCablePassage h h = (inducedPassage hᴴ)ᴴ ∧
        successiveCablePassage h h * inducedPassage hᴴ = 1 ∧
        inducedPassage hᴴ * successiveCablePassage h h = 1) ∧
    (∀ {a : ℕ} {I : Type} [Fintype I] [DecidableEq I] (u : Fin a → Bool)
      (κ : Fin a → D₀.residuePalette.PortCurrent) (J : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ)
      {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {b' : ℕ} {u' : Fin b' → Bool}
      {p' : Fin b' → D₀.residuePalette.PortCurrent}
      {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}
      (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
      (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank u u κ κ J J)
      (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank u (Fin.append u u) κ
        (Fin.append κ κ) J (orderedProductChart J J))
      (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
        D₀.residuePalette.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
      (conjugate : ∀ Y, Y ∈ D₀.residuePalette.currentCodeMapBank (Fin.append u u) (Fin.append u u)
          (Fin.append κ κ) (Fin.append κ κ) (orderedProductChart J J) (orderedProductChart J J) →
        Y.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank (Fin.append u u) (Fin.append u u)
          (Fin.append κ κ) (Fin.append κ κ) (orderedProductChart J J) (orderedProductChart J J))
      (finite : FiniteLinesAt D₀.residuePalette (Fin.append u u) (Fin.append u u) (Fin.append κ κ)
        (Fin.append κ κ))
      (W : LabelWordPassage A₀ u κ J) (between : CheckerboardBlockProjections W.operatorᴴ),
      type_of% (labelWire_labelsEntries_labelWire_full D₀ J entryPeriod positive periodic iso inhabited wire
        copy ones conjugate finite W between)) ∧
    (∀ (hadamard : D₀.presentation.complexMatrix.IsHadamard) [Nonempty (Fin q)] {side : Bool}
      {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {b' : ℕ} {u' : Fin b' → Bool}
      {p' : Fin b' → D₀.residuePalette.PortCurrent}
      {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' p' X}
      (finite : FiniteLinesAt D₀.residuePalette (neutralChannelWord side) (neutralChannelWord side) 0 0)
      (W : LabelPacketPassage A₀ side (colourWireChart q side))
      (between : CheckerboardBlockProjections W.operatorᴴ),
      type_of% (labelWire_labelsEntries_colourWire_full D₀ entryPeriod positive periodic hadamard finite W
        between)) :=
by
  refine ⟨fun h blocks between => bothLegs_eq_inducedPassage_inverse blocks between, ?_, ?_⟩
  · intro a I _ _ u κ J X _ _ _ b' u' p' A₀ iso inhabited wire copy ones conjugate finite W between
    exact labelWire_labelsEntries_labelWire_full D₀ J entryPeriod positive periodic iso inhabited wire copy
      ones conjugate finite W between
  · intro hadamard _ side X _ _ _ b' u' p' A₀ finite W between
    exact labelWire_labelsEntries_colourWire_full D₀ entryPeriod positive periodic hadamard finite W
      between

/-- **Lemma 13.13 (the passage of the labels by its entries on the other wire).** The printed statement: `labelWire_labelsEntries_everyField_full`. -/
alias labelWire_labelsEntries_everyField := labelWire_labelsEntries_everyField_full

end EveryField

end SymPlGH.TwoSorted
