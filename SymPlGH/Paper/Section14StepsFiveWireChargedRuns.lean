module

public import SymPlGH.Paper.Section14StepsFiveWireCharged

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 14.14 for wires with charged legs

The colour wires of the two sides, with their neutral legs, as charged wires (`controlCWire`), their copying
tensors and the passage of `C^{∘a}` between them at the prescribed (zero) currents; and Lemma 14.14 for a
charged wire (`runsFrom_of_realisableC`): the lemma on five wires at the prescribed currents
(`probeHalfBraid_of_currentHost`) gives (14.host), and the matched vectors give (14.yb).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.TwoSorted.FieldReaderCycle
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)

theorem zeroPair' :
    Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) (0 : Fin 1 → D.residuePalette.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

/-- **The colour wire of a side** as a charged wire, with its neutral leg. -/
def controlCWire {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) : ChargedWire D (Fin q) where
  len := 1
  word := site[side]
  cur := 0
  chart := physicalPinChart (singleHostNumbering colour)
  iso := physicalPinChart_isometry _
  unit := ⟨c.wire, (c.wireScale : D.presentation.field.K), c.wireScale.ne_zero, by
    simpa only [Matrix.mul_one] using c.table_map_wireProjection⟩

theorem controlCWire_self {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (controlCWire D c).word ∘ Fin.rev = (controlCWire D c).word ∧ (controlCWire D c).dualCur = (controlCWire D c).cur ∧
      reverseDualProbeChart (controlCWire D c).chart = (controlCWire D c).chart := by
  refine ⟨rfl, ?_, ?_⟩
  · funext i; simp [ChargedWire.dualCur, controlCWire]; rfl
  · exact reverseDualProbeChart_oneSite _ fun p i => by
      simp only [controlCWire, physicalPinChart, Matrix.of_apply]
      split_ifs <;> simp

theorem controlCWire_copy {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    coordinateCopy (C := Fin q) ∈ D.residuePalette.currentCodeMapBank site[side] (Fin.append site[side] site[side])
      (0 : Fin 1 → D.residuePalette.PortCurrent) (Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0)
      (physicalPinChart (singleHostNumbering colour))
      (orderedProductChart (physicalPinChart (singleHostNumbering colour)) (physicalPinChart (singleHostNumbering colour))) :=
  ⟨c.paidHostCopy.placed,
    (c.paidHostCopy.scale : D.presentation.field.K), c.paidHostCopy.scale.ne_zero, by
      rw [c.paidHostCopy.read]
      simp [NativePacketCut.multiplier, CheckerboardEncoderControl.hostPacketCut, NativePacketCut.tensor]⟩

/-- **Lemma 14.14 (Step 1), for wires with charged legs.** Let the datum have finite type at the five wires
`A, B, X ⊗ X^∨, B, A` (the colour wires of the right and the left side and the matrices of `X`, at their
currents), and let `X` be a charged wire with realisable passages `L`, `R` of the left and the right colour
(arrays of orthogonal projections with sum `1` in every row and column). Let `a` be prime to the order of
the entries, and `b` an integer. If there are vectors `p_z` matched at the left colours `z` and `q_ŷ`
matched at the right colours `ŷ`, with `⟨q_ŷ, p_z⟩ ≠ 0` and (14.calib), then `X` runs from `a` to `b`. -/
theorem runsFrom_of_realisableC (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : (blockMatrix D).IsHadamard)
    {X : Type} [Fintype X] [DecidableEq X] (W : ChargedWire D X) {fL fR : Matrix (X × Fin q) (Fin q × X) ℂ}
    (hL : RealisablePassageC (controlCWire D lc) W fL) (bL : CheckerboardBlockProjections fL)
    (hR : RealisablePassageC (controlCWire D rc) W fR) (bR : CheckerboardBlockProjections fR)
    {a b : ℤ} (ha : a.natAbs.Coprime phasePeriod) {p qv : Fin q → X → ℂ}
    (mp : ∀ z, Matched (passageBlock fL) (p z) z) (mq : ∀ yh, Matched (passageBlock fR) (qv yh) yh)
    (live : ∀ z yh, star (qv yh) ⬝ᵥ p z ≠ 0)
    (calib : Calibrated (blockMatrix D) a b (passageBlock fL) (passageBlock fR) p qv)
    (finite : FiniteAt D (fiveRailWord site[true] site[false] W.matrices.word)) :
    RunsFrom (blockMatrix D) (passageBlock fL) (passageBlock fR) a b := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · intro z yh y x; ext i; exact isEmptyElim i
  refine runsFrom_of_matched ?_ (fun i j => bR.hermitian i j) mp mq live calib
  apply fiveWireHost_of_probeHalfBraid
  obtain ⟨u, hu⟩ := exists_sourceUnit D periodPositive dvd torsion ha
  let src := placedNativeSourceUnit lc positive phasePositive leftDivides rightDivides torsion phaseTorsion
    hadamard u
  have hm : src.matrix = pw (blockMatrix D) a := hu
  rw [crossing_eq, ← hm]
  have hadS : src.matrix.IsHadamard := src.hadamard
  obtain ⟨ci, cc⟩ := checkerboardSourceCrossing_unitary hadS
  have blocksC := checkerboardSourceCrossing_blocks hadS
  have blocksC' := checkerboardSourceCrossing_blocks hadS.transpose
  have copyCA := (matrixPassNatural_copyProduct_iff _).mpr blocksC.rowProduct
  have copyCB : MatrixPassNatural (successiveCablePassage (secondProbeExchange (checkerboardSourceCrossing src.matrix))
      (secondProbeExchange (checkerboardSourceCrossing src.matrix))) (secondProbeExchange (checkerboardSourceCrossing src.matrix))
      (coordinateCopy (C := Fin q))ᴴ := by
    rw [secondProbeExchange_checkerboardSourceCrossing]
    exact (matrixPassNatural_copyProduct_iff _).mpr blocksC'.rowProduct
  have bU := induced_blocks bR
  have bV := induced_blocks bL
  have nativeC : checkerboardSourceCrossing src.matrix ∈ D.residuePalette.currentCodeMapBank
      (Fin.append site[true] site[false]) (Fin.append site[false] site[true])
      (Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0) (Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) 0)
      (orderedProductChart (physicalPinChart (singleHostNumbering (rightCarryColour q q)))
        (physicalPinChart (singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q))))
      (orderedProductChart (physicalPinChart (singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q)))
        (physicalPinChart (singleHostNumbering (rightCarryColour q q)))) :=
    ⟨src.placed.castWordsAndCurrents rfl rfl (zeroPair' D).symm (zeroPair' D).symm,
      (src.scale : D.presentation.field.K), src.scale.ne_zero, by
        rw [table_castWordsAndCurrents]
        exact src.read⟩
  obtain ⟨sw, sc, sh⟩ := controlCWire_self D rc
  obtain ⟨lw, lcur, lch⟩ := controlCWire_self D lc
  exact ResiduePalette.probeHalfBraid_of_currentHost D.residuePalette (controlCWire D rc).iso
    (controlCWire D lc).iso W.matrices.iso
    (checkerboardSourceCrossing src.matrix) (inducedPass (passageBlock fR)) (inducedPass (passageBlock fL))
    ci cc (blocks_unitary bU).1 (blocks_unitary bV).1 copyCA copyCB
    ((matrixPassNatural_copyProduct_iff _).mpr bU.rowProduct)
    ((matrixPassNatural_copyProduct_iff _).mpr bV.rowProduct)
    (checkerboardSourceCrossing_exchangeUnits hadS) (vec (1 : Matrix X X ℂ))
    (by
      obtain ⟨ξ⟩ := hX
      intro h
      have := congrFun h (ξ, ξ)
      simp [vec] at this)
    (induced_one bR) (induced_one bL) nativeC
    (realisablePassageC_induced sw sc sh hR) (realisablePassageC_induced lw lcur lch hL)
    (controlCWire_copy D rc) (controlCWire_copy D lc) (controlCWire D rc).unit (controlCWire D lc).unit
    W.matrices.unit lc.mirror lc.edge lc.left lc.right lc.conjugate lc.compatible finite

end SymPlGH.Paper.StepsFiveWire
