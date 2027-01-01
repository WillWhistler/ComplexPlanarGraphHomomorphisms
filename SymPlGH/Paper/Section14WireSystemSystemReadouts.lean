module

public import SymPlGH.Paper.Section14WireSystemReadouts
public import SymPlGH.Paper.Section14WireSystemBaseVectorsSystem

/-!
# The listed readouts of the system of Lemma 14.13 are realisable (Section 14.4, law (B6))

A listed readout `k` on a string `ℤ` is a linear form on `ℤ`; it is realisable when the map `x ↦ k_x` from the
colour wire of its side is realisable into the dual frame of `ℤ`. For the system of the datum:

* the unit readout, the vector `𝟙` of the colour wire read as a form (`unit_scaled`);
* the diagonal of a displacement wire `𝕄_i` of Step 4 on `𝕄_i`, the map `x ↦ (X_g(x, x))_g` into `𝕄_i^∨`
  (`diag_scaled`);
* the diagonal on `𝕄_i^∨`, the map `x ↦ (conj X_g(x, x))_g` into `𝕄_i` (`conjDiag_scaled`), read on `𝕄_i^{∨∨}`
  (`dualDiag_scaled`).

`systemReadL_scaled`, `systemReadR_scaled`: every listed readout of either side is realisable, given that the
readouts `k_f` of the weights are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.LabelWiresFiveWires SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsSystemHolds SymPlGH.Paper.StepsEntranceBoxes SymPlGH.Paper.StepsSquareRange

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The unit readout is realisable**: the form `𝟙` on the colour wire, as a map from the colour wire to the dual
of the empty string. -/
theorem unit_scaled [Nonempty (Fin q)] {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
      D.presentation.field.complexEmbedding) :
    (Matrix.of fun (_ : Unit) (_ : Fin q) => (1 : ℂ)) ∈ ScaledBank D.residuePalette (controlCWire D c).word
      (emptyCWire D lc).dual.word (controlCWire D c).cur (emptyCWire D lc).dual.cur (controlCWire D c).chart
      (emptyCWire D lc).dual.chart := by
  have ones := controlWire_ones_current D c
  have adj := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible ones
  have hB : (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ))ᴴ ∈ D.residuePalette.currentCodeMapBank
      (fun _ => side) (emptyCWire D lc).word (fun _ => 0) (emptyCWire D lc).cur
      (physicalPinChart (singleHostNumbering colour)) (emptyCWire D lc).chart := by
    exact adj
  have h := bank_dualLeg c (pin_real colour) (emptyCWire D lc) hB
  have e : ((Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ))ᴴ).map star =
      Matrix.of fun (_ : Unit) (_ : Fin q) => (1 : ℂ) := by
    ext; simp
  rw [e, neg_zero] at h
  exact ScaledBank.of_current h

/-- **The diagonal on the dual, read on the double dual**: the map `x ↦ (conj X_g(x, x))_g` from the colour wire to
`𝕄^{∨∨}`. -/
theorem dualDiag_scaled [Nonempty (Fin q)] {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding) {r d : ℕ}
    [NeZero r] {A : SideAlgebra (Fin q) r d} (N : DisplacementWire A)
    (proj : RealisableOnMatrices (controlWire D c) (dispProj N)) :
    conjDiagMat N ∈ ScaledBank D.residuePalette (controlCWire D c).word
      (dispFrameC (controlWire D c) N proj).dual.dual.word (controlCWire D c).cur
      (dispFrameC (controlWire D c) N proj).dual.dual.cur (controlCWire D c).chart
      (dispFrameC (controlWire D c) N proj).dual.dual.chart := by
  have h := ScaledBank.series (dispFrameC (controlWire D c) N proj).iso (conjDiag_scaled c N proj)
    (ScaledBank.of_current (realisableC_toDualDual (dispFrameC (controlWire D c) N proj)))
  rwa [Matrix.one_mul] at h

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {Q : SquareClasses (blockMatrix D) Cl} {WL WR : Type}
  [Fintype WL] [Fintype WR] {jL : WL → ℕ} {jR : WR → ℕ} {I : SystemInputs (blockMatrix D) Q jL jR}
  (F : FrameInputs D I)

/-- **The listed readouts of the left side are realisable**, given those of the weights. -/
theorem systemReadL_scaled [Nonempty (Fin q)]
    (kf : ∀ w, readMat (leftSide I.system) (some (Sum.inl w)) ∈ ScaledBank D.residuePalette
      (controlCWire D F.lc).word
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str (some (Sum.inl w)))))).word
      (controlCWire D F.lc).cur
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str (some (Sum.inl w)))))).cur
      (controlCWire D F.lc).chart
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str (some (Sum.inl w)))))).chart) :
    ∀ k, readMat (leftSide I.system) k ∈ ScaledBank D.residuePalette (controlCWire D F.lc).word
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str k)))).word (controlCWire D F.lc).cur
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str k)))).cur (controlCWire D F.lc).chart
      (Str.frame (framing F) F.lc (.dual (.lst ((leftSide I.system).str k)))).chart
  | none => unit_scaled F.lc F.lc
  | some (Sum.inl w) => kf w
  | some (Sum.inr (Sum.inl i)) => diag_scaled F.lc (I.DL i) (F.projDL i)
  | some (Sum.inr (Sum.inr i)) => dualDiag_scaled F.lc (I.DL i) (F.projDL i)

/-- **The listed readouts of the right side are realisable**, given those of the weights. -/
theorem systemReadR_scaled [Nonempty (Fin q)]
    (kf : ∀ w, readMat (rightSide I.system) (some (Sum.inl w)) ∈ ScaledBank D.residuePalette
      (controlCWire D F.lcR).word
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str (some (Sum.inl w)))))).word
      (controlCWire D F.lcR).cur
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str (some (Sum.inl w)))))).cur
      (controlCWire D F.lcR).chart
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str (some (Sum.inl w)))))).chart) :
    ∀ k, readMat (rightSide I.system) k ∈ ScaledBank D.residuePalette (controlCWire D F.lcR).word
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str k)))).word (controlCWire D F.lcR).cur
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str k)))).cur (controlCWire D F.lcR).chart
      (Str.frame (framing F) F.lc (.dual (.lst ((rightSide I.system).str k)))).chart
  | none => unit_scaled F.lcR F.lc
  | some (Sum.inl w) => kf w
  | some (Sum.inr (Sum.inl i)) => diag_scaled F.lcR (I.DR i) (F.projDR i)
  | some (Sum.inr (Sum.inr i)) => dualDiag_scaled F.lcR (I.DR i) (F.projDR i)

end SymPlGH.Paper.StepsSystemBV
