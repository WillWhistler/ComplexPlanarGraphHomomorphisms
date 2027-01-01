module

public import SymPlGH.Even.Direct.Typed.TypedCodeProbes
public import SymPlGH.Even.Direct.OppositeProbeRoot
public import SymPlGH.Problem.Native.NativeReferenceResidual

/-!
# The opposite passages of the maximal codes are the same at every source

See Lemma 14.24: the same proof applies to two crossings of a pointed code with a COPY strand, using the
coefficient matrices on the pointed code and evaluating every diagonal at its vacuum atom, provided the crossings have
the point flip; applied to the opposite crossings of `Q_s`, where the vacuum point passes the whole strand, it shows
that these too are independent of the source.

A probe placement of a code through a strand is a placed unitary exchange of the code cut with the host cut of the
strand (`NativeProbePlacement.unitaryPlacement`), with both unit flips (`NativeProbePlacement.exchangeUnits`). Two
probe placements of one code through one strand whose passages carry the vacuum atom past the strand literally are
equal (`NativeProbePlacement.passage_eq_of_root`): the cofacial rigidity at whole finite type
(`NativeProbeExchange.UnitaryPlacement.eq_of_cofacialPlacedAnchors`), anchored at the vacuum atom. So the opposite
passage of `Q_R` through `A_L` and that of `Q_L` through `A_R` do not depend on the source (`codeStrandL_right_eq`,
`codeStrandR_left_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeProbePlacement

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

/-- **The unit flips of a probe passage** (Lemma 13.4): summed over the code input the passage is the identity on
the strand, and the unit of the strand passes it. -/
theorem exchangeUnits (V : NativeProbePlacement R colour embed side probe J) : ProbeExchangeUnits V.passage where
  first u v w := by
    have h := congrFun₂ (V.probeUnit v) u w
    simpa only [Matrix.sum_apply, passageBlock, Matrix.one_apply] using h
  second u v a := by
    have h := congrFun (V.hostUnit v a) u
    by_cases e : v = a
    · simpa [Matrix.mulVec, dotProduct, passageBlock, e] using h
    · simpa [Matrix.mulVec, dotProduct, passageBlock, e] using h

/-- **A probe placement is a placed unitary exchange of the code with the host of the strand.** -/
def unitaryPlacement (V : NativeProbePlacement R colour embed side probe J) :
    NativeProbeExchange.UnitaryPlacement R embed probe (fun _ : Fin 1 => side) J
      (physicalPinChart (singleHostNumbering colour)) :=
  ⟨V.passage, V.iso, V.coiso, V.exchangeUnits, V.placement, V.placementScale, V.placementLive, V.placementRead⟩

/-- The column of a passage at the vacuum atom, when the vacuum atom passes the strand literally. -/
theorem passage_mulVec_root (V : NativeProbePlacement R colour embed side probe J) (root : D)
    (hV : ∀ g, passageBlock V.passage g root = if g = root then 1 else 0) (d : I) :
    V.passage *ᵥ Pi.single (root, d) 1 = Pi.single (d, root) 1 := by
  funext ⟨u, g⟩
  have h := congrFun₂ (hV g) u d
  simp only [passageBlock] at h
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [h]
  by_cases hg : g = root
  · subst hg
    by_cases hu : u = d
    · subst hu
      simp
    · simp [hu, Matrix.one_apply_ne hu]
  · simp [hg]

/-- **Two probe placements of one code through one strand that carry the vacuum atom past the strand literally are
equal** (Corollary 13.8, the pointed uniqueness; Lemma 13.12): the cofacial rigidity at whole finite type, anchored at
the vacuum atom. -/
theorem passage_eq_of_root [Nonempty I] [Nonempty D] (V W : NativeProbePlacement R colour embed side probe J)
    (root : D) (hV : ∀ g, passageBlock V.passage g root = if g = root then 1 else 0)
    (hW : ∀ g, passageBlock W.passage g root = if g = root then 1 else 0)
    {side' : Bool} {colour' : I ↪ (Fin l ⊕ Fin r)} (control : CheckerboardEncoderControl R side' colour' embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append probe probe)
      (Fin.append probe probe))).Finite) :
    V.passage = W.passage :=
  (V.unitaryPlacement.eq_of_cofacialPlacedAnchors W.unitaryPlacement V.chartIso (physicalPinChart_isometry _)
    V.reversedWord V.chartDual V.copy V.copyScale V.copyLive V.copyRead control.mirror control.conjugate
    control.compatible control.edge control.left control.right finite (fun _ => root)
    fun d => (V.passage_mulVec_root root hV d).trans (W.passage_mulVec_root root hW d).symm).1

end SymPlGH.TwoSorted.NativeProbePlacement

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

include fixed finite in
/-- **The opposite passage of `Q_L` through `A_R` is the same at every source** (Lemmas 14.13 and 14.24). -/
theorem codeStrandR_left_eq (a b : NativeSourceUnit period phasePeriod) :
    codeStrandR D DL DR C a .left = codeStrandR D DL DR C b .left := by
  obtain ⟨lRoot, -, -, lRead, -, -⟩ := D.exists_originalBankRootCoefficients DL DR C fixed
  obtain ⟨VL, -, -⟩ := DL.exists_originalOwnCodeProbe lRoot lRead
  obtain ⟨Ta, ha, fa⟩ := DL.exists_pointedOppositeCodeProbe DR.control
    ((C.source DL.control a).mirrorSource DL.control) VL
  obtain ⟨Tb, hb, fb⟩ := DL.exists_pointedOppositeCodeProbe DR.control
    ((C.source DL.control b).mirrorSource DL.control) VL
  have : Nonempty (Fin L.split.blockCount) := ⟨DL.root⟩
  have e := Ta.passage_eq_of_root Tb DL.root fa fb DR.control (finite _ _)
  rw [ha, hb] at e
  exact e

include fixed finite in
/-- **The opposite passage of `Q_R` through `A_L` is the same at every source** (Lemmas 14.13 and 14.24). -/
theorem codeStrandL_right_eq (a b : NativeSourceUnit period phasePeriod) :
    codeStrandL D DL DR C a .right = codeStrandL D DL DR C b .right := by
  obtain ⟨-, rRoot, -, -, rRead, -⟩ := D.exists_originalBankRootCoefficients DL DR C fixed
  obtain ⟨VR, -, -⟩ := DR.exists_originalOwnCodeProbe rRoot rRead
  obtain ⟨Ta, ha, fa⟩ := DR.exists_pointedOppositeCodeProbe DL.control (C.source DL.control a) VR
  obtain ⟨Tb, hb, fb⟩ := DR.exists_pointedOppositeCodeProbe DL.control (C.source DL.control b) VR
  have : Nonempty (Fin T.split.blockCount) := ⟨DR.root⟩
  have e := Ta.passage_eq_of_root Tb DR.root fa fb DL.control (finite _ _)
  rw [ha, hb] at e
  exact e

end SymPlGH.Record.Direct
