module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentHostPassC
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSelectorCore
public import SymPlGH.Evaluation.Odd.Record.PlaceImageLifts
public import SymPlGH.Evaluation.Odd.Record.FramePieceCountsOrth
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartThree
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotPieceCentreReading
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The centre as a left multiplier on the pinned comparison-code factor of a slot piece (Lemma 15.17)

See Lemmas 15.17 and 13.19.

On the bent datum of extended readers, the lifted factors of a slot piece are right multiplications by the images at
their places (`ResolvedChargedData.liftedPlace_cases`: the images of the points of the sort at a slot, or zero at a
place of another sort). Every left multiplication by a complex vector lies in the complex span of the left
multiplications of the bent datum (`RecordDatum.leftMulM_mem_span_leftMulC`). If the place cut of the centre on the
old three-place product is `(G ⊗ 1)` times it, with `G = Σ_β G_β E_β` passing the pair passage of the left shore,
then the uncut centre chart acts on the pinned factor `X` as `(G ⊗ 1) X`, `G` lies in the span of the left
multiplications, and its right cut through the four wire pairs of the host is `G ⊗ 1`
(`ResolvedChargedData.bentSelector_of_blockSum`); if one of the factors vanishes, `G = 0` does
(`ResolvedChargedData.bentSelector_of_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open scoped Kronecker

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- **A left multiplication by a complex vector lies in the complex span of the left multiplications**, when the
product of the datum reads as `m` in `ℂ`. -/
theorem leftMulM_mem_span_leftMulC {m : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b)) (v : R.Reg → ℂ) :
    leftMulM m v ∈ Submodule.span ℂ (Set.range R.leftMulC) := by
  have e : leftMulM m v = ∑ t, v t • R.leftMulC (Pi.single t 1) := by
    ext i b
    simp only [leftMulM, leftMulC, leftMul, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t (fun u _ hu => by simp [hu]) (by simp)]
    simp [hm, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **The right cut of `0` is `0`.** -/
theorem rightCutMat_zero {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    (P : RefPassage Λ Y ℂ) : rightCutMat P 0 = (0 : Matrix Λ Λ ℂ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  simp [rightCutMat]

end RecordDatum

namespace ResolvedChargedData

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
  (E : X.ExtendedReaders)

open scoped Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_2

/-- **The lifted factor at a place** (Lemma 13.19): the right multiplication by a lift of the images of the points of a
sort at a place is the right multiplication by the images at a slot of that sort, or zero at a place of another
sort. -/
theorem liftedPlace_cases (s : Bool ⊕ (openedNewCodes Dt L).τ) (j : Cd.PlaceQ)
    (y : ((openedNewCodes Dt L).family.code s).H → (Rb).Reg → X.L.K)
    (hy : ∀ h t, X.L.complexEmbedding (y h t) = R'.image ⟨s, h⟩ j t ()) :
    (∃ i : Fin (X.base.slots s), ∀ h, ((Rb).rightMul ((Rb).prod (Rb).unit (y h))).map X.L.complexEmbedding =
        rightMulM X.mB (R'.copyImage s i h)) ∨
      ∀ h, ((Rb).rightMul ((Rb).prod (Rb).unit (y h))).map X.L.complexEmbedding = 0 := by
  have hm : ∀ i a b, X.L.complexEmbedding ((Rb).mul i (a, b)) = X.mB i (a, b) := fun i a b => X.emb_mul_eq i a b
  obtain ⟨s', p⟩ := j
  by_cases hs : s = s'
  · subst hs
    refine Or.inl ⟨Fintype.equivFin _ p, fun h => ?_⟩
    refine RecordDatum.rightMul_unit_map_eq_rightMulM (lawsb) hm (y h) _ fun t => (hy h t).trans ?_
    change _ = R'.image ⟨s, h⟩ ⟨s, (Fintype.equivFin _).symm (Fintype.equivFin _ p)⟩ t ()
    rw [Equiv.symm_apply_apply]
  · refine Or.inr fun h => ?_
    have e := RecordDatum.rightMul_unit_map_eq_rightMulM (lawsb) hm (y h) (fun _ => 0) fun t =>
      (hy h t).trans (by rw [R'.image_ne ⟨s, h⟩ ⟨s', p⟩ hs]; rfl)
    refine e.trans ?_
    ext i b
    simp [rightMulM]

/-- **A central left multiplication of the bent datum is the right multiplication by the element**, read in `ℂ`. -/
theorem leftMulC_eq_rightMulM_of_central {c₀ : (Rb).Reg → X.L.K} (hcen : (Rb).IsCentral c₀) :
    (Rb).leftMulC c₀ = rightMulM X.mB (fun t => X.L.complexEmbedding (c₀ t)) := by
  have hm : ∀ i a b, X.L.complexEmbedding ((Rb).mul i (a, b)) = X.mB i (a, b) := fun i a b => X.emb_mul_eq i a b
  have e : (Rb).leftMulC c₀ = ((Rb).rightMul c₀).map X.L.complexEmbedding :=
    congrArg (fun M => M.map X.L.complexEmbedding) hcen
  have e2 : (Rb).rightMul ((Rb).prod (Rb).unit c₀) = (Rb).rightMul c₀ := by
    rw [RecordDatum.prod_unit_left' _ (lawsb) c₀]
  refine e.trans ?_
  rw [← e2]
  exact RecordDatum.rightMul_unit_map_eq_rightMulM (lawsb) hm c₀ _ fun _ => rfl

omit E in
/-- **A block sum commutes with every right multiplication** (the block units are left multiplications). -/
theorem rightMulM_comm_blockSum (v : Fin X.base.rdim → ℂ) (Gs : Fin X.refUnits.blocks → ℂ) :
    rightMulM X.mB v * ∑ β, Gs β • X.blockE β = (∑ β, Gs β • X.blockE β) * rightMulM X.mB v := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, blockE_eq_leftMulM]
  exact congrArg (Gs β • ·) (leftMulM_rightMulM_comm_of_assoc X.mB X.mB_assoc _ v).symm

/-- **A block sum lies in the complex span of the left multiplications of the bent datum.** -/
theorem blockSum_mem_span_leftMulC (Gs : Fin X.refUnits.blocks → ℂ) :
    (∑ β, Gs β • X.blockE β) ∈ Submodule.span ℂ (Set.range (Rb).leftMulC) := by
  have hm : ∀ i a b, X.L.complexEmbedding ((Rb).mul i (a, b)) = X.mB i (a, b) := fun i a b => X.emb_mul_eq i a b
  refine Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ ?_
  have e := RecordDatum.leftMulM_mem_span_leftMulC hm (ComplexRecordData.blockUnit (C := X.complexDataK) X.refUnits β)
  have hb := blockE_eq_leftMulM (X := X) β
  exact hb ▸ e

/-- **The block sum commutes with a central left multiplication of the bent datum.** -/
theorem leftMulC_comm_blockSum {c₀ : (Rb).Reg → X.L.K} (hcen : (Rb).IsCentral c₀) (Gs : Fin X.refUnits.blocks → ℂ) :
    HMul.hMul (α := Matrix (Rb).Reg (Rb).Reg ℂ) (β := Matrix (Rb).Reg (Rb).Reg ℂ) ((Rb).leftMulC c₀)
        (∑ β, Gs β • X.blockE β) =
      HMul.hMul (α := Matrix (Rb).Reg (Rb).Reg ℂ) (β := Matrix (Rb).Reg (Rb).Reg ℂ) (∑ β, Gs β • X.blockE β)
        ((Rb).leftMulC c₀) := by
  have e := leftMulC_eq_rightMulM_of_central E hcen
  have h := rightMulM_comm_blockSum (X := X) (fun t => X.L.complexEmbedding (c₀ t)) Gs
  rw [e]
  exact h

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
