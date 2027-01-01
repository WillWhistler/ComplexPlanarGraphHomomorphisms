module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Codes.PinCutBlocks
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pin blocks of the identity of a word of the cell as cut projections (Lemma 15.17)

Lemma 15.17 (the reading at the last pair of slots), Section 15 (the probe is
the two-sided cut `C = e F_A(V) F_A(V)ᵛ e`), Section 15 (the probes realized through the cut wire).

At the cell of a support pair (`RNatCell`), for a word `U` over the alphabet of the cell:

* `cellIdBlock U τ`: the block at the pin `τ` of the reading of the identity of `U`, the reading of the range
  projection of its realization; it is a self-adjoint idempotent (`cellIdBlock_idem`, `cellIdBlock_herm`);
* `cellReadBlock g τ`: the block at `τ` of the reading of a map `g`; blocks of composites are products of blocks
  (`cellReadBlock_comp`);
* **every actual endomorphism of `U` has its blocks on the blocks of the identity** (`cellReadBlocks_cutBlocks`), and
  every actual map into or out of `U` is fixed by them (`cellIdBlock_mul_readBlock`,
  `cellReadBlock_mul_idBlock`); so once
  the blocks of the identity are pairwise orthogonal (`cellPinCuts_of_orth`) the readings of the endomorphisms of `U`
  at all pins are the cuts of one matrix (`Codes.cutBlocks_eq_pinSum_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.AWY Notation.CRY

/-- **The block at a pin of the reading of a map** of words of the cell. -/
abbrev cellReadBlock {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (τ : oneSlotPt S) :=
  pointBlock τ (pairReadAll Y g)

/-- **The block at a pin of the reading of the identity of a word**: the reading of the range projection of its
realization at that pin. -/
abbrev cellIdBlock (U : Detectors.Alpha.AWords (LObjY)) (τ : oneSlotPt S) := Y.cellReadBlock (𝟙 U) τ

/-- **Blocks of composites of actual maps are products of blocks.** -/
theorem cellReadBlock_comp {U V W : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} {g : V ⟶ W}
    (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual) (τ : oneSlotPt S) :
    Y.cellReadBlock (f ≫ g) τ = Y.cellReadBlock g τ * Y.cellReadBlock f τ := by
  have h := pairReadAll_comp Y hf hg
  have hr : RowCut τ (pairReadAll Y g) := fun a x b hx => pairReadAll_pinDiag Y hg (Ne.symm hx) a b
  unfold cellReadBlock
  rw [h]
  exact pointBlock_mul_of_rowCut hr _

/-- The reading of the identity is self-adjoint. -/
theorem pairReadAll_id_herm (U : Detectors.Alpha.AWords (LObjY)) :
    (pairReadAll Y (𝟙 U))ᴴ = pairReadAll Y (𝟙 U) := by
  have ha := cellLastRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    (g := 𝟙 U) ((EActY).id_mem _)
  rw [(AWY).adjoint_id] at ha
  have hs := congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) ha
  exact (Matrix.conjTranspose_submatrix _ _ _).trans hs.symm

/-- **The block of the identity is self-adjoint.** -/
theorem cellIdBlock_herm (U : Detectors.Alpha.AWords (LObjY)) (τ : oneSlotPt S) :
    (Y.cellIdBlock U τ)ᴴ = Y.cellIdBlock U τ := by
  unfold cellIdBlock cellReadBlock
  rw [← pointBlock_conjTranspose, pairReadAll_id_herm]

/-- **The block of the identity is idempotent.** -/
theorem cellIdBlock_idem (U : Detectors.Alpha.AWords (LObjY)) (τ : oneSlotPt S) :
    Y.cellIdBlock U τ * Y.cellIdBlock U τ = Y.cellIdBlock U τ := by
  have h := Y.cellReadBlock_comp (f := 𝟙 U) (g := 𝟙 U) ((EActY).id_mem _) ((EActY).id_mem _) τ
  rw [Category.comp_id] at h
  exact h.symm

/-- **An actual map into a word is fixed on the left by the blocks of its identity.** -/
theorem cellIdBlock_mul_readBlock {V U : Detectors.Alpha.AWords (LObjY)} {f : V ⟶ U} (hf : f.hom ∈ (EActY).actual)
    (τ : oneSlotPt S) : Y.cellIdBlock U τ * Y.cellReadBlock f τ = Y.cellReadBlock f τ := by
  have h := Y.cellReadBlock_comp (g := 𝟙 U) hf ((EActY).id_mem _) τ
  rw [Category.comp_id] at h
  exact h.symm

/-- **An actual map out of a word is fixed on the right by the blocks of its identity.** -/
theorem cellReadBlock_mul_idBlock {U W : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ W} (hf : f.hom ∈ (EActY).actual)
    (τ : oneSlotPt S) : Y.cellReadBlock f τ * Y.cellIdBlock U τ = Y.cellReadBlock f τ := by
  have h := Y.cellReadBlock_comp (f := 𝟙 U) ((EActY).id_mem _) hf τ
  rw [Category.id_comp] at h
  exact h.symm

/-- **The blocks of the identity are pin cuts once pairwise orthogonal.** -/
theorem cellPinCuts_of_orth (U : Detectors.Alpha.AWords (LObjY))
    (horth : ∀ τ τ', τ ≠ τ' → Y.cellIdBlock U τ * Y.cellIdBlock U τ' = 0) : PinCuts (Y.cellIdBlock U) :=
  ⟨Y.cellIdBlock_idem U, Y.cellIdBlock_herm U, horth⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
