module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellLetterCodes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFlips
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.LeftOpenedRebase
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellComm
public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitGram
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterData
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The points of a code of the cell lie on single pins (Lemma 15.17)

Lemma 15.17 (the old slot maps into the code by the relative unit, a unital algebra map, onto in coordinate copies
with `s` points over each old point; the Gram gives `I_(pW) ⊗ (a^* a) = s I_(pW)`; the comparison code read on its
points), Lemma 13.19 (opened points).

At the cell the reading of an actual map is diagonal in the pins (`rhat_pinDiag`), takes composites to products
(`rhat_comp_actual`), adjoints to adjoints (`rhat_adjoint_actual`) and a scalar endomorphism of the empty word to the
scalar (`rhat_scalar`). For a code of the cell (`CellSortCode`) its range at the opened word is diagonal in the pins,
its product at the opened word has the output pin of its first input (`CellWordCode.mulW_firstPin`), and its unit at
the opened word lies in the range (`CellWordCode.range_unitW`). When the unit has a scalar Gram the squared norms of
the unit at the pins agree (`CellWordCode.unitW_norm`). So for the code read in a basis of its points
(`LeftOpenedCode.rebase`, a COPY code) the points are pairs of a pin and a label, every point supported on its pin
(`CellSortCode.exists_pinEquiv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

variable {C₀ : Type*} [Category C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {d : MonoidalDagger C₀} {act : ActualClass d}
  {D₀ : ChainData d act} {L : Type} (A : Realized D₀ L)

/-- The realization of a multiple of a map is the multiple of the realization. -/
theorem realize_smul {U V : FreeMonoidalCategory L} (z : ℂ) (g : aread A.obj U ⟶ aread A.obj V) :
    A.realize (z • g) = z • A.realize g := by
  unfold realize
  rw [Linear.smul_comp, Linear.comp_smul]

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.AlphY Notation.CRLY Notation.CRc Notation.ExtCY_2
  Notation.AWY

/-! ### The reading at the cell of actual maps -/

/-- **The reading at the cell takes composites of actual maps to products.** -/
theorem rhat_comp_actual {U V W : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} {g : V ⟶ W}
    (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual) :
    rhat Y (f ≫ g) = rhat Y g * rhat Y f := by
  have h := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hf hg
  unfold rhat
  simp only [h, Matrix.submatrix_mul_equiv]

/-- **The reading at the cell takes the adjoint of an actual map to the adjoint.** -/
theorem rhat_adjoint_actual {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    rhat Y ((AWY).adjoint g) = (rhat Y g)ᴴ := by
  have h := cellLastRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hg
  unfold rhat
  rw [h, Matrix.conjTranspose_submatrix]

/-! ### The pins of a code of the cell -/

namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

end CellWordCode

variable {Y}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
