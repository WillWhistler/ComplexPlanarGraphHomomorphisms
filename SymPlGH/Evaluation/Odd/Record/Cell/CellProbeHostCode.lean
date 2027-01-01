module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host of the comparison code as a code of the cell on the word of the two probes (Section 15)

Lemma 15.17 (the host `C = P_t ⊗_τ P_f` at the matching cut), Lemma 15.17 (a code of the cell
given on a word by a projection, a product and a unit before scaling).

* `FrobeniusAlgebra.wholeRange`: a special dagger Frobenius algebra is a range Frobenius algebra on its whole object;
* `probeWord`, `probeHost`, `probeHostCode`: **the host `P_t ⊗_τ P_f` of the cell as a code on the word of the two
  probes**, with the projection `1`, the twisted product and the twisted unit, actual, at the scales `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **A special dagger Frobenius algebra is a range Frobenius algebra on its whole object.** -/
def wholeRange (A : FrobeniusAlgebra D) : RangeFrobenius D A.obj where
  e := 𝟙 _
  e_idem := Category.id_comp _
  e_adj := D.adjoint_id _
  mul := A.mul
  mul_supp := by rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  unit := A.unit
  unit_supp := Category.comp_id _
  mul_assoc := A.mul_assoc
  unit_mul := A.unit_mul
  mul_unit := A.mul_unit
  special := A.special
  frobenius := A.frobenius

end SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.AWY

local notation "ExtCY" => cellExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "etaY" => Fine.twistedUnit (ExtCY).Q (ExtCY).P

set_option hygiene false in
local notation "HostY" => cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

/-- **The word of the two probes** `P_R P_L` over the alphabet of the cell (one letter of the comparison code). -/
abbrev probeWord : Detectors.Alpha.AWords (LObjY) :=
  FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false))

/-- **The host of the cell on the word of the two probes** (Lemma 15.17). -/
def probeHost : RangeFrobenius (AWY) Y.probeWord :=
  RangeFrobenius.toAWords Y.probeWord (FrobeniusAlgebra.wholeRange (HostY))

/-- The multiplication of the probe host code is the host multiplication. -/
theorem probeHost_mul : Y.probeHost.mul = (1 : ℂ) • (InducedCategory.homMk (HostY).mul :
    Y.probeWord ⊗ Y.probeWord ⟶ Y.probeWord) := (one_smul _ _).symm

/-- The unit of the probe host code is the host unit. -/
theorem probeHost_unit : Y.probeHost.unit = (1 : ℂ) • (InducedCategory.homMk (HostY).unit :
    𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.probeWord) := (one_smul _ _).symm

/-- The scale `1` is the value of a nonzero element of the field. -/
theorem one_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = (1 : ℂ) :=
  ⟨1, one_ne_zero, map_one _⟩

/-- **The host of the cell as a code on the word of the two probes** (Lemma 15.17): the projection `1`,
the twisted product `μ_C` and the twisted unit `η_C`, actual, at the scales `1`. -/
def probeHostCode : CellWordCode Y Y.probeWord Y.probeHost.e (InducedCategory.homMk (HostY).mul)
    (InducedCategory.homMk (HostY).unit) :=
  CellWordCode.ofRangeFrobenius Y Y.probeHost Y.probeHost_mul Y.probeHost_unit (one_mul 1)
    ((EActY).id_mem _)
    (cellJHostMul_actual (M := Y.M) (xfer := Y.xfer) (O := Y.O) (hV := corner_one Y.O.res)
      (hp := one_mem_refAlg' Y.O.res) (pDL := cpass_whole Y.O.res Y.M.DL) (pAR := cpass_whole Y.O.res Y.M.AR)
      (pL1 := cpass_whole Y.O.res Y.M.L1) (pLv := cpass_whole Y.O.res Y.M.Lv) (pAL := cpass_whole Y.O.res Y.M.AL)
      (pR1 := cpass_whole Y.O.res Y.M.R1) (pRv := cpass_whole Y.O.res Y.M.Rv) (pDR := cpass_whole Y.O.res Y.M.DR)
      (positive := Y.positive) (conj := Y.conj) (keep := Y.keep) (roots := Y.roots) (l₀ := Y.lastSlotL)
      (hl₀ := Y.lastSlotL_spec) (r₀ := Y.lastSlotR) (hr₀ := Y.lastSlotR_spec) (hw := Y.hw) (hVe := Y.gradeVe_corner)
      (hpe := Y.gradeVe_mem) (hVz := Y.gradeVe_pos))
    (cellJHostUnit_actual (M := Y.M) (xfer := Y.xfer) (O := Y.O) (hV := corner_one Y.O.res)
      (hp := one_mem_refAlg' Y.O.res) (pDL := cpass_whole Y.O.res Y.M.DL) (pAR := cpass_whole Y.O.res Y.M.AR)
      (pL1 := cpass_whole Y.O.res Y.M.L1) (pLv := cpass_whole Y.O.res Y.M.Lv) (pAL := cpass_whole Y.O.res Y.M.AL)
      (pR1 := cpass_whole Y.O.res Y.M.R1) (pRv := cpass_whole Y.O.res Y.M.Rv) (pDR := cpass_whole Y.O.res Y.M.DR)
      (positive := Y.positive) (conj := Y.conj) (keep := Y.keep) (roots := Y.roots) (l₀ := Y.lastSlotL)
      (hl₀ := Y.lastSlotL_spec) (r₀ := Y.lastSlotR) (hr₀ := Y.lastSlotR_spec) (hw := Y.hw))
    one_field one_field

end RNatCell

end SymPlGH.Evaluation.Odd.Record
