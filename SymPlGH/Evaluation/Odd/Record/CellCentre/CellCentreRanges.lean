module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairRead
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPieceB
public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameBank
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The members of the code of the centre at the cell (Lemma 15.17)

Lemma 15.17 (the bundle of a lift at the cell is placed on the opening of a palette word),
Section 15 (the host at `e = l p` lives over the copied points), Lemma 15.17
(the code of the centre, its projection, product and unit), Lemma 13.19 (a member of the opening read at one
point of the one-slot algebra).

A member between the openings `O_L ⊗ O_R ⊗ U` and `O_L ⊗ O_R ⊗ V` of two palette words, contracted on both sides with
a member state of the one-slot word and its adjoint, is a member between `U` and `V` (`bank_contractOpened`). For the
indicator state of the copied point pair this contraction is the block of the member over that point
(`contract_pointColumn`), and the state is a member (`oneSlot_refPoint_mem`), so the block over the copied point pair
of a member of the openings is a member (`bank_pointBlock_opened`). At the cell the reading of every actual map is
such a member (`pairRead_opened`), so its block over the copied point pair is a member between the palette words of
the base words (`cellPointBlock_mem`, with the forms for a product and a unit).

For the code of a range passage read at the copied point pair (`cellRangeCode`), and in particular for the code `Z`
of the centre at the cell (`cellCentreCode`, `RNatCell.zCode`), the projection is a member at the palette word of the
base word of the range, and the product `a • m₀` and the unit `b • η₀` are members as soon as the scales `a`, `b` are
nonzero elements of the field of the presentation (`cellRangeCode_P_mem`, `cellRangeCode_m_mem`,
`cellRangeCode_η_mem`; `RNatCell.zP_mem`, `zm_mem`, `zη_mem`, with the chart `RNatCell.zChart` of the palette word
`RNatCell.zAmb`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)

namespace PaletteFrameData

without_info_trees
variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (D : PaletteFrameData Pal F Y)

end PaletteFrameData

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

/-! ### Dropping an empty word on the left -/

section Empty

without_info_trees
variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {a b : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Pal.PortCurrent} {p' : Fin b → Pal.PortCurrent}
  {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ}

/-- Appending an empty tuple on the left, read through the cast of lengths, gives back the tuple. -/
theorem append_emptyLeft_cast {T : Type} (e : Fin 0 → T) (x : Fin a → T) :
    Fin.append e x ∘ Fin.cast (Nat.zero_add a).symm = x := by
  rw [← Fine.append_emptyLeft e x]
  funext i
  simp

/-- The ordered product with the empty chart on the left, read through the cast of lengths, is the
    chart itself. -/
theorem chart_emptyLeft_cast (A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ) :
    (orderedProductChart (emptyChart q) A).submatrix (fun pins => pins ∘ Fin.cast (Nat.zero_add a).symm.symm)
      (Equiv.punitProd I).symm = A := by
  rw [← Fine.chart_emptyLeft A]
  ext pins i
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  congr 1

end Empty

/-! ### The block over a point as a contraction -/

section Point

without_info_trees
variable {X : Type} [Fintype X] [DecidableEq X] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J]

/-- **The indicator state of a point.** -/
def pointColumn (x₀ : X) : Matrix X Unit ℂ :=
  Matrix.of fun x _ => if x = x₀ then 1 else 0

/-- **The indicator state of a pair of points** is the tensor of the indicator states of its two points. -/
theorem pointColumn_prod {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] (a : X₁)
    (b : X₂) : (pointColumn a ⊗ₖ pointColumn b).submatrix id (Equiv.punitProd Unit).symm = pointColumn (a, b) := by
  ext ⟨x, y⟩ u
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [pointColumn, Matrix.kroneckerMap_apply, hx, hy]

end Point

/-! ### Contracting the one-slot algebra -/

section Contract

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)
  {U V : Word (Letter (FramedCyclicPresentation.localPalette D period))} {I J : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {χU : Matrix (Fin (len U) → Fin q ⊕ Fin q) I ℂ}
  {χV : Matrix (Fin (len V) → Fin q ⊕ Fin q) J ℂ}

end Contract

/-! ### The block over the copied point pair -/

section RefPoint

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)
  (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The copied point pair of the one-slot algebra**: the reference classes of the left and the right chart. -/
abbrev oneSlotRefPt : oneSlotPt S := (S.charts.left.referenceClass, S.charts.right.referenceClass)

include xfer C finite roots in
/-- **The indicator state of the copied point pair is a member** (Corollary 15.10, Theorem 15.11 and
Lemma 15.8): the tensor of the copied points of `O_L` and `O_R`. -/
theorem oneSlot_refPoint_mem : pointColumn (oneSlotRefPt S) ∈
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (oneSlotWord D period))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (oneSlotWord D period)) (emptyChart q) (oneSlotChart S) := by
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel
    (outerCode_pointLeft xfer S.charts C finite roots) (outerCode_pointRight xfer S.charts C finite roots)
  have h' := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h
    (u' := shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
    (v' := shores (oneSlotWord D period))
    (p' := currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
    (q' := currents (oneSlotWord D period)) (A' := emptyChart q) (B' := oneSlotChart S)
    rfl rfl (by funext j; exact j.elim0) (by rw [shores_tensor]; rfl)
    (by funext j; exact j.elim0) (by rw [currents_tensor]; rfl)
    (Equiv.punitProd Unit).symm (Equiv.refl _) (by ext z u; exact mul_one (1 : ℂ)) (by ext z x; rfl)
  change (pointColumn S.charts.left.referenceClass ⊗ₖ pointColumn S.charts.right.referenceClass).submatrix id
    (Equiv.punitProd Unit).symm ∈ _ at h'
  rw [pointColumn_prod] at h'
  exact h'

end RefPoint

/-! ### The blocks of the readings at the cell -/

section Cell

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors


without_info_trees
open scoped RNatCell.Notation.Rng

without_info_trees
open scoped Notation.EW_2

without_info_trees
open scoped RNatCell.Notation.EActC

without_info_trees
open scoped RNatCell.Notation.CR_2

without_info_trees
open scoped RNatCell.Notation.BW

without_info_trees
open scoped RNatCell.Notation.BD

without_info_trees
open scoped RNatCell.Notation.EDagC

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

section Range

open SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Spaces.Pair (lact ract lact_natural)

without_info_trees
variable (h_vv : V * Vᴴ = 1) {L : Type} {f : L → EW} {Z : Detectors.Alpha.AWords f}
  (B : RangePassage (Detectors.Alpha.AWords.dagger (EDagC) f) Z) {mu : Z ⊗ Z ⟶ Z}
  {u u₀ : 𝟙_ (Detectors.Alpha.AWords f) ⟶ Z} {a b : ℂ} (hmul : B.mul = a • mu) (hunit : B.unit = b • u)
  (hab : a * b = 1) (p : 𝟙_ (Detectors.Alpha.AWords f) ⟶ 𝟙_ (Detectors.Alpha.AWords f))
  (hpE : p.hom ∈ (EActC).actual) (hpe : (CR) p.hom = pointProj (cellPt M O l₀ hl₀ r₀ hr₀) Unit)
  (he : B.e.hom ∈ (EActC).actual) (hmu : mu.hom ∈ (EActC).actual) (hu₀ : u₀.hom ∈ (EActC).actual)
  (hel : lact p Z ≫ B.e = B.e) (her : ract p Z ≫ B.e = B.e) (hu : u = u₀ ≫ lact p Z)

end Range

end Cell

/-! ### The members of the code of the centre at the cell -/

section CentreCell

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Decision.Spaces.Pair (lact ract)


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped RNatCell.Notation.LObj

without_info_trees
open scoped Notation.HostL

without_info_trees
open scoped Notation.Pos

without_info_trees
open scoped Notation.Cen

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "BW" => ReadWords.baseWord (Sum.elim (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
  positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).base) ReadWords.ProjLetter.base)

without_info_trees
open scoped RNatCell.Notation.BD

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

/-- **The palette word of the code of the centre at the cell**: the palette word of the base word of the twisted host
(Lemma 15.17). -/
noncomputable abbrev cellCentreAmb : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  (BD).palWord ((BW) (Detectors.Alpha.aread (LObj) (HostL).obj : _))

/-- **The chart of the code of the centre at the cell**: the chart of the palette word of the base word of the twisted
host, on the coordinates of the code. -/
noncomputable abbrev cellCentreChart :=
  (BD).palWordChart ((BW) (Detectors.Alpha.aread (LObj) (HostL).obj : _))

end CentreCell

end SymPlGH.Evaluation.Odd.Record

/-! ### The members of the code `Z` of the cell of a support pair -/

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Record.Direct (emptyChart)

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (X : RNatCell S C finite)
/-- **The palette word of the code `Z`**: the palette word of the base word of the twisted host of the cell
(Lemma 15.17). -/
noncomputable def zAmb : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  cellCentreAmb X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
    (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
    (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
    (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
    X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw X.symm


/-- **The chart of the code `Z`**, on the coordinates of the code. -/
noncomputable def zChart : Matrix (Fin (len X.zAmb) → Fin q ⊕ Fin q) X.zCode.H ℂ :=
  cellCentreChart X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
    (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
    (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
    (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
    X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw X.symm

/-- **The scale of the product of `Z`**: `a = √d_B k_t k_f` (Lemma 15.17). -/
noncomputable def zA : ℂ :=
  cellCentreA X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
    (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
    (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
    (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
    X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw X.symm (Classical.choice X.nonempty_centres)

/-- **The scale of the unit of `Z`**: `b = a⁻¹` (Lemma 15.17). -/
noncomputable def zB : ℂ :=
  cellCentreB X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
    (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
    (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
    (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
    X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw X.vacLaw X.symm (Classical.choice X.nonempty_centres)

end SymPlGH.Evaluation.Odd.Record.RNatCell
