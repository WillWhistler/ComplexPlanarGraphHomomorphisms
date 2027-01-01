module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddleRead
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Chains.WireHostAction
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapLoop
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFlips
public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# J's sum law at a pin of the cell (Section 15)

Lemma 15.17 (the projections of the distinct points sum to I on Y_(ij), and the Y_(ij),
with the middle positions c, sum to I on the physical pair), Lemma 15.17 (on W^v W the projection
onto the middle e is 1 e 1), Section 15 (the realized units of the probes).

At the cell of a support pair (`RNatCell`):

* `unitCutAW_mul_hom`, `pairReadAll_unitCut`: the cut loops of the positions of the two realized units are `q²` times
  the position of the cell, read as `q²` times the indicator of the reference pin;
* `pairReadAll_unitLeft_cut`, `pairReadAll_unitRight_cut`, `pairReadAll_unitCuts_apply`: the wire cut on its left and
  the dual wire cut on its right read at a pin (the right side of `jMid_unitReal`);
* `pairReadAll_jMidUnit_apply`, `pairReadAll_jMidUnit_eq`: the action in the middle after the unit of the pair of
  hosts read at a pin through the two tensor rules, and K2 at the reading;
* `wPinQ`, `wdPinQ`, `pinPairU`: the blocks `B_(τ ρ)`, `B'_(τ ρ)` of the passages of the pins past `W` and `Wᵛ` on
  the coordinates of their letters, and `u_ρ = Σ_σ B_(σ ρ) ⊗ B'_(r σ)`;
* `jMid_unit_pinSum`: **J's sum law at a pin**: `Σ_τ Σ_v u_τ(v) • G_p(v) (B_(τ p)ᴴ B_(τ p) ⊗ 1)` is
  `κ κ₁κ₂κ₂κ₁ q⁴ • u_rᴴ u_r` at the reference pin `r` and `0` at every other pin;
* `sum_pinPairU`: `Σ_ρ u_ρᴴ u_ρ = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {d : MonoidalDagger C₀} {act : ActualClass d}

/-- A tensor product of actual maps is actual. -/
theorem tensorHom_actual {X X' Y' Z : C₀} {f : X ⟶ Y'} {g : X' ⟶ Z} (hf : f ∈ act.actual) (hg : g ∈ act.actual) :
    f ⊗ₘ g ∈ act.actual := by
  rw [MonoidalCategory.tensorHom_def]
  exact act.comp_mem (act.whiskerRight_mem _ hf) (act.whiskerLeft_mem _ hg)

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {d : MonoidalDagger C₀} {act : ActualClass d}
  {D₀ : ChainData d act} {L : Type} (A : Realized D₀ L)

/-- The realization of a multiple of a map of words is the multiple of the realization. -/
theorem realize_smul_map {U V : FreeMonoidalCategory L} (c : ℂ) (g : aread A.obj U ⟶ aread A.obj V) :
    A.realize (c • g) = c • A.realize g := by
  change d.adjoint (A.rincl U) ≫ (c • g) ≫ A.rincl V = c • (d.adjoint (A.rincl U) ≫ g ≫ A.rincl V)
  rw [Linear.smul_comp, Linear.comp_smul]

/-- The realization of a closed map of words over an alphabet is the map. -/
theorem realize_closed
    (g : aread A.obj FreeMonoidalCategory.unit ⟶ aread A.obj FreeMonoidalCategory.unit) : A.realize g = g := by
  change d.adjoint (𝟙 _) ≫ g ≫ 𝟙 _ = g
  rw [d.adjoint_id, Category.id_comp, Category.comp_id]

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.URealY_2 Notation.AlphY
  Notation.CBaseY Notation.CRY Notation.CRc Notation.PosEY

/-- **The reading at the pair of slots of the cell takes the adjoint of an actual map to the adjoint.** -/
theorem pairReadAll_adjoint {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    pairReadAll Y ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint g) = (pairReadAll Y g)ᴴ :=
  (congrArg (fun M => M.submatrix (cellPairEquivW Y _) (cellPairEquivW Y _))
    (cellLastRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hg)).trans
    (Matrix.conjTranspose_submatrix _ _ _).symm

/-- **The left unitor of a word of the letters `W`, `Wᵛ` reads as `1`.** -/
theorem pairReadAll_leftUnitor_hom {U : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U) :
    pairReadAll Y (λ_ U).hom =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U)) (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U)) ℂ) := by
  have ha : (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (λ_ U).inv = (λ_ U).hom :=
    Fine.adjoint_leftUnitor_inv' U
  have h := pairReadAll_adjoint Y (g := (λ_ U).inv) (ActualClass.leftUnitor_inv_mem _)
  exact (congrArg (pairReadAll Y) ha).symm.trans (h.trans ((congrArg Matrix.conjTranspose
    (pairReadAll_leftUnitor_inv Y hU)).trans Matrix.conjTranspose_one))

/-- **The reading at the pair of slots of the cell of an actual multiple of an actual map** is the multiple of the
reading. -/
theorem pairReadAll_smul {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) {c : ℂ}
    (hcg : (c • g).hom ∈ (EActY).actual) (i : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) W))
    (j : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U)) : pairReadAll Y (c • g) i j = c * pairReadAll Y g i j := by
  have e : (AlphY).realize (c • g).hom = c • (AlphY).realize g.hom :=
    (congrArg (AlphY).realize (Detectors.Alpha.AWords.smul_hom c g)).trans ((AlphY).realize_smul_map c g.hom)
  have hr : (AlphY).realize g.hom ∈ (EActY).actual := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hg
  have hcr : c • (AlphY).realize g.hom ∈ (EActY).actual :=
    (congrArg (· ∈ (EActY).actual) e).mp (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hcg)
  have hs := cellRead_smul_of_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hr hcr
  have h3 : (CRY) (c • g) = c • (CRY) g := (congrArg (fun φ => (CRc) φ) e).trans hs
  exact congrFun (congrFun h3 (cellPairEquivW Y _ i)) (cellPairEquivW Y _ j)

/-- The passage of the pins past the base word of a word over the alphabet of the cell is a magic array. -/
theorem cellPairPassMat_magic (U : Detectors.Alpha.AWords (LObjY)) :
    CheckerboardBlockProjections (cellPairPassMat Y U) :=
  (cellPairPassMat_eq_pairPassage Y U).symm ▸ pairPassage_magic _

end RNatCell

end SymPlGH.Evaluation.Odd.Record
