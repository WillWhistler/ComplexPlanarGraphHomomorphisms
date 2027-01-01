module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedStarMap
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedHmul
public import SymPlGH.Evaluation.Odd.Record.PinnedSquareRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPinnedSquareLift
public import SymPlGH.Evaluation.Odd.Fine.PinKernelTensorComm
public import SymPlGH.Evaluation.Odd.Fine.PinnedStar
public import SymPlGH.Evaluation.Odd.Fine.BankCompression
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPinPoints
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeft
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The `*`-law of the turned action of the centre read at the pins (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

The `*`-law of the turned action `ℓ` of the centre (`centreTurn_adjoint_code`) bent to `ℓ = (H ◁ ℓ†) ψ` with
`ψ = α⁻¹ ((m η₀†) ▷ Wᵛ) λ` (`centreTurn_bent`) is read at the pins: the reading of `H ◁ ℓ†` is `ℓ†` carried past `H`
by the passage of the pins through the host word, so the pinned square law (`pinned_square_blocks`) holds for
`ψ`, `ℓ†` and `ℓ`.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.PosEY

without_info_trees
open scoped Notation.VIY

without_info_trees
open scoped Notation.WY

without_info_trees
open scoped Notation.padIncl_2

without_info_trees
open scoped Notation.BraidedY

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.CrossEY

without_info_trees
open scoped Notation.MuCY

without_info_trees
open scoped Notation.padιY

without_info_trees
open scoped Notation.sY

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.Mul₀Y_2

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.ιP

without_info_trees
open scoped Notation.MP

without_info_trees
open scoped Notation.CentreNY

without_info_trees
open scoped Notation.CentreY

without_info_trees
open scoped Notation.AWY

without_info_trees
open scoped Notation.Unit₀Y_2

without_info_trees
open scoped Notation.MuZ

without_info_trees
open scoped Notation.ℓY

without_info_trees
open scoped Notation.PsiY

without_info_trees
open scoped Notation.dzY

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


/-- **The turned action of the centre bent by its `*`-law**: `ℓ = (H ◁ ℓ†) α⁻¹ ((m η₀†) ▷ Wᵛ) λ`. -/
theorem centreTurn_bent : ℓY = ((HostY).obj ◁ (AWY).adjoint (ℓY)) ≫ PsiY :=
  ((AWY).adjoint_adjoint (ℓY)).symm.trans ((congrArg (AWY).adjoint (centreTurn_adjoint_code Y)).trans
    (Chains.adjoint_turned_form (AWY) _ _))

/-- The map `Ψ` is actual. -/
theorem psi_actual : (PsiY).hom ∈ (EActY).actual :=
  (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) ((EActY).comp_mem
    ((EActY).whiskerRight_mem _ ((EActY).adjoint_mem ((EActY).comp_mem (zWordCode Y).hu
      ((EActY).adjoint_mem (zWordCode Y).hmu)))) ((EActY).leftUnitor_mem _))

/-- A map bent through `Z ◁ θ` is read through the pin passage of `Z`. -/
theorem pairReadAll_bent_lift {Z U V V' : Detectors.Alpha.AWords (LObjY)}
    {θ : U ⟶ V} (hθ : θ.hom ∈ (EActY).actual) {Wm : Z ⊗ V ⟶ V'} (hW : Wm.hom ∈ (EActY).actual)
    {ℓ : Z ⊗ U ⟶ V'} (hb : ℓ = (Z ◁ θ) ≫ Wm) :
    (pairReadAll Y Wm).submatrix id (Prod.map id (cellAppendEquiv Y Z V).symm) *
        (Fine.ltensorMat (cellPairPassMat Y Z) (pairReadAll Y θ) *
          Fine.rtensorMat (pairReadAll Y (𝟙 Z)) (Fine.wordTy (YB) ((CBaseY) U))) =
      (pairReadAll Y ℓ).submatrix id (Prod.map id (cellAppendEquiv Y Z U).symm) := by
  subst hb
  exact pairReadAll_whiskerLeft_comp_lift Y hθ hW

/-- The adjoint of the turned action is actual. -/
theorem centreTurn_actual_adj : ((AWY).adjoint (ℓY)).hom ∈ (EActY).actual :=
  (EActY).adjoint_mem (centreTurn_actual Y (zWordCode Y).he)

/-- **The bent turned action read at the pins**: `ψ̂ (ltensor c ℓ̂† · rtensor Ê) = ℓ̂` on the split coordinates. -/
theorem centreTurn_bent_read :
    (pairReadAll Y (PsiY)).submatrix id (Prod.map id (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm) *
        (Fine.ltensorMat (cellPairPassMat Y (HostY).obj) (pairReadAll Y ((AWY).adjoint (ℓY))) *
          Fine.rtensorMat (pairReadAll Y (𝟙 (HostY).obj)) (Fine.wordTy (YB) ((CBaseY) (cellWv Y)))) =
      (pairReadAll Y (ℓY)).submatrix id (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm) :=
  pairReadAll_bent_lift Y (Z := (HostY).obj) (U := cellWv Y) (V := (HostY).obj ⊗ cellWv Y) (V' := cellWv Y)
    (centreTurn_actual_adj Y) (psi_actual Y) (centreTurn_bent Y)

/-- The inverse associator before a map out of `(H ⊗ H) ⊗ Wᵛ` read at a pin: the reindexing of the coordinates. -/
theorem assoc_inv_read_entry {g : ((HostY).obj ⊗ (HostY).obj) ⊗ cellWv Y ⟶ cellWv Y} (hg : g.hom ∈ (EActY).actual)
    (s : oneSlotPt S) (w y : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (k k' : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    pairReadAll Y ((α_ (HostY).obj (HostY).obj (cellWv Y)).inv ≫ g) (s, w)
      (s, (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm
        (k, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k', y))) =
    pairReadAll Y g (s, w) (s, (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm
      ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, k'), y)) :=
  (congrFun (congrFun (pairReadAll_associator_inv_comp Y hg) (s, w)) _).trans
    ((Fine.mul_one_submatrix_inv_apply _ (Prod.map id fun x => ((cellAppendEquiv Y (HostY).obj (HostY).obj
        (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).1).1,
      ((cellAppendEquiv Y (HostY).obj (HostY).obj (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).1).2,
        (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).2))) (fun c => (c.1, (cellAppendEquiv Y
            ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm
      ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (c.2.1, c.2.2.1), c.2.2.2)))
    (assocSplit_left Y) (assocSplit_right Y) _ _ _).trans
    (congrArg (fun c => pairReadAll Y g (s, w) c) (centreTurn_assoc_coord Y s y k k')))

/-- A whiskering on the right of an actual map of words over the alphabet of the cell is actual. -/
theorem whiskerRight_actual (U : Detectors.Alpha.AWords (LObjY)) {V W : Detectors.Alpha.AWords (LObjY)}
    {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) : (g ▷ U).hom ∈ (EActY).actual :=
  (EActY).whiskerRight_mem _ hg

/-- A map `d ▷ W` into the empty word followed by the left unitor, read at a pin, `W` in the wire. -/
theorem whisker_unitor_read_entry {U W : Detectors.Alpha.AWords (LObjY)} (hW : cellWireWords Y W)
    {d : U ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))} (hd : d.hom ∈ (EActY).actual) (s : oneSlotPt S)
    (w y₃ : Fine.wordTy (YB) ((CBaseY) W)) (u : Fine.wordTy (YB) ((CBaseY) U)) :
    pairReadAll Y ((d ▷ W) ≫ (λ_ W).hom) (s, w) (s, (cellAppendEquiv Y U W).symm (u, y₃)) =
    pairReadAll Y d (s, (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) W w).1) (s, u) *
      (if (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) W w).2 = y₃ then 1 else 0) := by
  have hdV := whiskerRight_actual Y W hd
  have hlu : (λ_ W).hom.hom ∈ (EActY).actual := (EActY).leftUnitor_mem _
  have e1 := pairReadAll_comp Y hdV hlu
  have e2 : pairReadAll Y (λ_ W).hom * pairReadAll Y (d ▷ W) = pairReadAll Y (d ▷ W) :=
    (congrArg (· * pairReadAll Y (d ▷ W)) (pairReadAll_leftUnitor_hom Y hW)).trans (Matrix.one_mul _)
  exact (congrFun (congrFun (e1.trans e2) (s, w)) (s, (cellAppendEquiv Y U W).symm (u, y₃))).trans
    ((pairReadAll_whiskerRight_apply Y hd hW _ _).trans
      (congrArg (fun p => pairReadAll Y d (s, (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) W w).1)
          (s, p.1) * (if (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) W w).2 = p.2 then 1 else 0))
        (Equiv.apply_symm_apply (cellAppendEquiv Y U W) (u, y₃))))

/-- The map `dz` is actual. -/
theorem dz_actual : (dzY).hom ∈ (EActY).actual :=
  (EActY).adjoint_mem ((EActY).comp_mem (zWordCode Y).hu ((EActY).adjoint_mem (zWordCode Y).hmu))

/-- The tail of `Ψ` is actual. -/
theorem psi_tail_actual : (((dzY) ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom).hom ∈ (EActY).actual :=
  (EActY).comp_mem (whiskerRight_actual Y (cellWv Y) (dz_actual Y)) ((EActY).leftUnitor_mem _)

/-- **The bend of the cup read at a pin**: `ψ̂((s, w), (s, (k, (k', y)))) = (m η₀†)^((s, ·), (s, (k, k'))) [y = w]`. -/
theorem psi_entry (s : oneSlotPt S) (w y₃ : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (k k' : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    pairReadAll Y (PsiY) (s, w) (s, (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm
      (k, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k', y₃))) =
    pairReadAll Y (dzY) (s, (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y) w).1)
      (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, k')) * (if w = y₃ then 1 else 0) :=
  (assoc_inv_read_entry Y (psi_tail_actual Y) s w y₃ k k').trans
    (whisker_unitor_read_entry Y (W := cellWv Y) rfl (dz_actual Y) s w y₃
      ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, k')))

/-- The coordinates of the empty word are a single point. -/
theorem unitWord_eq (w : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (z₀ : Fine.wordTy (YB) ((CBaseY) (𝟙_ (Detectors.Alpha.AWords (LObjY))))) :
    z₀ = (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y) w).1 := by
  have h1 := Equiv.apply_symm_apply (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y)) (z₀, w)
  have h2 : (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y)).symm (z₀, w) = w :=
    (wvUnit_snd Y _).symm.trans (congrArg Prod.snd h1)
  rw [← h2, h1]

/-- The bend of the cup at a pin, summed over the point of the empty word. -/
abbrev cupBend (s : oneSlotPt S) (k k' : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) : ℂ :=
  ∑ z₀, pairReadAll Y (dzY) (s, z₀) (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, k'))

set_option maxHeartbeats 400000 in
/-- An entry of `Ψ` as a sum. -/
theorem psi_entry_sum (s : oneSlotPt S) (w y₃ : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (k k' : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    pairReadAll Y (PsiY) (s, w) (s, (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm
      (k, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k', y₃))) =
    cupBend Y s k k' * (if w = y₃ then 1 else 0) :=
  (psi_entry Y s w y₃ k k').trans (congrArg (· * (if w = y₃ then (1 : ℂ) else 0))
    (Fintype.sum_eq_single (f := fun z₀ => pairReadAll Y (dzY) (s, z₀)
        (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, k')))
      (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y) w).1
      (fun z₀ h => absurd (unitWord_eq Y w z₀) h)).symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
