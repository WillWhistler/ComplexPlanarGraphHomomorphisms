module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLegsUnitor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPosFree
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# CellLegLWUnitor

Removing the unitors on the left leg (Lemma 15.17, the turned action on the second wire): read at a pin, the left leg
moved to the one-letter wire by the unitors reads as the left leg on `W`; the whiskered unitor reads as the range
projection of the spectator, absorbed by the leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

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

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY
set_option maxHeartbeats 2100000 in
/-- The pair reading of the right unitor beside `H` is the pair reading of the identity of `H ⊗ W`. -/
theorem pairReadAll_rho_after_host (H : Detectors.Alpha.AWords (LObjY)) :
    pairReadAll Y (H ◁ (ρ_ (cellW Y)).hom) = pairReadAll Y (𝟙 (H ⊗ cellW Y)) := by
  have hh : (ρ_ (cellW Y)).hom.hom ∈ (EActY).actual :=
    (EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellW Y))
  have e₁ := pairReadAll_tensorHom Y (g := 𝟙 H) ((EActY).id_mem _) hh
  have e₂ := pairReadAll_tensorHom Y (g := 𝟙 H) (h := 𝟙 (cellW Y)) ((EActY).id_mem _) ((EActY).id_mem _)
  have hid : cellWireWords Y (cellW Y) := by trivial
  simp only [id_tensorHom, (pairReadAll_rho_cellWvW Y).2.2.2] at e₁
  simp only [id_tensorHom_id, pairReadAll_id_wire Y hid] at e₂
  have e := e₁.trans e₂.symm
  ext ⟨t, a⟩ ⟨s, b⟩
  have h := congrFun (congrFun e (t, cellAppendEquiv Y H (cellW Y) a)) (s, cellAppendEquiv Y H (cellW Y) b)
  have ha : cellAppendEquiv Y H (cellW Y ⊗ 𝟙_ _) = cellAppendEquiv Y H (cellW Y) := rfl
  simp only [Matrix.submatrix_apply, Prod.map, id, ha, Equiv.symm_apply_apply] at h
  kernel_exact (congrArg (fun z => pairReadAll Y (H ◁ (ρ_ (cellW Y)).hom) (t,a) (s,z))
    ((cellAppendEquiv Y H (cellW Y)).symm_apply_apply b)).symm.trans h

set_option maxHeartbeats 2100000 in
/-- The pair reading of the left leg on the wire is the pair reading of the left leg. -/
theorem pairReadAll_cellLegLW {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) :
    pairReadAll Y (Y.cellLegLW χ) = pairReadAll Y (cellLegL Y χ) := by
  have hu : (H ◁ (ρ_ (cellW Y)).hom).hom ∈ (EActY).actual :=
    (EActY).whiskerLeft_mem _ ((EActY).rightUnitor_mem _)
  have hv : (ρ_ (cellW Y)).inv.hom ∈ (EActY).actual := ActualClass.rightUnitor_inv_mem _
  have hl := cellLegL_actual Y hχ
  have h := pairReadAll_comp Y (f := H ◁ (ρ_ (cellW Y)).hom)
    (g := cellLegL Y χ ≫ (ρ_ (cellW Y)).inv) hu ((EActY).comp_mem hl hv)
  have e := pairReadAll_comp Y (f := 𝟙 (H ⊗ cellW Y)) ((EActY).id_mem _) hl
  rw [Category.id_comp] at e
  have hv' := pairReadAll_comp Y hl hv
  have hv0 := hv'.trans ((congrArg (· * pairReadAll Y (cellLegL Y χ)) (pairReadAll_rho_cellWvW Y).2.1).trans
    (Matrix.one_mul (pairReadAll Y (cellLegL Y χ))))
  kernel_exact h.trans ((congrArg₂ (· * ·) hv0 (pairReadAll_rho_after_host Y H)).trans e.symm)

end RNatCell
end SymPlGH.Evaluation.Odd.Record
