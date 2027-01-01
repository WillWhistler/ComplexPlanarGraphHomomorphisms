module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPinnedSquareLift
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The product law of the turned action of the centre read at the pins (Lemmas 15.17 and 13.19)

Lemma 15.17 (the centre acts on the pair word by the host product; the pins
passing the host word), Lemma 13.19.

The square `(H ◁ ℓ) ℓ = s ((α⁻¹ ≫ (μ ▷ Wᵛ)) ℓ)` of the turned action `ℓ` of the centre (`centreTurn_mul`) read at the
pins: at the pin `s`, the coordinate `z` of the host word and the pin `t`,
`∑ k, c̄((z, t), (s, k)) • (ℓ_(s, k) ℓ_t) = ∑ k, c̄((z, t), (s, k)) • s (α⁻¹ ≫ (μ ▷ Wᵛ) ≫ ℓ)_(s, k)`, `c` the passage
of the pins through the host word (`centreTurn_pinned`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2 Notation.BraidedY
  Notation.HostY Notation.YB Notation.CBaseY Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.padιY Notation.sY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.EDagY
  Notation.ιP Notation.MP Notation.CentreNY Notation.CentreY

/-! ### The square of the turned action of the centre read at the pins -/

set_option maxHeartbeats 1600000 in
/-- **The square of the turned action of the centre**: `(H ◁ ℓ) ℓ = s ((α⁻¹ ≫ (μ ▷ Wᵛ)) ℓ)`. -/
theorem centreTurn_sq :
    ((HostY).obj ◁ centreTurn Y (CentreY).e) ≫ centreTurn Y (CentreY).e =
      (sY) • (((α_ (HostY).obj (HostY).obj (cellWv Y)).inv ≫ ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y)) ≫
        centreTurn Y (CentreY).e) := by
  have h := centreTurn_mul Y
  exact (Iso.inv_hom_id_assoc _ _).symm.trans ((congrArg ((α_ (HostY).obj (HostY).obj (cellWv Y)).inv ≫ ·)
    h.symm).trans ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg ((sY) • ·) (Category.assoc _ _ _).symm)))

set_option maxHeartbeats 1600000 in
/-- **The product law of the turned action of the centre read at the pins** (Lemmas 15.17 and 13.19):
at the pin `s`, the coordinate `z` of the host word and the pin `t`,
`∑ k, c̄((z, t), (s, k)) • (ℓ_(s, k) ℓ_t) = ∑ k, c̄((z, t), (s, k)) • s (α⁻¹ ≫ (μ ▷ Wᵛ) ≫ ℓ)_(s, k)`. -/
theorem centreTurn_pinned (s : oneSlotPt S) (z : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) (t : oneSlotPt S) :
    ∑ k, star (cellPairPassMat Y (HostY).obj (z, t) (s, k)) •
        ((Matrix.of fun w y' => pairReadAll Y (centreTurn Y (CentreY).e) (s, w)
            (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k, y'))) *
          Matrix.of fun y' y => pairReadAll Y (centreTurn Y (CentreY).e) (t, y') (t, y) :
            Matrix (Fine.wordTy (YB) ((CBaseY) (cellWv Y))) (Fine.wordTy (YB) ((CBaseY) ((HostY).obj ⊗ cellWv Y)))
              ℂ) =
      ∑ k, star (cellPairPassMat Y (HostY).obj (z, t) (s, k)) • ((sY) •
        Matrix.of fun w y => pairReadAll Y (((α_ (HostY).obj (HostY).obj (cellWv Y)).inv ≫
          ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y)) ≫ centreTurn Y (CentreY).e) (s, w)
            (s, (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm (k, y))) := by
  have hℓ := centreTurn_actual Y (zWordCode Y).he
  have hWv : cellWireWords Y (cellWv Y) := rfl
  have hX : (((HostY).obj ◁ centreTurn Y (CentreY).e) ≫ centreTurn Y (CentreY).e).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerLeft_mem _ hℓ) hℓ
  have hφ : ((α_ (HostY).obj (HostY).obj (cellWv Y)).inv ≫ ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y)).hom ∈
      (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _)
      ((EActY).whiskerRight_mem _ (zWordCode Y).hmu)
  have hφℓ := (EActY).comp_mem hφ hℓ
  have hc := (congrArg (fun f => f.hom ∈ (EActY).actual) (centreTurn_sq Y)).mp hX
  have hsq := pairReadAll_square_pins_lift Y hWv hℓ hℓ
    (φ := 𝟙 ((HostY).obj ⊗ ((HostY).obj ⊗ cellWv Y)))
    ((EActY).id_mem (Detectors.Alpha.aread (LObjY) ((HostY).obj ⊗ ((HostY).obj ⊗ cellWv Y)))) hX
    (Category.id_comp _).symm s z t
  have e1 := (Category.id_comp (((HostY).obj ◁ centreTurn Y (CentreY).e) ≫ centreTurn Y (CentreY).e)).trans
    (centreTurn_sq Y)
  refine hsq.trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
  ext w y
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact (congrArg (fun f => pairReadAll Y f _ _) e1).trans (pairReadAll_smul Y hφℓ hc _ _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
