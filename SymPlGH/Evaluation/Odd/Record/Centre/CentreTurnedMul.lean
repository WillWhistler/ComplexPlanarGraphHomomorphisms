module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedStrand
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseFlip

/-!
# The turned host action is a left action of the host for the product crossed by its self-passage (Lemma 15.17)

Lemma 15.17 (`κ = ρ c`), Lemma 15.17, Section 15 (the braid relations).

The turned action of the host on `Wᵛ` (`hostTurn`: the host passes `Wᵛ`, then the right leg of its chart) is a left
action for the product `τ ≫ s μ₀` crossed by the self-passage `τ` of the host (`hostTurn_mul`): the leg is a right
action for `s μ₀` (`cellLegR_hostChartU_mul`), the passage of the host through `Wᵛ` is natural for the leg through
`τ` (`hostPass_natural_legU`, the cable of the passages), and the passage passes `τ ≫ s μ₀` as the cable of its inputs
(the braid relation of the host through `Wᵛ`, `selfPass_flips_of_natural`, and the host passing its product through
the letter, `cellHost_wire_mulFlip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A product passing `T` as the cable of its inputs, times a scalar, still does. -/
theorem MulFlip.smul {X : DetectorPassage d} {m : X.obj ⊗ X.obj ⟶ X.obj} {T : C} (h : X.MulFlip m T) (s : ℂ) :
    X.MulFlip (s • m) T := by
  unfold DetectorPassage.MulFlip at *
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, h]

/-- A product passing `T` as the cable of its inputs, divided by an invertible scalar, still does. -/
alias MulFlip.of_smul := SymPlGH.Decision.Spaces.Pair.DetectorPassage.mulFlip_of_smul

/-- **The braid relation of a detector through `T` in the passing slot**: when the passage through `T` is natural for
itself, the self-passage maps the cable to the cable. -/
theorem selfPass_flips_of_natural (X : DetectorPassage d) (T : C) (h : X.Natural (X.pass T)) :
    Flips (cable X X) (cable X X) (X.pass X.obj) T := by
  unfold Natural at h
  first | rw [X.tensor, X.tensor] at h | (rw [X.tensor] at h; dsimp only at h; rw [X.tensor] at h)
  unfold Flips
  change (X.pass X.obj ▷ T) ≫ cablePass X X T = cablePass X X T ≫ (T ◁ X.pass X.obj)
  unfold cablePass
  have h' := congrArg (fun t => (α_ X.obj X.obj T).hom ≫ t ≫ (α_ T X.obj X.obj).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc] at h'
  simpa only [Category.assoc] using h'.symm

/-- A product crossed by a map of cables still passes as the cable of its inputs. -/
theorem MulFlip.of_flips {X : DetectorPassage d} {τ : X.obj ⊗ X.obj ⟶ X.obj ⊗ X.obj}
    {m : X.obj ⊗ X.obj ⟶ X.obj} {T : C} (hτ : Flips (cable X X) (cable X X) τ T) (hm : X.MulFlip m T) :
    X.MulFlip (τ ≫ m) T :=
  Flips.comp hτ hm

/-- **A right action turned to the left by the passage of a detector is a left action for the product crossed by the
self-passage** (Lemma 15.17): for `hR` a right action for `s μ₀`, natural for the passage of `X`, the
passage of `X` through `W` natural for itself and `μ₀` passing `W` as the cable of its inputs,
`((τ ≫ s μ₀) ▷ W) ℓ = α (X ◁ ℓ) ℓ` for `ℓ = X.pass W ≫ hR`, `τ = X.pass X.obj`. -/
theorem turned_mul_of_natural (X : DetectorPassage d) {W : C} (hR : W ⊗ X.obj ⟶ W) (m₀ : X.obj ⊗ X.obj ⟶ X.obj)
    (s : ℂ) (hmod : (hR ▷ X.obj) ≫ hR = (α_ W X.obj X.obj).hom ≫ (W ◁ (s • m₀)) ≫ hR)
    (hnat : X.Natural hR) (hpass : X.Natural (X.pass W)) (hflip : X.MulFlip m₀ W) :
    ((X.pass X.obj ≫ (s • m₀)) ▷ W) ≫ (X.pass W ≫ hR) =
      (α_ X.obj X.obj W).hom ≫ (X.obj ◁ (X.pass W ≫ hR)) ≫ (X.pass W ≫ hR) := by
  have hm : (W ◁ (s • m₀)) ≫ hR = (α_ W X.obj X.obj).inv ≫ (hR ▷ X.obj) ≫ hR := by
    rw [hmod, Iso.inv_hom_id_assoc]
  have hn : (X.obj ◁ hR) ≫ X.pass W = (α_ X.obj W X.obj).inv ≫ (X.pass W ▷ X.obj) ≫ (α_ W X.obj X.obj).hom ≫
      (W ◁ X.pass X.obj) ≫ (α_ W X.obj X.obj).inv ≫ (hR ▷ X.obj) := by
    have h := hnat
    unfold Natural at h
    rw [X.tensor] at h
    simpa only [Category.assoc] using h
  have hτ := selfPass_flips_of_natural X W hpass
  have hp := MulFlip.of_flips hτ (hflip.smul s)
  unfold MulFlip cablePass at hp
  exact SymPlGH.Evaluation.Odd.Chains.turnLeftAct_mul hm hn (by simpa only [Category.assoc] using hp)

end SymPlGH.Decision.Spaces.Pair.DetectorPassage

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
  Notation.ιP Notation.MP

/-! ### The turned action is a left action -/

set_option maxHeartbeats 1600000 in
/-- **The host passes its unscaled product through `Wᵛ` as the cable of its inputs.** -/
theorem hostMul₀_mulFlip_Wv : (BraidedY).hostDetector.MulFlip (Mul₀Y) (cellWv Y) := by
  have ht : 0 < ((VacY) true).s := by
    change (0 : ℝ) < (((cellVacScale Y.M Y.d true : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos Y.M Y.d true))
  have hf : 0 < ((VacY) false).s := by
    change (0 : ℝ) < (((cellVacScale Y.M Y.d false : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos Y.M Y.d false))
  have h1 := Detectors.Alpha.rangeClosure_k_mul_k' ht
  have h2 := Detectors.Alpha.rangeClosure_k_mul_k' hf
  have hk : (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s) *
      (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s) = 1 := by
    calc (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s) *
          (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s)
        = (RangeClosure.k ((VacY) true).s * RangeClosure.k' ((VacY) true).s) *
            (RangeClosure.k ((VacY) false).s * RangeClosure.k' ((VacY) false).s) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  exact DetectorPassage.MulFlip.of_smul (cellHost_wire_mulFlip Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm (Sum.inl true))
    (cellHost_mul_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm) hk

set_option maxHeartbeats 1600000 in
/-- **The turned action of the host on `Wᵛ` is a left action for the product crossed by the self-passage of the
host** (Lemma 15.17): `((τ ≫ s μ₀) ▷ Wᵛ) ℓ = α (H ◁ ℓ) ℓ`, `τ` the passage of the host through itself. -/
theorem hostTurn_mul :
    (((BraidedY).hostDetector.pass (HostY).obj ≫ ((sY) • (Mul₀Y))) ▷ cellWv Y) ≫ hostTurn Y =
      (α_ (HostY).obj (HostY).obj (cellWv Y)).hom ≫ ((HostY).obj ◁ hostTurn Y) ≫ hostTurn Y :=
  DetectorPassage.turned_mul_of_natural (BraidedY).hostDetector (cellLegR Y (hostChartU Y)) (Mul₀Y) (sY)
    (cellLegR_hostChartU_mul Y) (hostPass_natural_legU Y) ((BraidedY).hostDetector_natural_pass (cellWv Y))
    (hostMul₀_mulFlip_Wv Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
