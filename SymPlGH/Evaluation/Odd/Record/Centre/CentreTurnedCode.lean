module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The turned action of the centre carries the product of the code of the centre (Lemma 15.17)

Lemma 15.17 (the code of the centre: the product `√d_B (Z ⊗ Z) m Z`), Lemma 15.17 (the
turned action `κ = ρ c`; the centre is closed under the product and crossed central), Lemma 15.17.

For the turned action `ℓ = (e ▷ Wᵛ) ≫ hostTurn` of the centre projection `e = Z`, the unscaled product
`μ = (Z ⊗ Z) μ₀ Z` of the code of the centre acts as the composite of two actions up to the scale `s` of `W.dualEnd`:
`s ((μ ▷ Wᵛ) ℓ) = α (H ◁ ℓ) ℓ` (`centreTurn_mul`). The generic form is `Chains.turned_centre_mul`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- A relation `f ≫ mul ≫ Z = f ≫ mul` for `mul = k μ₀`, `k` invertible, holds for `μ₀`. -/
theorem closed_of_scaled {H : C} (Z : H ⟶ H) (f : H ⊗ H ⟶ H ⊗ H) (mul m₀ : H ⊗ H ⟶ H) (k k' : ℂ)
    (hk : mul = k • m₀) (hkk : k' * k = 1) (hcl : f ≫ mul ≫ Z = f ≫ mul) : f ≫ m₀ ≫ Z = f ≫ m₀ := by
  rw [hk] at hcl
  simp only [Linear.comp_smul, Linear.smul_comp] at hcl
  have h' := congrArg (fun t => k' • t) hcl
  simp only [smul_smul, hkk, one_smul] at h'
  exact h'

/-- **A turned action restricted to a central subalgebra is an action for the product itself**: for an idempotent `Z`
whose range is closed under `μ₀` and on which the crossing `τ` does not change `μ₀`, a turned left action `hT` for
`τ ≫ s μ₀` restricted by `Z` satisfies `s ((Z ⊗ Z) μ₀ Z ▷ W) (Z ▷ W) hT = α (H ◁ (Z ▷ W) hT) (Z ▷ W) hT`. -/
theorem turned_centre_mul {H W : C} (Z : H ⟶ H) (τ : H ⊗ H ⟶ H ⊗ H) (m₀ : H ⊗ H ⟶ H) (hT : H ⊗ W ⟶ W) (s : ℂ)
    (hZ : Z ≫ Z = Z) (hcl : (Z ⊗ₘ Z) ≫ m₀ ≫ Z = (Z ⊗ₘ Z) ≫ m₀) (hτ : (Z ⊗ₘ Z) ≫ τ ≫ m₀ = (Z ⊗ₘ Z) ≫ m₀)
    (hmul : ((τ ≫ (s • m₀)) ▷ W) ≫ hT = (α_ H H W).hom ≫ (H ◁ hT) ≫ hT) :
    s • ((((Z ⊗ₘ Z) ≫ m₀ ≫ Z) ▷ W) ≫ (Z ▷ W) ≫ hT) =
      (α_ H H W).hom ≫ (H ◁ ((Z ▷ W) ≫ hT)) ≫ (Z ▷ W) ≫ hT := by
  have hl : (((Z ⊗ₘ Z) ≫ m₀ ≫ Z) ▷ W) ≫ (Z ▷ W) = ((Z ⊗ₘ Z) ≫ m₀) ▷ W := by
    rw [← comp_whiskerRight, Category.assoc, Category.assoc, hZ, hcl]
  have hr : (α_ H H W).hom ≫ (H ◁ ((Z ▷ W) ≫ hT)) ≫ (Z ▷ W) ≫ hT =
      ((Z ⊗ₘ Z) ▷ W) ≫ (α_ H H W).hom ≫ (H ◁ hT) ≫ hT := by
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, ← MonoidalCategory.associator_naturality_middle_assoc,
      ← MonoidalCategory.associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
      ← MonoidalCategory.tensorHom_def']
  calc s • ((((Z ⊗ₘ Z) ≫ m₀ ≫ Z) ▷ W) ≫ (Z ▷ W) ≫ hT) = s • ((((Z ⊗ₘ Z) ≫ m₀) ▷ W) ≫ hT) := by
        rw [reassoc_of% hl]
    _ = (((Z ⊗ₘ Z) ≫ τ ≫ (s • m₀)) ▷ W) ≫ hT := by
        rw [Linear.comp_smul, Linear.comp_smul, hτ, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    _ = ((Z ⊗ₘ Z) ▷ W) ≫ ((τ ≫ (s • m₀)) ▷ W) ≫ hT := by rw [comp_whiskerRight, Category.assoc]
    _ = ((Z ⊗ₘ Z) ▷ W) ≫ (α_ H H W).hom ≫ (H ◁ hT) ≫ hT := by rw [hmul]
    _ = _ := hr.symm

/-- `turned_centre_mul` for a projection `e` equal to `Z`. -/
theorem turned_centre_mul_of_eq {H W : C} (e Z : H ⟶ H) (he : e = Z) (τ : H ⊗ H ⟶ H ⊗ H) (m₀ : H ⊗ H ⟶ H)
    (hT : H ⊗ W ⟶ W) (s : ℂ) (hZ : Z ≫ Z = Z) (hcl : (Z ⊗ₘ Z) ≫ m₀ ≫ Z = (Z ⊗ₘ Z) ≫ m₀)
    (hτ : (Z ⊗ₘ Z) ≫ τ ≫ m₀ = (Z ⊗ₘ Z) ≫ m₀)
    (hmul : ((τ ≫ (s • m₀)) ▷ W) ≫ hT = (α_ H H W).hom ≫ (H ◁ hT) ≫ hT) :
    s • ((((Z ⊗ₘ Z) ≫ m₀ ≫ Z) ▷ W) ≫ (e ▷ W) ≫ hT) =
      (α_ H H W).hom ≫ (H ◁ ((e ▷ W) ≫ hT)) ≫ (e ▷ W) ≫ hT := by
  subst he
  exact turned_centre_mul e τ m₀ hT s hZ hcl hτ hmul

end SymPlGH.Evaluation.Odd.Chains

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

/-! ### The product of the code of the centre through the turned action -/

set_option maxHeartbeats 1600000 in
/-- **The centre of the twisted vacuum is closed under the unscaled product** (Lemma 15.17). -/
theorem centre_mul₀_closed :
    ((CentreNY) ⊗ₘ (CentreNY)) ≫ (Mul₀Y) ≫ (CentreNY) = ((CentreNY) ⊗ₘ (CentreNY)) ≫ (Mul₀Y) := by
  have hcl := VacuumPassage.tensor_loopProj_mul (HostY)
  have hk := cellHost_mul_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  have ht : 0 < ((VacY) true).s := by
    change (0 : ℝ) < (((cellVacScale Y.M Y.d true : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos Y.M Y.d true))
  have hf : 0 < ((VacY) false).s := by
    change (0 : ℝ) < (((cellVacScale Y.M Y.d false : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos Y.M Y.d false))
  have h1 := Detectors.Alpha.rangeClosure_k_mul_k' ht
  have h2 := Detectors.Alpha.rangeClosure_k_mul_k' hf
  have hkk : (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s) *
      (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s) = 1 := by
    calc (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s) *
          (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s)
        = (RangeClosure.k ((VacY) true).s * RangeClosure.k' ((VacY) true).s) *
            (RangeClosure.k ((VacY) false).s * RangeClosure.k' ((VacY) false).s) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  exact Chains.closed_of_scaled (CentreNY) ((CentreNY) ⊗ₘ (CentreNY)) (HostY).mul (Mul₀Y)
    (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s)
    (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s) hk hkk hcl

set_option maxHeartbeats 1600000 in
/-- **The turned action of the centre carries the product of the code of the centre** (Lemma 15.17):
for the unscaled product `μ = (Z ⊗ Z) μ₀ Z` of the code of the centre and `ℓ = centreTurn e`, `e = Z`,
`s ((μ ▷ Wᵛ) ℓ) = α (H ◁ ℓ) ℓ`, `s` the scale of `W.dualEnd`. -/
theorem centreTurn_mul :
    (sY) • (((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e) =
      (α_ (HostY).obj (HostY).obj (cellWv Y)).hom ≫ ((HostY).obj ◁ centreTurn Y (CentreY).e) ≫
        centreTurn Y (CentreY).e := by
  have he : (CentreY).e = (CentreNY) := cellCentreLift_e Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  have hidem := cellLastCentreN_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  exact Chains.turned_centre_mul_of_eq (CentreY).e (CentreNY) he ((BraidedY).hostDetector.pass (HostY).obj)
    (Mul₀Y) (hostTurn Y) (sY) hidem (centre_mul₀_closed Y) (centre_selfPass_mul₀ Y) (hostTurn_mul Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
