module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSelf
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The centre of the twisted vacuum multiplies through the self-passage as directly (Lemma 15.17)

Lemma 15.17 (the projection onto the centre: a map into the twisted vacuum is fixed by it
exactly when the left product equals the right product after the self-passage).

On two vectors of the centre the product crossed by the self-passage of the host is the product
(`centre_selfPass_mul₀`), so on the centre the turned host action is a left action for the product itself.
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

/-- **A crossed-central idempotent multiplies through the crossing as directly**: if every map fixed by `Z` is crossed
central for `mul = k μ₀` (in particular `Z` itself), then `(Z ⊗ Z) τ μ₀ = (Z ⊗ Z) μ₀`. -/
theorem centre_cross_mul₀ {H : C} (Z : H ⟶ H) (τ : H ⊗ H ⟶ H ⊗ H) (mul m₀ : H ⊗ H ⟶ H) (k k' : ℂ)
    (hk : mul = k • m₀) (hkk : k' * k = 1) (hfix : (H ◁ Z) ≫ mul = (H ◁ Z) ≫ τ ≫ mul) :
    (Z ⊗ₘ Z) ≫ τ ≫ m₀ = (Z ⊗ₘ Z) ≫ m₀ := by
  rw [hk] at hfix
  simp only [Linear.comp_smul] at hfix
  have h' := congrArg (fun t => k' • t) hfix
  simp only [smul_smul, hkk, one_smul] at h'
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, ← h']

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
  Notation.ιP Notation.MP Notation.CentreNY


set_option maxHeartbeats 1600000 in
/-- **On the centre, the product crossed by the self-passage of the host is the product** (Lemma 15.17). -/
theorem centre_selfPass_mul₀ :
    ((CentreNY) ⊗ₘ (CentreNY)) ≫ (BraidedY).hostDetector.pass (HostY).obj ≫ (Mul₀Y) =
      ((CentreNY) ⊗ₘ (CentreNY)) ≫ (Mul₀Y) := by
  have hfix := (cellLastCentreN_fixed_iff Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm (CentreNY)).mp
    (cellLastCentreN_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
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
  have hs : (HostY).self.map = (BraidedY).hostDetector.pass (HostY).obj :=
    cellLastHostN_self_map Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  have h := Chains.centre_cross_mul₀ (CentreNY) (HostY).self.map (HostY).mul (Mul₀Y)
    (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s)
    (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s) hk hkk hfix
  exact (congrArg (fun τ => ((CentreNY) ⊗ₘ (CentreNY)) ≫ τ ≫ (Mul₀Y)) hs).symm.trans h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
