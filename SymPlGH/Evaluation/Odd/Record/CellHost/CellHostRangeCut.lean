module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Structure.RangePassageCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The crossing laws of a range vacuum on a code of the cell, cut by the projection (Lemmas 15.16 and 15.17)

Lemmas 15.17 and 15.16.

For a code on a word over the alphabet of the cell and a range vacuum on the word with the projection of the code,
the product and the unit scaled by the scales of the code, the self-passage satisfies the crossing laws of a vacuum
written with the projection beside it and after the associators (`rangePassage_cut_supp`, …, `rangePassage_cut_braid`),
the forms in which the realized crossing takes them (`CellHostCrossReal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

variable {q : ℕ} {P : SymPlGH.TwoSorted.Presentation q q} {R₀ : SymPlGH.TwoSorted.ResiduePalette P}
  {D : SymPlGH.TwoSorted.FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (SymPlGH.TwoSorted.FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : SymPlGH.TwoSorted.FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.AWd

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-! ### The crossing laws of the self-passage of a range vacuum on the code, cut by the projection -/

section RangePassage

variable {K} (B : Structure.RangePassage (AWd) U) (hBe : B.e = e) (hBm : B.mul = K.a • mu)
  (hBu : B.unit = K.b • u)

include hBe in
/-- The self-passage of a range vacuum with the projection of the code is supported on `e ⊗ e`. -/
theorem rangePassage_cut_supp : (e ⊗ₘ e) ≫ B.self ≫ (e ⊗ₘ e) = B.self := by
  subst hBe
  exact B.self_supp

include hBe in
/-- The self-passage of a range vacuum with the projection of the code is unitary on `e ⊗ e`. -/
theorem rangePassage_cut_unitary : B.self ≫ (AWd).adjoint B.self = e ⊗ₘ e := by
  subst hBe
  exact B.self_unitary

include hBe in
/-- The self-passage of a range vacuum with the projection of the code is an involution on `e ⊗ e`. -/
theorem rangePassage_cut_inv : B.self ≫ B.self = e ⊗ₘ e := by
  subst hBe
  exact B.self_self

set_option maxHeartbeats 1280000 in
include hBe hBu in
/-- **The self-passage of a range vacuum is natural for the unscaled unit of the code**, cut by the projection. -/
theorem rangePassage_cut_unit : (λ_ U).inv ≫ (u ⊗ₘ e) ≫ B.self = e ≫ (ρ_ U).inv ≫ (e ⊗ₘ u) := by
  subst hBe
  have hb : K.b ≠ 0 := right_ne_zero_of_mul_eq_one K.hab
  have h := B.self_unit
  rw [hBu] at h
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul] at h
  rw [← CrossCut.whiskerRight_comp B.e_idem B.self_supp, ← CrossCut.unit_rhs B.e_idem]
  exact smul_right_injective _ hb h

set_option maxHeartbeats 3460000 in
include hBe hBm in
/-- **The self-passage of a range vacuum is natural for the unscaled product of the code**, cut by the
projection. -/
theorem rangePassage_cut_mul : (mu ⊗ₘ e) ≫ B.self = ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ B.self) ≫
    ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫ (B.self ⊗ₘ e) ≫ ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ mu) := by
  subst hBe
  have ha : K.a ≠ 0 := left_ne_zero_of_mul_eq_one K.hab
  have h := B.self_mul
  rw [hBm] at h
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul] at h
  rw [← CrossCut.whiskerRight_comp B.e_idem B.self_supp,
    ← CrossCut.mul_rhs B.e_idem B.self_supp (CellWordCode.tensor_mul K)]
  exact smul_right_injective _ ha h

set_option maxHeartbeats 2200000 in
include hBe in
/-- **The self-passage of a range vacuum satisfies the braid relation**, cut by the projections. -/
theorem rangePassage_cut_braid : (B.self ⊗ₘ e) ≫ ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ B.self) ≫
      ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫ (B.self ⊗ₘ e) ≫ ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) =
    ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ B.self) ≫ ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫ (B.self ⊗ₘ e) ≫
      ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ B.self) := by
  subst hBe
  have hr : (α_ U U U).hom ≫ (U ◁ B.self) ≫ (α_ U U U).inv ≫ (B.self ▷ U) ≫ (α_ U U U).hom ≫ (U ◁ B.self) =
      ((α_ U U U).hom ≫ (U ◁ B.self) ≫ (α_ U U U).inv ≫ (B.self ▷ U) ≫ (α_ U U U).hom) ≫ (U ◁ B.self) := by
    simp only [Category.assoc]
  exact (CrossCut.braid_lhs B.e_idem B.self_supp).symm.trans
    (B.self_braid.trans (hr.trans ((CrossCut.braid_rhs B.e_idem B.self_supp).trans
      (by simp only [Category.assoc]))))

end RangePassage

/-! ### The laws of a self-crossing cut from the self-passage -/

section CutSelf

variable {K} (B : Structure.RangePassage (AWd) U) (hBe : B.e = e) (hBm : B.mul = K.a • mu)
  (hBu : B.unit = K.b • u) {S : U ⊗ U ⟶ U ⊗ U} (hS : S = B.self)

open scoped Notation.SX

include hBe hS in
/-- A self-crossing cut by the projection on both sides from the self-passage is the self-passage. -/
theorem rangePassage_cutSelf_eq : SX = B.self := by
  subst hBe hS
  exact B.self_supp

include hBe hS in
/-- The cut self-crossing is supported on `e ⊗ e`. -/
theorem rangePassage_cutSelf_supp : (e ⊗ₘ e) ≫ SX ≫ (e ⊗ₘ e) = SX := by
  rw [rangePassage_cutSelf_eq Y B hBe hS]
  exact rangePassage_cut_supp Y B hBe

set_option maxHeartbeats 910000 in
include hBe hS in
/-- The cut self-crossing is unitary on `e ⊗ e`. -/
theorem rangePassage_cutSelf_unitary : SX ≫ (AWd).adjoint SX = e ⊗ₘ e := by
  rw [rangePassage_cutSelf_eq Y B hBe hS]
  exact rangePassage_cut_unitary Y B hBe

include hBe hS in
/-- The cut self-crossing is an involution on `e ⊗ e`. -/
theorem rangePassage_cutSelf_inv : SX ≫ SX = e ⊗ₘ e := by
  rw [rangePassage_cutSelf_eq Y B hBe hS]
  exact rangePassage_cut_inv Y B hBe

set_option maxHeartbeats 340000 in
include hBe hBu hS in
/-- The cut self-crossing is natural for the unscaled unit, cut by the projection. -/
theorem rangePassage_cutSelf_unit : (λ_ U).inv ≫ (u ⊗ₘ e) ≫ SX = e ≫ (ρ_ U).inv ≫ (e ⊗ₘ u) := by
  rw [rangePassage_cutSelf_eq Y B hBe hS]
  exact rangePassage_cut_unit Y B hBe hBu

set_option maxHeartbeats 1130000 in
include hBe hBm hS in
/-- The cut self-crossing is natural for the unscaled product, cut by the projection. -/
theorem rangePassage_cutSelf_mul : (mu ⊗ₘ e) ≫ SX = ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ SX) ≫
    ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫ (SX ⊗ₘ e) ≫ ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ mu) := by
  rw [rangePassage_cutSelf_eq Y B hBe hS]
  exact rangePassage_cut_mul Y B hBe hBm

set_option maxHeartbeats 2170000 in
include hBe hS in
/-- The cut self-crossing satisfies the braid relation, cut by the projections. -/
theorem rangePassage_cutSelf_braid : (SX ⊗ₘ e) ≫ ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ SX) ≫
      ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫ (SX ⊗ₘ e) ≫ ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) =
    ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ SX) ≫ ((α_ U U U).inv ≫ ((e ⊗ₘ e) ⊗ₘ e)) ≫ (SX ⊗ₘ e) ≫
      ((α_ U U U).hom ≫ (e ⊗ₘ (e ⊗ₘ e))) ≫ (e ⊗ₘ SX) := by
  rw [rangePassage_cutSelf_eq Y B hBe hS]
  exact rangePassage_cut_braid Y B hBe

end CutSelf

end RNatCell

end SymPlGH.Evaluation.Odd.Record
