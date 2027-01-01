module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The uncut host of the cell as a code on its word, its block dimension and the square root of it (Lemma 15.16)

Section 15 (at the support pair the host is its own host), Lemma 15.16 (the
vacuum with its product and unit), Lemma 15.17 (`d_B = dim B_i` counts vectors in the
algebra; the scales `d_B^(±1/2)`), Lemma 15.23 (the entries of the datum lie in a number field),
Lemma 15.25 (the conjugation roots).

At the cell of a support pair (`RNatCell`):

* `wholeHostCode`: **the uncut host of the cell as a code on its word** (`CellWordCode`): the projection `1`, the
  unscaled product and unit of the host, with the scales `k_t k_f` of the product and `k'_t k'_f` of the unit, values of
  nonzero elements of the field of the presentation (`hostScaleA_field`, `hostScaleB_field`);
* `hostDB`: the block dimension of the components of the identity of the cell, and `hostDB_root`: its square root is
  the value of an element of the field of the presentation, `d_B` being a square or twice a square on a component
  acting nonzero on the host (`Centres.dB_sq_or_two_mul_sq`, `Centres.exists_sqrt_dB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY
  Notation.HostY Notation.CentresOneY Notation.EActY Notation.Mul₀Y_3 Notation.Unit₀Y_3

/-- The scale of the product of the host: the product of the scales of the products of the two vacua. -/
abbrev hostScaleA : ℂ := RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s

/-- The scale of the unit of the host: the product of the scales of the units of the two vacua. -/
abbrev hostScaleB : ℂ := RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s

/-- **The two scales of the host multiply to one.** -/
theorem hostScale_ab : hostScaleA Y * hostScaleB Y = 1 := by
  have ht : 0 < ((VacY) true).s := by
    change (0 : ℝ) < (((cellVacScale Y.M Y.d true : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos Y.M Y.d true))
  have hf : 0 < ((VacY) false).s := by
    change (0 : ℝ) < (((cellVacScale Y.M Y.d false : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos Y.M Y.d false))
  have h1 := Detectors.Alpha.rangeClosure_k_mul_k' ht
  have h2 := Detectors.Alpha.rangeClosure_k_mul_k' hf
  unfold hostScaleA hostScaleB
  calc RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s *
        (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s)
      = (RangeClosure.k ((VacY) true).s * RangeClosure.k' ((VacY) true).s) *
          (RangeClosure.k ((VacY) false).s * RangeClosure.k' ((VacY) false).s) := by ring
    _ = 1 := by rw [h1, h2, one_mul]

/-- **The scale of the product of the host is the value of a nonzero element of the field** (Section 15): the product of
the conjugation roots `√s_t √s_f` (`exists_kScale`). -/
theorem hostScaleA_field :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = hostScaleA Y := by
  obtain ⟨t₁, h₁⟩ := exists_kScale Y true
  obtain ⟨t₂, h₂⟩ := exists_kScale Y false
  have hv : D.presentation.field.complexEmbedding (t₁ * t₂) = hostScaleA Y := by rw [map_mul, h₁, h₂]
  refine ⟨t₁ * t₂, fun h0 => ?_, hv⟩
  have hab := hostScale_ab Y
  rw [← hv, h0, map_zero, zero_mul] at hab
  exact zero_ne_one hab

/-- **The scale of the unit of the host is the value of a nonzero element of the field** (Section 15): the inverse of
the scale of the product. -/
theorem hostScaleB_field :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = hostScaleB Y :=
  exists_ne_zero_of_value_mul_eq_one D.presentation.field.complexEmbedding (hostScaleA_field Y) (hostScale_ab Y)

/-- **The uncut host of the cell as a code on its word** (Lemma 15.16): the range vacuum of the host at
the projection `1` (`cellHostRange`), with the unscaled product and unit of the host, actual, and the scales
`k_t k_f`, `k'_t k'_f` in the field. -/
noncomputable def wholeHostCode : CellWordCode Y (HostY).obj (cellHostRange Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
    Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm).e
    (Mul₀Y) (Unit₀Y) :=
  CellWordCode.ofRangePassage Y (cellHostRange Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
    Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm).toRangePassage
    (Detectors.Alpha.liftHost_mul_eq (D := ExtY) (S := (ExtY).side) (side := id)
      (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
      (FixY) (HutY) Y.vacLaw (VacY) Y.symm)
    (Detectors.Alpha.liftHost_unit_eq (D := ExtY) (S := (ExtY).side) (side := id)
      (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
      (FixY) (HutY) Y.vacLaw (VacY) Y.symm)
    (hostScale_ab Y) (by exact (EActY).id_mem _)
    (Detectors.Alpha.liftHostMul₀_actual (D := ExtY) (S := (ExtY).side) (side := id)
      (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
      (FixY) (HutY) Y.vacLaw (VacY) Y.symm)
    (Detectors.Alpha.liftHostUnit₀_actual (D := ExtY) (S := (ExtY).side) (side := id)
      (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
      (FixY) (HutY) Y.vacLaw (VacY) Y.symm)
    (hostScaleA_field Y) (hostScaleB_field Y)

/-- The projection of the uncut host code is the identity. -/
theorem wholeHostCode_e : (cellHostRange Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
    Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm).e = 𝟙 _ := rfl

/-- **The block dimension of the host of the cell**: that of the components of the identity of the cell. -/
abbrev hostDB : ℕ := (CentresOneY).dB

/-- **The square root of the block dimension of the host is the value of an element of the field of the
presentation** (Section 15). -/
theorem hostDB_root : ∃ t : D.presentation.field.K,
    D.presentation.field.complexEmbedding t = ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ) := by
  obtain ⟨i, hi⟩ := Detectors.Alpha.LiftCentres.exists_lact_ne_zero (CentresOneY) (host_lact_one_ne_zero Y)
  exact liftCentres_exists_sqrt_dB Y (CentresOneY) i hi
    (Detectors.Alpha.LiftCentres.dB_sq_or_two_mul_sq (CentresOneY) i hi)

end SymPlGH.Evaluation.Odd.Record.RNatCell
