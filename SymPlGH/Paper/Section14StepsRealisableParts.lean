module

public import SymPlGH.Paper.Section14StepsRealisableAlgebra
public import SymPlGH.Paper.WireLabelsAbsoluteValues

/-!
# The parts of a channel (Section 14.6, Lemma 14.18, the parts of the weight)

For a channel `Φ` on the colour wire of a side whose commutant of the range of `Ψ = Φ^*Φ` lies in the algebra of
the side, the minimal projections `E'_k` of that commutant are flat code atoms: their two adjacent readings `Bm`,
`F` are read off the realisable maps `cp^* Ch(Ψ) cp` and `cp^* Ψ cp` of the colour wire, which are torsion. So
(`channel_parts`) the `E'_k` all have one rank `m`, and `E'_0` is the sum of the averaging projections of sets of
`r_Φ` colours, `r_Φ` the number of the `E'_k` (the step `Absolute values' for these atoms).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsDisplacement
open scoped Kronecker ComplexOrder ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

theorem hasTorsionRatios_smul {α : Type} {g : α → ℂ} (h : SymPlGH.HasTorsionRatios g) (a : ℂ) (ha : a ≠ 0) :
    SymPlGH.HasTorsionRatios (fun i => a * g i) := by
  intro i j hi hj
  have hi' : g i ≠ 0 := fun h0 => hi (by simp [h0])
  have hj' : g j ≠ 0 := fun h0 => hj (by simp [h0])
  have e : a * g i / (a * g j) = g i / g j := by field_simp
  rw [e]; exact h i j hi' hj'

theorem trace_E {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d) (g : Fin r) : trace (A.E g) = (d : ℂ) := by
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have hdiag : ∀ a, A.E g a a = (r : ℂ)⁻¹ := by
    intro a
    rw [A.E_eq, if_pos rfl, mul_comm]; exact A.v_abs g a
  rw [trace]
  simp only [diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_eq A]; push_cast; field_simp

/-- **The parts of a channel.** -/
theorem channel_partsM (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) [Nonempty (Fin q)]
    (finite : FiniteAt D (neutralChannelWord side)) {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d)
    {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ)
    (hG : IsMatrixChannel D (controlWire D c) G)
    (hleast : ∀ Y ∈ StepsCommutant.comm {X | psi G X = X}, ∃ cf, Y = StepsCommutant.comb A cf) :
    ∃ m : ℕ, 0 < m ∧ (∀ k, trace (StepsCommutant.Ep A {X | psi G X = X} k) = (m : ℂ)) ∧
      ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (part : Fin q → Q),
        (∀ q', (Finset.univ.filter fun x => part x = q').card =
          Fintype.card (StepsCommutant.Cls A {X | psi G X = X})) ∧
        ∀ x z, StepsCommutant.Ep A {X | psi G X = X} (Quotient.mk _ 0) x z =
          if part x = part z then ((Fintype.card (StepsCommutant.Cls A {X | psi G X = X}) : ℂ))⁻¹ else 0 := by
  classical
  -- the traces
  have trEp : ∀ k, trace (StepsCommutant.Ep A {X | psi G X = X} k) =
      (((Finset.univ.filter fun g : Fin r => (Quotient.mk _ g : StepsCommutant.Cls A {X | psi G X = X}) = k).card
        * d : ℕ) : ℂ) := by
    intro k
    simp only [StepsCommutant.Ep, StepsCommutant.comb, StepsCommutant.ind, trace_sum, trace_smul, trace_E,
      smul_eq_mul, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  set m := (Finset.univ.filter fun g : Fin r =>
    (Quotient.mk _ g : StepsCommutant.Cls A {X | psi G X = X}) = Quotient.mk _ 0).card * d with hmdef
  have hrank : ∀ k, trace (StepsCommutant.Ep A {X | psi G X = X} k) = (m : ℂ) := by
    intro k
    rw [trace_Ep_eqM D c entryPeriod positive periodic finite A G hG hleast k (Quotient.mk _ 0), trEp]
  have hdpos : 0 < d := by
    have h := card_eq A
    have : 0 < Fintype.card (Fin q) := Fintype.card_pos
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, mul_zero] at h; omega
    · exact h0
  have hm : 0 < m := by
    refine Nat.mul_pos (Finset.card_pos.mpr ⟨0, by simp⟩) hdpos
  -- the flat code atoms
  have dim : Fintype.card (StepsCommutant.Cls A {X | psi G X = X}) * m = Fintype.card (Fin q) := by
    have h := congrArg trace (StepsCommutant.sum_Ep A {X | psi G X = X})
    rw [trace_sum, trace_one] at h
    simp only [hrank, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact_mod_cast h
  let Cw : SymPlGH.Evaluation.Structural.CodeAtoms (Fin q) :=
    { A := StepsCommutant.Cls A {X | psi G X = X}
      vac := Quotient.mk _ 0
      P := StepsCommutant.Ep A {X | psi G X = X}
      idem := fun k => by rw [StepsCommutant.Ep_mul, if_pos rfl]
      herm := StepsCommutant.Ep_herm A _
      orth := fun {a b} h => by rw [StepsCommutant.Ep_mul, if_neg h]
      total := StepsCommutant.sum_Ep A _
      d := m
      d_pos := hm
      rank := hrank
      dim := dim
      unit := by rw [StepsCommutant.Ep_mulVec_one, if_pos rfl] }
  -- the two adjacent readings are torsion
  have hΨ := supportedAnchoredExpectation_psiM D c entryPeriod positive periodic hG finite
  have fin := hG.finitePowerRays_psi entryPeriod positive periodic finite
  have iso := (controlWire D c).iso
  have pairIso := orderedProductChart_isometry _ _ iso iso
  have cup := wireCup_mem_bank_of_copy iso (controlWire_copy_current D c) (controlWire_ones_current D c)
  have cap := wireCap_mem_bank_of_copyAdj (controlWire D c).chart iso (controlWire_copyAdj_current D c)
  have chM := adjacentChoi_mem_bank_of_wireCup (controlWire D c).chart iso (controlWire_wire_current D c)
    cup cap hΨ.placed
  have pairC : (orderedProductChart (controlWire D c).chart (controlWire D c).chart)ᴴ *
      orderedProductChart (controlWire D c).chart (controlWire D c).chart = @OfNat.ofNat _ 1
        (@One.toOfNat1 _ (@Matrix.one (Fin q × Fin q) ℂ (fun a b => Classical.propDecidable (a = b)) _ _)) := by
    rw [pairIso]; ext i j; simp only [Matrix.one_apply]; split_ifs <;> rfl
  have sand : ∀ {M : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ},
      M ∈ D.residuePalette.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
        (orderedProductChart (controlWire D c).chart (controlWire D c).chart)
        (orderedProductChart (controlWire D c).chart (controlWire D c).chart) →
      (copyingTensor (Fin q))ᴴ * M * copyingTensor (Fin q) ∈
        D.residuePalette.currentCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0
          (controlWire D c).chart (controlWire D c).chart := by
    intro M hM
    have h1 := D.residuePalette.currentCodeMapBank_series pairC (controlWire_copy_current D c) hM
    have h2 := D.residuePalette.currentCodeMapBank_series pairC h1 (controlWire_copyAdj_current D c)
    simpa only [Matrix.mul_assoc] using h2
  have hs : sopPsi G = sop (StepsCommutant.Ep A {X | psi G X = X}) := by
    apply matrix_ext_vecE
    intro X
    rw [sopPsi_mulVec, sop_mulVec, StepsCommutant.psi_eq_sandwich A G hG.tp hG.unital fin hleast]
    congr 1
    simp only [StepsCommutant.sandwich, kraus, StepsCommutant.Ep_herm]
  have diagR : ∀ k x, conj (StepsCommutant.Ep A {X | psi G X = X} k x x) = StepsCommutant.Ep A _ k x x := by
    intro k x
    have h := congrFun (congrFun (StepsCommutant.Ep_herm A {X | psi G X = X} k) x) x
    rwa [conjTranspose_apply] at h
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have flat : Cw.FlatInput := by
    constructor
    · have t := controlWire_torsion D c finite _ (sand chM)
      have t' := hasTorsionRatios_smul t ((m : ℂ)⁻¹) (inv_ne_zero hmne)
      have e : Cw.bm = fun p : Fin q × Fin q => (m : ℂ)⁻¹ *
          ((copyingTensor (Fin q))ᴴ * adjacentChoiOperator (sopPsi G) * copyingTensor (Fin q)) p.1 p.2 := by
        funext p
        rw [LabelWireLabels.copyingTensor_sandwich_apply, hs]
        simp only [SymPlGH.Evaluation.Structural.CodeAtoms.bm, adjacentChoiOperator, sop, Matrix.of_apply,
          Finset.mul_sum, Cw]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Complex.star_def, diagR]; ring
      rw [e]
      exact LabelWireLabels.finitePointwiseRays_of_hasTorsionRatios t'
    · have t := controlWire_torsion D c finite _ (sand hΨ.placed)
      have t' := hasTorsionRatios_smul t ((m : ℂ)⁻¹) (inv_ne_zero hmne)
      have e : Cw.fm = fun p : Fin q × Fin q => (m : ℂ)⁻¹ *
          ((copyingTensor (Fin q))ᴴ * sopPsi G * copyingTensor (Fin q)) p.1 p.2 := by
        funext p
        rw [LabelWireLabels.copyingTensor_sandwich_apply, hs]
        simp only [SymPlGH.Evaluation.Structural.CodeAtoms.fm, sop, Matrix.of_apply, Finset.mul_sum, Cw]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.mul_conj]; ring
      rw [e]
      exact LabelWireLabels.finitePointwiseRays_of_hasTorsionRatios t'
  -- the parts, by the step `Absolute values'
  let n := Fintype.card (StepsCommutant.Cls A {X | psi G X = X})
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e0 : Fin n ≃ StepsCommutant.Cls A {X | psi G X = X} := (Fintype.equivFin _).symm
  let e : Fin n ≃ StepsCommutant.Cls A {X | psi G X = X} := e0.trans (Equiv.swap (e0 0) (Quotient.mk _ 0))
  have he0 : e 0 = Quotient.mk _ 0 := by simp [e]
  obtain ⟨d', A', hA'⟩ := sideAlgebra_of_atoms (fun g => StepsCommutant.Ep A {X | psi G X = X} (e g))
    (fun g => StepsCommutant.Ep_herm A _ (e g))
    (fun g h => by simp only [StepsCommutant.Ep_mul, e.injective.eq_iff])
    (by rw [Equiv.sum_comp e (fun k => StepsCommutant.Ep A {X | psi G X = X} k)]; exact StepsCommutant.sum_Ep A _)
    (by simp only [he0]; rw [StepsCommutant.Ep_mulVec_one, if_pos rfl])
    (fun g x y h => by simpa [Cw, n] using Cw.norm_eq_of_ne_zero flat (e g) h)
    (fun g x y => by simp only [he0]; exact Cw.ne_zero_iff_vac_ne_zero flat (e g) x y)
  refine ⟨m, hm, hrank, Fin d', inferInstance, inferInstance, A'.part, A'.part_card, fun x z => ?_⟩
  have h := A'.E_zero x z
  rw [hA' 0, he0] at h
  exact h

/-- **The parts of a channel**, for channels. -/
theorem channel_parts (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) [Nonempty (Fin q)]
    (finite : FiniteAt D (neutralChannelWord side)) {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d)
    {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ) (hG : IsChannel D (controlWire D c) G)
    (hleast : ∀ Y ∈ StepsCommutant.comm {X | psi G X = X}, ∃ cf, Y = StepsCommutant.comb A cf) :
    ∃ m : ℕ, 0 < m ∧ (∀ k, trace (StepsCommutant.Ep A {X | psi G X = X} k) = (m : ℂ)) ∧
      ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (part : Fin q → Q),
        (∀ q', (Finset.univ.filter fun x => part x = q').card =
          Fintype.card (StepsCommutant.Cls A {X | psi G X = X})) ∧
        ∀ x z, StepsCommutant.Ep A {X | psi G X = X} (Quotient.mk _ 0) x z =
          if part x = part z then ((Fintype.card (StepsCommutant.Cls A {X | psi G X = X}) : ℂ))⁻¹ else 0 :=
  channel_partsM D c entryPeriod positive periodic finite A G (hG.toMatrix entryPeriod positive periodic) hleast

end SymPlGH.Paper.StepsFiveWire
