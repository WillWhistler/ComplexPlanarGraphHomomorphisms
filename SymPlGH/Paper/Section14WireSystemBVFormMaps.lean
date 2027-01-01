module

public import SymPlGH.Paper.Section14WireSystemBVForm

/-!
# The map `j_ψ` on charged strings, the runs of strings, and the channel of a side (Lemma 14.20)

* `str_runsFrom` (W3 for strings): every string of a wire system runs from `1` to `1`.
* `dispBasis_realisableC`, `jmap_scaledC`: the inclusion of a displacement wire into the matrices of the colour
  wire, and `j_ψ = d^{-1/2} B X` on its frame, are realisable up to a nonzero factor.
* `isMatrixChannel_E`: the least expectation of a side is a channel read on the matrices, when the projection onto
  the algebra of the side is realisable.
* `mem_dual_of_adj`: the matrices whose adjoints lie in `𝕄` lie in `𝕄^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsEntranceBoxes SymPlGH.Paper.StepsRuns
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsChannelBridge SymPlGH.Paper.StepsBaseVectorMap
open scoped Kronecker ComplexConjugate

section Runs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ}

theorem runsFrom_empty (a : ℤ) :
    RunsFrom C (WireType.empty : WireType ι).L (WireType.empty : WireType ι).R a a := by
  intro z yh y x
  simp only [WireType.empty, mul_ite, mul_one, mul_zero, smul_ite, smul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

end Runs

section Datum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **(W3) for strings**: every string of a wire system runs from `1` to `1`. -/
theorem str_runsFrom (S : WireSystem (blockMatrix D)) : ∀ s : Str S.T, RunsFrom (blockMatrix D) s.wt.L s.wt.R 1 1 := by
  have hp : ∀ p : S.T × Bool, RunsFrom (blockMatrix D) (S.wt p).L (S.wt p).R 1 1 := by
    rintro ⟨t, b⟩
    cases b
    · exact S.W3 t
    · exact WireType.runsFrom_dual' (S.W3 t)
  have hl : ∀ l : List (S.T × Bool), RunsFrom (blockMatrix D) (S.wire l).L (S.wire l).R 1 1 := by
    intro l
    induction l with
    | nil => exact runsFrom_empty 1
    | cons p ps ih =>
      cases ps with
      | nil => exact hp p
      | cons p' ps' => exact WireType.runsFrom_join (hp p) ih
  intro s
  induction s with
  | nil => exact runsFrom_empty 1
  | lst l => exact hl l
  | cat a b iha ihb => exact WireType.runsFrom_join iha ihb
  | dual a ih => exact WireType.runsFrom_dual' ih

variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}

/-- **The inclusion of a displacement wire into the matrices of the colour wire is realisable**, at the currents of
its frame. -/
theorem dispBasis_realisableC [Nonempty (Fin q)] (N : DisplacementWire A)
    (proj : RealisableOnMatrices (controlWire D c) (dispProj N)) :
    RealisableC (dispFrameC (controlWire D c) N proj) (prodC (controlCWire D c) (controlCWire D c).dual)
      (dispBasis N) := by
  obtain ⟨G, s, hs, tab⟩ := FramedWire.unit_current (dispFrame (controlWire D c) N proj)
  have key : (controlWire D c).matricesChart * dispBasis N * (1 : Matrix (Fin r) (Fin r) ℂ) *
      ((controlWire D c).matricesChart * dispBasis N)ᴴ =
      (controlWire D c).matricesChart * dispBasis N * ((controlWire D c).matricesChart * dispBasis N)ᴴ := by
    rw [Matrix.mul_one]
  have hz := matricesC_cur c
  unfold RealisableC
  rw [hz]
  exact ⟨G, s, hs, tab.trans (congrArg _ key)⟩

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **`j_ψ` is realisable up to a nonzero factor** from the frame of a displacement wire to a charged wire. -/
theorem jmap_scaledC [Nonempty (Fin q)] (Wy : ChargedWire D Y) {f : Matrix (Y × Fin q) (Fin q × Y) ℂ}
    (hf : RealisablePassageC (controlCWire D c) Wy f) {ψ : Y → ℂ} (hψ : RealisableVector Wy ψ)
    (N : DisplacementWire A) (proj : RealisableOnMatrices (controlWire D c) (dispProj N)) :
    ∃ e : ℂ, e ≠ 0 ∧ RealisableC (dispFrameC (controlWire D c) N proj) Wy (e • jmap (passageBlock f) ψ N) := by
  obtain ⟨e, he, hB⟩ := passCap_scaledC c Wy hf hψ
  have h := RealisableC.comp (dispBasis_realisableC c N proj) hB
  have hs : StepsDisplacement.sqd d ≠ 0 := StepsBaseVector.sqd_ne_zero A (Classical.arbitrary (Fin q))
  refine ⟨e * StepsDisplacement.sqd d, mul_ne_zero he hs, ?_⟩
  rw [jmap_eq, smul_smul, mul_assoc, mul_inv_cancel₀ hs, mul_one, ← Matrix.smul_mul]
  exact h

/-- **The least expectation of a side is a channel read on the matrices**, when the projection onto the algebra of
the side is realisable: its Choi matrix is `d` times that projection. -/
theorem isMatrixChannel_E [Nonempty (Fin q)]
    (proj : RealisableOnMatrices (controlWire D c) (dispProj (StepsDecompositions.DisplacementWire.one A))) :
    IsMatrixChannel D (controlWire D c) A.E := by
  have Eh : ∀ g, (A.E g)ᴴ = A.E g := fun g => StepsCommutant.E_herm A g
  have hp := dispProj_currentBank (controlWire D c) _ proj
  have hc : RealisableC (prodC (controlCWire D c) (controlCWire D c).dual)
      (prodC (controlCWire D c) (controlCWire D c).dual)
      (((d : ℂ))⁻¹ • choi (fun g => (StepsDecompositions.DisplacementWire.one A).W * A.E g)) := by
    have dn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (sideParts_ne_zero A)
    rw [choi_WE, smul_smul, inv_mul_cancel₀ dn, one_smul]
    unfold RealisableC
    rw [matricesC_cur]
    exact hp
  have hs := sop_of_choi c (inv_ne_zero (Nat.cast_ne_zero.mpr (sideParts_ne_zero A))) hc
  have e : (fun g => (StepsDecompositions.DisplacementWire.one A).W * A.E g) = A.E :=
    funext fun g => Matrix.one_mul _
  rw [e] at hs
  refine ⟨hs, ?_, ?_, ?_⟩
  · simp only [Eh, A.orth, if_pos rfl]; simpa using A.sum_one
  · simp only [Eh, A.orth, if_pos rfl]; simpa using A.sum_one
  · have sand : ∀ M : Matrix (Fin q) (Fin q) ℂ, ∀ x y,
        (M * (StepsChannel.ones : Matrix (Fin q) (Fin q) ℂ) * Mᴴ : Matrix (Fin q) (Fin q) ℂ) x y =
          (M *ᵥ fun _ => (1 : ℂ)) x * star ((M *ᵥ fun _ => (1 : ℂ)) y) := by
      intro M x y
      simp only [Matrix.mul_apply, StepsChannel.ones, Matrix.of_apply, mul_one, conjTranspose_apply, mulVec,
        dotProduct, Finset.sum_mul, star_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    ext x y
    simp only [kraus, Matrix.sum_apply, sand, StepsDisplacement.E_mulVec_one (A := A)]
    simp only [StepsChannel.ones, Matrix.of_apply]
    rw [Finset.sum_eq_single 0 (fun g _ hg => by simp [hg]) (by simp)]
    simp

/-- **Matrices whose adjoints lie in `𝕄` lie in the dual `𝕄^*`.** -/
theorem mem_dual_of_adj {M : DisplacementWire A} {K : Matrix (Fin q) (Fin q) ℂ}
    (h : Kᴴ ∈ Submodule.span ℂ (Set.range (basis M))) :
    K ∈ Submodule.span ℂ (Set.range (basis (dualWire M))) := by
  obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  have e : K = ∑ g, star (cf g) • basis (dualWire M) (M.π g) := by
    rw [← conjTranspose_conjTranspose K, ← hcf, conjTranspose_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [conjTranspose_smul, basis_dual]
  rw [e]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem dualWire_dualWire (M : DisplacementWire A) : dualWire (dualWire M) = M := by
  cases M
  simp only [dualWire, conjTranspose_conjTranspose, Equiv.symm_symm]

end Datum

end SymPlGH.Paper.StepsSystemBV
