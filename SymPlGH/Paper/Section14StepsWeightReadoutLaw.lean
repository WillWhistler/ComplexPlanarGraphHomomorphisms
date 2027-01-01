module

public import SymPlGH.Paper.Section14StepsWeightAbsorb

/-!
# (W4) for the readout of a weight of the right side (Section 14.6, Lemma 14.19)

`kfR_isReadoutR` : for a weight of the right side at the degree `2k`, read off the displacement wire `𝕄̂` with
the passage of the right colour formed with the exponents `2k+1, 1`, the readout
`k_f = t^{k/2} λ_1 ⋯ λ_k · J^* X` on the string `𝕏_f = 𝕎^{(3)∨} ⋯ 𝕎^{(2k+1)∨} 𝕄̂` is a readout of the right side
(14.readout): it absorbs the right colour (the vectors `q_y` and `J(P_Y e_y)` are matched at `y`) and lets the
left colour slide (14.rectprod, (14.Jleft)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsOtherPassage

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl]
  {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl) {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- **(W4) for `k_f`, right side.** -/
theorem kfR_isReadoutR [Nonempty ι] (k : ℕ)
    (hW : ∀ i < k, (pw C (3 + 2 * i)).IsHadamard ∧ ∀ x z,
      Q.eW * Q.eWᴴ * Pab C (3 + 2 * i) (3 + 2 * i - 2) x z =
        Pab C (3 + 2 * i) (3 + 2 * i - 2) x z * (Q.eW * Q.eWᴴ))
    (hq : ∀ i < k, ∀ y, Matched (Q.Rsq (3 + 2 * i)) (phiR Q y) y)
    (M : DisplacementWire A) (ha : (pw C (3 + 2 * k - 2)).IsHadamard) (h1 : (pw C 1).IsHadamard)
    (hmem : ∀ yh y g, kap C (3 + 2 * k - 2) 1 yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)))
    (J : Matrix (Fin r) ι ℂ) (PY : Matrix ι ι ℂ) (hPH : PYᴴ = PY) (hPI : PY * PY = PY) (hJ : Jᴴ * J = PY)
    (hcomm : ∀ z x, PY * Pab C (3 + 2 * k - 2) 1 z x = Pab C (3 + 2 * k - 2) 1 z x * PY)
    (hleft : ∀ z x, StepsDisplacement.pass M z x * J = J * (PY * Pab C (3 + 2 * k - 2) 1 z x * PY))
    (hmatch : ∀ y, Matched (compression M C (3 + 2 * k - 2) 1) (J *ᵥ (PY *ᵥ Pi.single y 1)) y) :
    IsReadoutR C (chainR Q 3 k (dispType M C (3 + 2 * k - 2) 1)) (chainFormR Q (phiR Q) (psiJ J) 3 k) := by
  have hJP := SymPlGH.Paper.StepsCompression.J_mul_P hPH hPI hJ
  have col : ∀ y, J *ᵥ (PY *ᵥ Pi.single y 1) = fun g => J g y := fun y => by
    rw [mulVec_mulVec, hJP]; funext g; simp [mulVec, dotProduct, Pi.single_apply]
  have PA := passageArray_compression M ha h1 hmem
  have topAbs : Absorbs (dispType M C (3 + 2 * k - 2) 1).R (psiJ J) := by
    have := absorbs_of_matched PA (fun y g => J g y) (fun y => by rw [← col]; exact hmatch y)
    exact this
  refine ⟨chainR_absorbs (top := dispType M C (3 + 2 * k - 2) 1) Q (psiJ J) k 3 hq topAbs, fun z x => ?_⟩
  have hPab := Pab_passageArray (C := C) ha h1
  have top : ∀ z x, Pab C (3 + 2 * k - 2) 1 z x * Matrix.of (psiJ J) =
      Matrix.of (psiJ J) * StepsDisplacement.pass M z x := fun z x => by
    have e : Matrix.of (psiJ J) = Jᴴ := by ext y g; simp [psiJ]
    rw [e]
    exact adj_slide hPH hPI hJ (hPab.herm z x) (SymPlGH.Paper.StepsOwnColour.pass_herm M z x) (hcomm z x)
      (hleft z x)
  have := chainR_slide (top := dispType M C (3 + 2 * k - 2) 1) Q (psiJ J) k 3 hW top z x
  rw [show (3 : ℤ) - 2 = 1 by norm_num] at this
  exact this

end SymPlGH.Paper.StepsWireSystem
