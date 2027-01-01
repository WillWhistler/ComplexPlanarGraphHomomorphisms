module

public import SymPlGH.Paper.Section15SecondWireConjHat
public import SymPlGH.Paper.Section15DualLegConjJunction

/-!
# Lemma 15.68 for `J′ = J̄`: the action through the conjugate chart carries `m̄₀` to the product of the actions

The product clause of the action `conjHatAct` of `J̄` on `V Vᵛ` at the conjugate inclusion `ι̅`: the entrywise conjugate
of that of `J` (`pairHatAct_pairsMul₀_conj`), read through the conjugate chart `conjLoopHat`. The actions of the
coordinates multiply the action of the pairs from the right, the form of the product clause of `act_mul_of_reads`.

* `conjHatAct_pairsMul₀`: `Σ_x m̄₀(x; k, x') a(x) = Σ_{x, z, w'} c̄ · a(x) (y̌(w')ᵀ ⊗ y̌(z₂))`, `a = conjHatAct ι̅`.

Paper: Lemma 15.68; Lemma 15.61; Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- **The action of `J̄` through the conjugate chart carries the product `m̄₀` to the product of the actions**
(Lemma 15.68 for `J′`): for an isometry `ι` onto `J` and the conjugate inclusion `ι̅`,
`Σ_x m̄₀(x; k, x') a(x) = Σ_{x, z, w'} c̄ · a(x) (y̌(w')ᵀ ⊗ y̌(z₂))`, `a = conjHatAct ι̅`, where
`c = ι(z, x') ((1 ⊗ ι^*) c_{𝖢𝖢,𝖢} (ι ⊗ 1))((w', x), (k, z₁))`. -/
theorem conjHatAct_pairsMul₀ (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL)
    {ι : Matrix (stringWire d (pairWord true)) Xo ℂ} (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d true)
    (k x' : Xo) :
    ∑ x, (pairsMul₀ d true ι).map star x (k, x') • conjHatAct d (ι.map star) x =
      ∑ x, ∑ z, ∑ w', star (ι z x' * (((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ
          ιᴴ) * stringCross d (pairWord true) (loopWord true) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)))
          (w', x) (k, (pairSplit d true z).1)) •
        (conjHatAct d (ι.map star) x *
          ((conjLoopHat d w')ᵀ ⊗ₖ conjLoopHat d (pairSplit d true z).2)) := by
  simp only [conjHatAct_map_star]
  exact pairHatAct_pairsMul₀_conj d F G hι hp k x'

end Hat

end SymPlGH.Paper.Section15Steps
