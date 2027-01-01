module

public import SymPlGH.Core.GramComponentTopSpace
public import SymPlGH.Statement.QbarNormPhase

/-!
# Algebraic phase ratios on the Gram components

Normalize each site's phase against a reference in its own
component. The reference entry of the exact Gram provides a
representative in the algebraic closure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open SymPlGH.Statement SymPlGH.Bridge
open scoped Classical Matrix

variable {X I : Type} [Fintype X]

/-- A component phase chart of an algebraic Gram matrix has an algebraic phase gauge. -/
theorem exists_qbarComponentPhaseGauge
    (G : Matrix X X Qbar) (C : GramComponentPhaseChart (G.map qbarComplexEmbedding) I) :
    ∃ phase : X → Qbarˣ, ∀ x y,
      qbarComplexPhase (G x y) =
        if C.component x = C.component y then ((phase x / phase y : Qbarˣ) : Qbar) else 0 := by
  choose reference atComponent using C.onto
  let ref (x : X) := reference (C.component x)
  have componentRead (x : X) : C.component (ref x) = C.component x := atComponent _
  have phaseRead (x y : X) (same : C.component x = C.component y) :
      qbarComplexEmbedding (qbarComplexPhase (G x y)) = C.phase x * star (C.phase y) := by
    let H := G.map qbarComplexEmbedding
    have live : H x y ≠ 0 := (C.support x y).mpr same
    have normLive : (‖H x y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr live)
    rw [qbarComplexPhase_embed]
    change H x y / (‖H x y‖ : ℂ) = _
    apply (div_eq_iff normLive).mpr
    exact (C.phased x y).trans (by ring)
  have live (x : X) : qbarComplexPhase (G x (ref x)) ≠ 0 := by
    intro zero
    have eq := phaseRead x (ref x) (componentRead x).symm
    rw [zero,map_zero] at eq
    have left : C.phase x ≠ 0 := by
      intro a
      have live := C.unitPhase x
      rw [a,zero_mul] at live
      exact zero_ne_one live
    have right : star (C.phase (ref x)) ≠ 0 := by
      intro a
      have live := C.unitPhase (ref x)
      rw [a,mul_zero] at live
      exact zero_ne_one live
    exact (mul_ne_zero left right) eq.symm
  let ξ (x : X) : Qbarˣ := Units.mk0 (qbarComplexPhase (G x (ref x))) (live x)
  have ξRead (x : X) : qbarComplexEmbedding (ξ x : Qbar) =
      C.phase x * star (C.phase (ref x)) :=
    phaseRead x (ref x) (componentRead x).symm
  refine ⟨ξ,fun x y => ?_⟩
  by_cases same : C.component x = C.component y
  · rw [ite_eq_left same]
    apply qbarComplexEmbedding.injective
    rw [phaseRead x y same,Units.val_div_eq_div_val,map_div₀,ξRead x,ξRead y]
    have denominator : C.phase y * star (C.phase (ref y)) ≠ 0 := by
      rw [← ξRead y]
      exact (map_ne_zero qbarComplexEmbedding).mpr (ξ y).ne_zero
    apply (eq_div_iff denominator).mpr
    rw [show ref x = ref y from congrArg reference same]
    calc
      _ = (C.phase y * star (C.phase y)) * (C.phase x * star (C.phase (ref y))) := by ring
      _ = _ := by rw [C.unitPhase,one_mul]
  · rw [ite_eq_right same]
    have off : G x y = 0 := by
      apply not_ne_iff.mp
      intro liveG
      exact same ((C.support x y).mp ((map_ne_zero qbarComplexEmbedding).mpr liveG))
    rw [off,map_zero]

end SymPlGH.Core
