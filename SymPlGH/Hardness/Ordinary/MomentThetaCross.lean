module

public import SymPlGH.Hardness.Ordinary.MomentThetaLines
public import SymPlGH.Hardness.Ordinary.ResidualCrossings

/-!
# The theta lines with the `F/O` crossing of the residual calculus

Lemma 37.4: the Schur powers of the theta
value on two cables use the two equality trees and the `F/O` crossing
(`oFCross_mem`), so the theta lines follow from the residual finite type
(`thetaLines_of_crossing`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

/-- **The theta lines** (Lemma 37.4) at a number field containing the hidden
characters, the gauged moments and the Ising parameters, from the no-pump
and torsion conditions of the residual calculus. -/
theorem thetaLines_of_crossing (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z))
    (noPump : ResidualNoPump C ι) (torsion : ResidualTorsion C ι) (n : ℕ)
    (hU : ∀ i a k, C.U i a k ∈ Set.range ι)
    (hfield : ∀ i p x a, field C n i p x a ∈ Set.range ι)
    (hρ : ∀ i c, ((C.ρ i c : ℝ) : ℂ) ∈ Set.range ι) : ThetaLines C n := by
  obtain ⟨hχ, cross⟩ := oFCross_mem nh hX C ι
  have hκ : (((C.h * 2 ^ C.e) ^ 4 * ((C.h * 2 ^ C.e) ^ 2 * (2 ^ C.e * C.h ^ 2 * C.s ^ 2)) : ℕ) : ℂ) ≠ 0 := by
    have : 0 < C.h := by have := C.two_le_h; omega
    have := C.s_pos
    exact_mod_cast (by positivity : 0 < (C.h * 2 ^ C.e) ^ 4 *
      ((C.h * 2 ^ C.e) ^ 2 * (2 ^ C.e * C.h ^ 2 * C.s ^ 2))).ne'
  exact thetaLines_of C nh hX hdiag ι conjι noPump torsion hκ hχ cross n hU hfield hρ

end SymPlGH.Hardness.Ordinary.Moments
