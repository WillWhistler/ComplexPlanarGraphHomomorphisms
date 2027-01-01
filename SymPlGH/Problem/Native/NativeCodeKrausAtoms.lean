module

public import SymPlGH.Problem.Native.NativeUniformCodeModel
public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# The common code contains the native expectation Kraus factors

Every native anchored expectation fixes the common fixed
algebra. Its Kraus matrices therefore belong to the code
spanned by the equal-rank orthogonal atoms.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "sitePair" => MarkedRectangularOperator.neutralChannelWord side

/-- Any Kraus factor of any native anchored expectation has
scalar coefficients on these common atoms. -/
theorem expectationKraus_eq_atom_sum
    {F : Matrix (I×I) (I×I) ℂ}
    (member : F ∈ NativeAnchoredChannel.expectationFamily R sitePair
      (physicalChannelNumbering colour) embed)
    {Z : Type} [Fintype Z] (U : Matrix (I×I) Z ℂ) {mass : ℕ}
    (positive : 0 < mass) (factor : F = normalizedGramChannel U mass) (z : Z) :
    ∃ c : Fin C.split.blockCount → ℂ, adjacentKraus U z = ∑ a, c a • C.split.codeAtom a := by
  apply C.split.coefficients_of_code_fixed C.oneMultiplicity
  apply C.split.commutantChannel_fixes_of_commutes
  intro Y fixed
  have h : F *ᵥ entries Y = entries Y := by
    calc
      _ = F *ᵥ (C.expectation *ᵥ entries Y) := by rw [fixed]
      _ = _ := by rw [Matrix.mulVec_mulVec,(C.common F member).2,fixed]
  have forward := member.1.identity
  have backward := member.1.traceIdentity
  rw [factor] at h forward backward
  exact ((normalizedGramChannel_fixed_iff_commutes_of_identities U positive forward backward Y).mp h z).1

end SymPlGH.TwoSorted.NativeUniformCodeModel
