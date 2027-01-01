module

public import SymPlGH.Decision.Spaces.Pair.LetterActionStar

/-!
# Mirror laws along an identification of pairings (Section 15)

See Section 15 (the genuine dual piece of a slot is the mate of its piece).

`mirror_of_heq`: for objects `PW s` indexed by a side, a mirror law `f true = (g true)ᘁ^*` for a pairing `S` of
`PW true` with itself gives the mirror law `f s' = (g s)ᘁ^*` for every pairing of `PW s` with `PW s'` equal to `S`,
when both sides are `true`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A mirror law for a pairing transports along an identification of pairings and of sides.** -/
theorem mirror_of_heq (d : MonoidalDagger C) (PW : Bool → C) (f g : ∀ s, PW s ⟶ PW s) {s s' : Bool}
    (hs : s = true) (hs' : s' = true) (Pr : ExactPairing (PW s) (PW s')) (S : ExactPairing (PW true) (PW true))
    (h : HEq Pr S)
    (hS : letI := S
      letI : HasRightDual (PW true) := ⟨PW true⟩
      f true = d.adjoint ((g true)ᘁ)) :
    letI := Pr
    letI : HasRightDual (PW s) := ⟨PW s'⟩
    f s' = d.adjoint ((g s)ᘁ) := by
  subst hs hs'
  cases eq_of_heq h
  exact hS

end SymPlGH.Decision.Spaces.Pair
