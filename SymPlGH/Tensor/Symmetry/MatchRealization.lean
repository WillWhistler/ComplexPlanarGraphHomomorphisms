module

public import SymPlGH.Tensor.Symmetry.MatchMonoidal
public import SymPlGH.Tensor.Symmetry.RealRealization

/-!
# The matching functor as a realization of ranges

Theorem 13.32, evaluating the columns: Section 13 applies with these coefficients
and the old category `𝒯`. The coefficients are the ranges of the ordinary matching diagrams
(`matchRange`, with the letter duals of the cups and caps, `matchLetterDuals`). The matching
functor is a strict braided functor commuting with the adjoint, hence a realization of these
ranges (`matchReal`); the central functor, its conjugate fibre and the opening are those of
`RealRealization` and `RealOpening` for it.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening

universe u v

variable {I : Type} (n : I → ℕ)

/-- The letter duals of the ordinary matching alphabet: the conjugate letter, paired by the
identity of coordinates, with the generated cup and cap. -/
def matchLetterDuals : LetterDuals (matchAlphabet n) where
  dual := bar
  pair _ := Equiv.refl _
  coev_mem a := (matchAlphabet n).read_mem (.gen (MatchGen.cup a))
  ev_mem a := (matchAlphabet n).read_mem (.gen (MatchGen.cap a))

/-- The ordinary matching alphabet with its flips and letter duals. -/
def matchRange : RangeAlphabet (I × Bool) := ⟨matchAlphabet n, match_flips n, matchLetterDuals n⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {V : I × Bool → C} {D : ExchangedDuals V} {d : MonoidalDagger C}

variable {n} (h : MatchHyp n D d)

/-- The matching functor on the words of the range alphabet. -/
abbrev matchFunctorR : Obj (matchRange n).F ⥤ C := matchFunctor n D d h

instance : (matchFunctorR h).Braided := inferInstanceAs (matchFunctor n D d h).Braided

instance : (matchFunctorR h).Additive := inferInstanceAs (matchFunctor n D d h).Additive

instance : (matchFunctorR h).Linear ℂ := inferInstanceAs ((matchFunctor n D d h).Linear ℂ)

/-- **The matching functor as a realization of the matching ranges.** -/
def matchReal : StrictDaggerReal (matchRange n) d where
  Φ := matchFunctorR h
  adjoint f := mf_adjoint h f
  δ_unitary _ _ := d.adjoint_id _
  ε_unitary := d.adjoint_id _

end SymPlGH.Tensor.Symmetry
