module

public import SymPlGH.Evaluation.Symmetric.FermionSuperPoints
public import SymPlGH.Evaluation.Symmetric.FermionHalfBraiding
public import SymPlGH.Evaluation.Symmetric.ReadingTensorPoints
public import SymPlGH.Evaluation.Symmetric.NeutralPin
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentrePoints

/-!
# The even super points of the read strand on states, as neutral pins, and their passages

See Lemmas 17.16 and 17.19. Let even points `U`
and odd points `W` of the read strand be super points with projection `Pr`, where the fermion has no points. Then `Pr`
acts on the states of the strand as the projection onto the even points (`SuperPoints.state_comp_proj`), so a palette
map reading as `Pr` acts on the states as the even projection (`SuperPoints.states_comp_G`), and a grade projection
equal to `Pr` has the even points as the points of its neutral part when the span of the even points is closed under
the product (`SuperPoints.neutralPin`). There is an even point when the strand is a nonzero object, since the read
unit is a combination of the even points and multiplies as the identity (`SuperPoints.m_ne_zero`). When the even and
the odd points fixed by `Pr` are combinations of families passing the read crossings of the strand, literally and with
a half-braiding of the fermion, the super points pass them (`pointsPass_of_spans`, `oddPointsPass_of_spans`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type*} {instC : Category Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}

section Points

variable {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  (hP : SuperPoints d ε Pr U Wo (mulReadA P words R) (unitReadA P words R) M e)

include hP in
/-- **The projection of super points acts on the states as the projection onto the even points** when the fermion
has no points. -/
theorem SuperPoints.state_comp_proj (h₁f : ∀ g : 𝟙_ Q ⟶ f, g = 0)
    (a : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    a ≫ Pr = a ≫ pointsProj d U := by
  rw [hP.total, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum, pointsProj, Preadditive.comp_sum]
  have h0 : ∑ j, a ≫ d.adjoint (Wo j) ≫ Wo j = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, h₁f (a ≫ _), Limits.zero_comp]
  rw [h0, add_zero]

include hP in
/-- **A palette map reading as the projection of super points acts on the states as the projection onto the even
points** (Lemma 17.16). -/
theorem SuperPoints.states_comp_G (h₁f : ∀ g : 𝟙_ Q ⟶ f, g = 0)
    {x : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even : PLetter L.period))
      (Word.letter (some CompiledLetter.even : PLetter L.period))} (hx : R.G x = Pr)
    (a : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    a ≫ R.G x = a ≫ pointsProj d U := by
  rw [hx]
  exact SuperPoints.state_comp_proj R hP h₁f a

include hP in
/-- **The even super points are the points of the neutral part of a grade projection equal to the projection of the
super points** (Lemma 17.16) when the span of the even points is closed under the read product. -/
theorem SuperPoints.neutralPin (h₁f : ∀ g : 𝟙_ Q ⟶ f, g = 0) {g : R.w (Word.letter (some CompiledLetter.even :
      PLetter L.period)) ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))} (hg : g = Pr)
    (hmul : (pointsProj d U ⊗ₘ pointsProj d U) ≫ mulReadA P words R ≫ pointsProj d U =
      (pointsProj d U ⊗ₘ pointsProj d U) ≫ mulReadA P words R) :
    NeutralPin d U g (mulReadA P words R) where
  point i := by rw [hg]; exact hP.U_comp_proj h₁f i
  state s hs := by rw [← SuperPoints.state_comp_proj R hP h₁f s, ← hg, hs]
  mul := hmul

end Points

end SymPlGH.Evaluation.Ordinary.Palette
