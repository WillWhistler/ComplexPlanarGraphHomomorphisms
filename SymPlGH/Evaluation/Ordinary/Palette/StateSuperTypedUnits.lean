module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCentreRays
public import SymPlGH.Algebra.SuperStar.SuperDiagonalUnitsTyped

/-!
# The diagonal units of the super coordinate algebra by their type at a reading

See Lemma 17.19.

At a reading of the palette whose super points carry the super coordinate algebra `A` (the hypotheses of
`exists_superBlockDim`), the graded blocks of `A` have one dimension, so they have one type: matrix (`μ = 1`, odd
corners zero) or queer (`μ = 2`, with an odd central self-adjoint involution) (`exists_typedDiagonalUnits_at_points`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open SymPlGH.Algebra.Super (sgn)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R U)
  (hsupS : (∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (Wo j) ≫ Wo j) ≫ R.G (statePZ P words) =
    R.G (statePZ P words))
  (hodd : ∀ j, Wo j ≫ R.G (statePZ P words) = 0)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N)
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k))
  (hPZ : ∀ i, U i ≫ R.G (statePZ P words) =
    coordPt U (fun n => 1 * (A.sep *ᵥ Pi.single (eqv (.inl i)) 1) (eqv (.inl n))))
  {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ} (hmul : MulCoords R U Mp) {s : ℂ}
  (hAmp : ∀ n a b, s • Mp n (a, b) = A.m (eqv (.inl n)) (eqv (.inl a), eqv (.inl b)))

include horth hsupS hodd hγ hPZ hmul hAmp in
/-- **The diagonal units of the super coordinate algebra by their type at a reading** (Lemma 17.19): the
blocks have one dimension `μ B²` with `μ = 1` (matrix type, vanishing odd corners) or `μ = 2` (queer type, an odd
central self-adjoint involution `c` with the odd corners `ν y c`). -/
theorem exists_typedDiagonalUnits_at_points (h1 : 𝟙 (𝟙_ Q) ≠ 0) (hsp : A.m * A.mᴴ = 1) (hs : s ≠ 0)
    (Zb : A.EvenBlocks) :
    ∃ (μ B : ℕ) (Du : SuperDiagonalUnits A Zb B), (μ = 1 ∨ μ = 2) ∧ 0 < B ∧ (∀ l, Zb.k l = μ * B ^ 2) ∧
      (μ = 1 → ∀ l p x, A.γ *ᵥ x = -x → A.mul (A.mul (Du.y l p) x) (Du.y l p) = 0) ∧
      (μ = 2 → ∃ c : Fin A.N → ℂ, A.γ *ᵥ c = -c ∧ A.Central c ∧ A.mul c c = A.u ∧ A.sstar c = c ∧
        ∀ l p x, A.γ *ᵥ x = -x → ∃ ν : ℂ, A.mul (A.mul (Du.y l p) x) (Du.y l p) = ν • A.mul (Du.y l p) c) := by
  obtain ⟨K, hK⟩ := exists_superBlockDim_of_one_ne_zero horth hsupS hodd eqv hγ hPZ hmul hAmp h1 hsp hs Zb
  exact exists_typedDiagonalUnits Zb hK

end SymPlGH.Evaluation.Ordinary.Palette
