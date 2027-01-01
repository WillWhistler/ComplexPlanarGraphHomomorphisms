module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperTypedUnits
public import SymPlGH.Evaluation.Symmetric.SuperPointsCoordAlgebra

/-!
# The type of the coordinate superalgebra of super points at a reading

See Lemma 17.19.

The coordinate superalgebra of super points (`SuperPoints.coordAlgebra`) has the product `s M` with the even block of
`s M` on the even coordinates, its product is special and its parity is the sign of the points. So at a reading of the
palette whose even points have the read product with the even coordinates of `M` and the centre projection acting by
the separability operator, its graded blocks have one dimension and one type: matrix (`μ = 1`) or queer (`μ = 2`, with
an odd central self-adjoint involution) (`SuperPoints.exists_typedDiagonalUnits`).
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

universe u v u' v'

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {f : Q} {m m' : ℕ}
  {Ur : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wr : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}

variable {Kc : Type u'} [Category.{v'} Kc] [MonoidalCategory Kc] [Preadditive Kc] [Linear ℂ Kc]
  [MonoidalPreadditive Kc] [MonoidalLinear ℂ Kc] {dK : MonoidalDagger Kc} {fK Wk : Kc} {ε : fK ⊗ fK ≅ 𝟙_ Kc}
  {Pr : Wk ⟶ Wk} {U : Fin m → (𝟙_ Kc ⟶ Wk)} {V : Fin m' → (fK ⟶ Wk)} {μ : Wk ⊗ Wk ⟶ Wk} {η : 𝟙_ Kc ⟶ Wk}
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}

/-- **The graded blocks of the coordinate superalgebra of super points have one dimension and one
type** (Lemma 17.19): matrix type (`μ = 1`, vanishing odd corners) or queer type (`μ = 2`, an odd central self-adjoint
involution `c` with the odd corners `ν y c`), when, at a reading of the palette with orthonormal even points `Ur` and
odd points `Wr`, the centre projection is supported on the points, kills the odd points and acts on the even points
by the separability operator, and the read product has the even coordinates of `M` on the even points. -/
theorem SuperPoints.exists_typedDiagonalUnits (hP : SuperPoints dK ε Pr U V μ η M e) {n : ℕ}
    (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
    (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n) (horth : PointsOrth R Ur)
    (hsupS : (∑ i, d.adjoint (Ur i) ≫ Ur i + ∑ j, d.adjoint (Wr j) ≫ Wr j) ≫ R.G (statePZ P words) =
      R.G (statePZ P words))
    (hodd : ∀ j, Wr j ≫ R.G (statePZ P words) = 0)
    (hPZ : ∀ i, Ur i ≫ R.G (statePZ P words) = coordPt Ur (fun k => 1 *
      ((hP.coordAlgebra eqv s laws hn).sep *ᵥ Pi.single (eqv (.inl i)) 1) (eqv (.inl k))))
    (hmul : MulCoords R Ur (fun k ab => M (.inl ab.1) (.inl ab.2) (.inl k)))
    (h1 : 𝟙 (𝟙_ Q) ≠ 0) (hs : s ≠ 0) (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) :
    ∃ (μ B : ℕ) (Du : SuperDiagonalUnits (hP.coordAlgebra eqv s laws hn) Zb B), (μ = 1 ∨ μ = 2) ∧ 0 < B ∧
      (∀ l, Zb.k l = μ * B ^ 2) ∧
      (μ = 1 → ∀ l p x, (hP.coordAlgebra eqv s laws hn).γ *ᵥ x = -x →
        (hP.coordAlgebra eqv s laws hn).mul ((hP.coordAlgebra eqv s laws hn).mul (Du.y l p) x) (Du.y l p) = 0) ∧
      (μ = 2 → ∃ c : Fin (hP.coordAlgebra eqv s laws hn).N → ℂ,
        (hP.coordAlgebra eqv s laws hn).γ *ᵥ c = -c ∧ (hP.coordAlgebra eqv s laws hn).Central c ∧
        (hP.coordAlgebra eqv s laws hn).mul c c = (hP.coordAlgebra eqv s laws hn).u ∧
        (hP.coordAlgebra eqv s laws hn).sstar c = c ∧
        ∀ l p x, (hP.coordAlgebra eqv s laws hn).γ *ᵥ x = -x → ∃ ν : ℂ,
          (hP.coordAlgebra eqv s laws hn).mul ((hP.coordAlgebra eqv s laws hn).mul (Du.y l p) x) (Du.y l p) =
            ν • (hP.coordAlgebra eqv s laws hn).mul (Du.y l p) c) :=
  exists_typedDiagonalUnits_at_points horth hsupS hodd (hP.coordEquiv eqv s laws hn)
    (hP.coordAlgebra_γ eqv s laws hn) hPZ hmul (fun k a b => hP.coordAlgebra_even_mul eqv s laws hn k a b) h1
    (hP.coordAlgebra_special eqv s laws hn) hs Zb

end SymPlGH.Evaluation.Ordinary.Palette
