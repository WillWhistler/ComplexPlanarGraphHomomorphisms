module

public import SymPlGH.Paper.Section17SlotExistence
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCentreRays

/-!
# Section 17.6, Lemma 17.21: the algebras of Lemma 17.19

The coordinate algebra of the strand (`coordAlgebra`, trivial parity) and the super coordinate algebra (with its
parity) are the algebras of Lemma 17.19, whose graded blocks have one dimension (`exists_blockDim_pos`,
`exists_superBlockDim`), under the hypotheses of that lemma. Their products are special. So each of them is a sum of
full matrix algebras of spaces of one dimension `n`, one per block of matrix type and two per block of Clifford type,
and the inner product of every summand is `n · tr(x* y)` (`coordAlgebra_matrixSummands`,
`superCoordAlgebra_matrixSummands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.Palette
open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open SymPlGH.Algebra.Super (sgn)
open scoped Matrix Kronecker

universe u v

section Coord

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {k : ℕ}
  {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u) {c : ℂ} (hpin : PinScales R u c) (hc : star c = c)
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp) {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hcross : CrossFlips R u) (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (hscale : pzScale P * c ^ 20 = sN * star sN)

include horth hpin hc hmul hunit hcross hC hscale in
/-- **The coordinate algebra of Lemma 17.19 is a sum of full matrix algebras of spaces of one dimension `n`**, with
the inner product `n · tr(x* y)` on every summand, under the hypotheses of Lemma 17.19. -/
theorem coordAlgebra_matrixSummands (h1 : 𝟙 (𝟙_ Q) ≠ 0) (hsN : sN ≠ 0) :
    ∃ (Z : (coordAlgebra laws hn).EvenBlocks) (K' n : ℕ) (t s : Fin Z.r → ℕ)
      (S : ∀ l, Fin (t l) → MatrixSummand (coordAlgebra laws hn) (s l)), (∀ l, Z.k l = K') ∧ (∀ l, s l = n) ∧
      (∀ l, (t l = 1 ∧ K' = n ^ 2) ∨ (t l = 2 ∧ K' = 2 * n ^ 2)) ∧ (∀ l, ∑ i, (S l i).unit = Z.z l) ∧
      (∀ l i i', (coordAlgebra laws hn).mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0) ∧
      ∀ l i (X Y : Matrix (Fin (s l)) (Fin (s l)) ℂ),
        inner ((S l i).c *ᵥ matCoords X) ((S l i).c *ᵥ matCoords Y) = (n : ℂ) * (Xᴴ * Y).trace := by
  obtain ⟨Z⟩ := nonempty_evenBlocks (coordAlgebra laws hn)
  obtain ⟨Dk, -, hDk⟩ := exists_blockDim_pos horth hpin hc hmul hunit hcross hC laws hn hscale h1 hsN Z
  obtain ⟨n, t, s, S, h1', h2, h3, h4, h5⟩ :=
    exists_matrixSummands_inner (SymPlGH.Evaluation.Symmetric.coordAlgebra_special laws hn) Z hDk
  exact ⟨Z, Dk, n, t, s, S, hDk, h1', h2, h3, h4, h5⟩

end Coord

section Super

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
/-- **The super coordinate algebra of Lemma 17.19, with its parity forgotten, is a sum of full matrix algebras of
spaces of one dimension `n`**: one per graded block of matrix type, two per block of Clifford type, with the inner
product `n · tr(x* y)` on every summand, under the hypotheses of Lemma 17.19. -/
theorem superCoordAlgebra_matrixSummands (h1 : 𝟙 (𝟙_ Q) ≠ 0) (hsp : A.m * A.mᴴ = 1) (hs : s ≠ 0) :
    ∃ (Z : A.EvenBlocks) (K' n : ℕ) (t sz : Fin Z.r → ℕ) (S : ∀ l, Fin (t l) → MatrixSummand A (sz l)),
      (∀ l, Z.k l = K') ∧ (∀ l, sz l = n) ∧
      (∀ l, (t l = 1 ∧ K' = n ^ 2) ∨ (t l = 2 ∧ K' = 2 * n ^ 2)) ∧ (∀ l, ∑ i, (S l i).unit = Z.z l) ∧
      (∀ l i i', A.mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0) ∧
      ∀ l i (X Y : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        inner ((S l i).c *ᵥ matCoords X) ((S l i).c *ᵥ matCoords Y) = (n : ℂ) * (Xᴴ * Y).trace := by
  obtain ⟨Z⟩ := nonempty_evenBlocks A
  obtain ⟨K', hK'⟩ := exists_superBlockDim_of_one_ne_zero horth hsupS hodd eqv hγ hPZ hmul hAmp h1 hsp hs Z
  obtain ⟨n, t, sz, S, h1', h2, h3, h4, h5⟩ := exists_matrixSummands_inner hsp Z hK'
  exact ⟨Z, K', n, t, sz, S, hK', h1', h2, h3, h4, h5⟩

end Super

end SymPlGH.Paper.Section17
