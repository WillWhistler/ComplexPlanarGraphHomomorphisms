module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCentreDiagram

/-!
# The scale of the graded centre projection of the strand and the vacuum pin on its points

See Lemmas 17.19 and 17.16. At the pointed cut category of a selected
orbit the vacuum pin reads as the image `X` of the pin of the grade reader at the vacuum point (`stateCut_diag_vacPin`),
so it is `s₀⁻¹ Π` for the projection `Π = Σ U^† U + Σ W^† W` onto even and odd points when `Π = s₀ X`
(`superPin_of_diag`). The parity of the coordinate algebra fixes the even coordinate vectors (`parity_single_even`),
and when `pzScale c^20 = s s̄` the scale `κ` of the centre projection in the
coordinates of the separability operator is `1` (`superCentre_scale_eq_one`, `statePZ_superPoint_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open OpenedPoints (tensorPt)
open scoped Matrix Kronecker

/-! ## The scale and the parity -/

section Scale

/-- **The scale of the centre projection is `1`** when `pzScale c^20 = s s̄` Lemma 17.19. -/
theorem superCentre_scale_eq_one {z c s : ℂ} (hs : s ≠ 0) (hscale : z * c ^ 20 = s * star s) :
    z * c ^ 20 * (s * star s)⁻¹ = 1 := by
  rw [hscale]
  exact mul_inv_cancel₀ (mul_ne_zero hs (star_ne_zero.mpr hs))

end Scale

section PointOne

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type*} {instC : Category Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {c : ℂ}

/-- **The centre projection on an even point at scale `1`** (Lemmas 17.19 and 17.16): when
`pzScale c^20 = s s̄`, it is the point with the coordinates `sep e_i` of the super coordinate algebra of `s M`. -/
theorem statePZ_superPoint_one
    (hpin : R.diag (recordGenMapX P words 0) vacPinDiag = c • superProj d U Wo) (hc : star c = c)
    (ho : SuperPointsOrth d U Wo) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) (hε : d.adjoint ε.hom = ε.inv)
    (hM : SuperMulCoords d U Wo ε (strandMulRead R) M) (hX : SuperCrossFlips U Wo (strandCrossRead R))
    (e : Fin m ⊕ Fin m' → ℂ) (hη : R.e₀.inv ≫ R.G (stateUnitA P words) = ∑ k, e (.inl k) • U k)
    (hE : e = Sum.elim (fun i => e (.inl i)) 0)
    (hCe : ∀ b n' : Fin m, ∑ a, (∑ i, e i * star (M (.inl a) (.inl b) i)) *
      star (∑ i, e i * star (M (.inl a) (.inl n') i)) = if n' = b then 1 else 0)
    (hCo : ∀ b n' : Fin m', ∑ a, (∑ i, e i * star (M (.inr a) (.inr b) i)) *
      star (∑ i, e i * star (M (.inr a) (.inr n') i)) = if n' = b then 1 else 0)
    {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) {s : ℂ} (hs : s ≠ 0)
    (hscale : pzScale P * c ^ 20 = s * star s)
    (hAm : A.m = Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
    (h0 : ∀ a b n, M (.inl a) (.inr b) (.inl n) = 0) (h0' : ∀ a b n, M (.inr a) (.inl b) (.inl n) = 0) (i : Fin m)
    (hγ : A.γ *ᵥ Pi.single (eqv (.inl i)) 1 = Pi.single (eqv (.inl i)) 1) :
    U i ≫ R.G (statePZ P words) = coordPt U (fun n => 1 * (A.sep *ᵥ Pi.single (eqv (.inl i)) 1) (eqv (.inl n))) := by
  rw [statePZ_superPoint R hpin hc ho hf0 hε hM hX e hη hE hCe hCo eqv hs hAm h0 h0' i hγ,
    superCentre_scale_eq_one hs hscale]

/-- **The vacuum pin on even and odd points** (Lemmas 17.16 and 17.19): when the vacuum pin reads as `X` and the
projection onto the points is `s₀ X`, the vacuum pin reads as `s₀⁻¹` times the projection onto the points. -/
theorem superPin_of_diag {X : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    (hdiag : R.diag (recordGenMapX P words 0) vacPinDiag = X) {s₀ : ℂ} (hs₀ : s₀ ≠ 0)
    (hP0 : superProj d U Wo = s₀ • X) :
    R.diag (recordGenMapX P words 0) vacPinDiag = s₀⁻¹ • superProj d U Wo := by
  rw [hdiag, hP0, smul_smul, inv_mul_cancel₀ hs₀, one_smul]

end PointOne

end SymPlGH.Evaluation.Ordinary.Palette
