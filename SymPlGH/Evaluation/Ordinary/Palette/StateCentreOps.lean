module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentrePoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateProductPoints

/-!
# The code maps of the record are literal at the product points of the normalized block points

Lemma 17.19 (the centre code `P_Z` and its points), Theorem 13.16, Lemma 17.27. For a
reading in a projection completion whose strand carries orthonormal
points with the properties of `StateCentreDiagram` that pass the crossings literally, the normalized block points
`z_i = D^(-1/2) Σ_n z_i(n) u_n` of the coordinate algebra are fixed by the centre projection, orthonormal and complete
for it (`centre_zr`, `centre_zo`, `centre_zs`). With the coproduct and the counit of `StateCentrePoints`, the code maps
of the record at refined tags are literal at the product points of the opened points of the code letter and the pairs
of block points, with the copy and the counit normalized by `(c_Z²)⁻¹` and `(c_U²)⁻¹`
(`recordZ_opsLiteral_of_centre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal CodeOps OpsLiteral)
open SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

section Assembly

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  (Z : ZChart P words) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words)) {D : ℕ}
  (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u) {c : ℂ} (hpin : PinScales R u c) (hc : star c = c)
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp) {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hcross : CrossFlips R u) (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {Dk : ℕ}
  (hk : ∀ l, Zb.k l = Dk) (hscale : pzScale P * c ^ 20 = sN * star sN)

include horth hpin hc hmul hunit hcross hC hk hscale in
/-- **The normalized block points are fixed by the record centre projection.** -/
theorem centre_zr (hZ : Z.proj = statePZ P words) (i : Fin Zb.r) :
    centrePt u (Zb.z i) Dk ≫ R.G Z.proj = centrePt u (Zb.z i) Dk := by
  rw [hZ]
  exact statePZ_fix_centre horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale i

include horth hk in
/-- **The normalized block points are orthonormal.** -/
theorem centre_zo (i j : Fin Zb.r) :
    centrePt u (Zb.z j) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) =
      if i = j then 𝟙 _ else 0 :=
  centrePt_orth (coordAlgebra laws hn) (coordAlgebra_special laws hn) horth Zb hk i j

include horth hpin hc hmul hunit hcross hC hk hscale in
/-- **The normalized block points resolve the record centre projection.** -/
theorem centre_zs (hZ : Z.proj = statePZ P words) :
    ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) ≫ centrePt u (Zb.z i) Dk = R.G Z.proj := by
  rw [hZ]
  exact statePZ_eq_centreSum horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale

include horth hpin hc hmul hunit hC hk hscale in
/-- **The code maps of the record are literal at the product points of the normalized block points** Lemma 17.19;
Section 13, Lemmas 17.15 and 17.16 and Theorem 17.23: the opened points of the code letter passing
the passages of the code, copied
by its coproduct and read one by its counit, tensored with the pairs of the normalized block points of the coordinate
algebra of points of the strand that pass the crossings literally, with the copy and the counit normalized by
`(c_Z²)⁻¹` and `(c_U²)⁻¹` for `c_Z = D^(-1/2) s̄⁻¹` and `c_U = s̄ D^(1/2)`. -/
theorem recordZ_opsLiteral_of_centre {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab) {line neutral evenSort : PLetter L.period → Prop}
    {reader : ∀ W : Word (PLetter L.period), Set (Mat (recordZPalette P words Z).dim W W)}
    (PP : PlainPalette ((recordZReading Z R).regularFibre Pl) line neutral evenSort reader)
    (hKK : CodePassLiteral P words R O)
    (hlet : ∀ y, PassLiteral P words R O (.letter (some y)) (stateCodePassage P words (.letter (some y))))
    (hcopy : CopyPassLiteral P words R O) (hcounit : CounitPassLiteral P words R O)
    (hZ : Z.proj = statePZ P words) (hpass : PointsPass R u) (hsN : sN ≠ 0) (hD : Dk ≠ 0) :
    OpsLiteral ((recordZReading Z R).openedCodeFibre Pl
        (recordZPoints Z R (productPoints R O fun i => centrePt u (Zb.z i) Dk)
          (productPoints_projK Z R O _ (centre_zr Z R horth hpin hc hmul hunit (crossFlips_of_pass hpass) hC laws hn
            Zb hk hscale hZ))
          (productPoints_orth R O _ (centre_zo R horth laws hn Zb hk))
          (productPoints_sumK Z R O _ (centre_zs Z R horth hpin hc hmul hunit (crossFlips_of_pass hpass) hC laws hn
            Zb hk hscale hZ))) PP)
      (recordZCodeOps P words Z
        (((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star sN)⁻¹) * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star sN)⁻¹))⁻¹
        ((star sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) *
          (star sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))))⁻¹) := by
  have hs : (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD)
  have hsN' : star sN ≠ 0 := star_ne_zero.mpr hsN
  have hcZ : (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star sN)⁻¹ ≠ 0 := mul_ne_zero hs (inv_ne_zero hsN')
  have hcU : star sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)) ≠ 0 :=
    mul_ne_zero hsN' (mul_ne_zero hs (Nat.cast_ne_zero.mpr hD))
  have hcross' := crossFlips_of_pass hpass
  refine recordZ_opsLiteral_of_points (Z := Z) (R := R) (O := O) (z := fun i => centrePt u (Zb.z i) Dk) Pl PP
    (inv_mul_cancel₀ (mul_ne_zero hcZ hcZ)) (inv_mul_cancel₀ (mul_ne_zero hcU hcU)) hKK hlet hcopy hcounit
    (centre_zr Z R horth hpin hc hmul hunit hcross' hC laws hn Zb hk hscale hZ)
    (centre_zo R horth laws hn Zb hk)
    (centre_zs Z R horth hpin hc hmul hunit hcross' hC laws hn Zb hk hscale hZ)
    (fun b i => centrePt_passes laws hn Zb hpass b i) (fun i => ?_)
    (fun i => centrePt_counit hunit laws hn Zb hk hsN i)
  rw [hZ]
  exact centrePt_coproduct horth hpin hc hmul hunit hcross' hC laws hn Zb hk hscale hsN hD i

end Assembly

end SymPlGH.Evaluation.Ordinary.Palette
