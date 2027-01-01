module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreDiagram
public import SymPlGH.Evaluation.Ordinary.Palette.StateZAlgebraic

/-!
# The chart of the record code letter at the centre projection

See Lemmas 17.19 and 17.26. A generated reading is injective (`reading_G_injective`) and reads the identity
of the unit as a nonzero map (`reading_unit_ne_zero`). For a reading of the palette with field lines on states whose
strand carries orthonormal points with the properties of `StateCentreDiagram`, the centre projection reads as the
projection onto the orthonormal normalized block points (`statePZ_eq_centreSum`), a self-adjoint idempotent
(`statePZ_read_idem`, `statePZ_read_adjoint`); so the centre projection of the palette is a self-adjoint idempotent
matrix (`statePZ_mul_self_of_centre`, `statePZ_adjoint_of_centre`), and it has a chart of the record code letter with
algebraic entries (`exists_zChart_of_centre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix

universe u v

/-- **A generated reading is injective**: it is linear and reads no nonzero map as zero. -/
theorem reading_G_injective {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {L₀ : Type} {F : Alphabet L₀}
    (R : GeneratedReading d F) {X Y : Word L₀}
    {f g : F.homSpan X Y} (h : R.G f = R.G g) : f = g := by
  have h0 : R.G (f + (-1 : ℂ) • g) = 0 := by rw [R.G_add, R.G_smul, h, neg_one_smul, add_neg_cancel]
  have h1 := congrArg Subtype.val (R.G_faithful _ h0)
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, neg_one_smul] at h1
  exact Subtype.ext (add_neg_eq_zero.mp h1)

/-- **The identity of the unit is not zero** in the category of a generated reading: it is the reading of the identity
of the empty word, through the unit comparison. -/
theorem reading_unit_ne_zero {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
    {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {L₀ : Type}
    {F : Alphabet L₀} (R : GeneratedReading d F) : 𝟙 (𝟙_ Q) ≠ 0 := by
  intro h
  have h2 : R.G ⟨1, F.one_mem .empty⟩ = 0 := by
    rw [R.G_one]
    have e : 𝟙 (R.w .empty) = R.e₀.hom ≫ 𝟙 (𝟙_ Q) ≫ R.e₀.inv := by rw [Category.id_comp, Iso.hom_inv_id]
    rw [e, h, Limits.zero_comp, Limits.comp_zero]
  have h3 := congrArg (fun f : F.homSpan .empty .empty => f.1 () ()) (R.G_faithful _ h2)
  simp at h3

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

section Chart

open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {k : ℕ}
  {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u) {c : ℂ} (hpin : PinScales R u c) (hc : star c = c)
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp) {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hcross : CrossFlips R u) (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {Dk : ℕ}
  (hk : ∀ l, Zb.k l = Dk) (hscale : pzScale P * c ^ 20 = sN * star sN)

include horth hpin hc hmul hunit hcross hC hk hscale in
/-- **The reading of the centre projection is idempotent**: it is the projection onto the orthonormal normalized
block points. -/
theorem statePZ_read_idem : R.G (statePZ P words) ≫ R.G (statePZ P words) = R.G (statePZ P words) := by
  rw [← statePZ_eq_centreSum horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale]
  exact pointsProj_idem (d := d) (u := fun i => centrePt u (Zb.z i) Dk)
    (centrePt_orth (coordAlgebra laws hn) (coordAlgebra_special laws hn) horth Zb hk)

include horth hpin hc hmul hunit hcross hC hk hscale in
/-- **The reading of the centre projection is self-adjoint.** -/
theorem statePZ_read_adjoint : d.adjoint (R.G (statePZ P words)) = R.G (statePZ P words) := by
  rw [← statePZ_eq_centreSum horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale]
  exact pointsProj_adjoint d (fun i => centrePt u (Zb.z i) Dk)

include horth hpin hc hmul hunit hcross hC hk hscale in
/-- **The centre projection of the palette is an idempotent matrix.** -/
theorem statePZ_mul_self_of_centre : (statePZ P words).1 * (statePZ P words).1 = (statePZ P words).1 :=
  congrArg Subtype.val (reading_G_injective R ((R.G_comp (statePZ P words) (statePZ P words)).trans
    (statePZ_read_idem horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale)))

include horth hpin hc hmul hunit hcross hC hk hscale in
/-- **The centre projection of the palette is a self-adjoint matrix.** -/
theorem statePZ_adjoint_of_centre : (statePZ P words).1ᴴ = (statePZ P words).1 :=
  congrArg Subtype.val (reading_G_injective R ((R.G_adjoint (statePZ P words)).trans
    (statePZ_read_adjoint horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale)))

include horth hpin hc hmul hunit hcross hC hk hscale in
/-- **The centre projection has a chart of the record code letter with algebraic entries** (Lemmas 17.19 and 17.26). -/
theorem exists_zChart_of_centre :
    ∃ Z : ZChart P words, Z.proj = statePZ P words ∧ ∀ r a, IsAlgebraic ℚ (Z.iso r a) :=
  exists_zChart_algebraic P words (statePZ P words)
    (statePZ_mul_self_of_centre horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale)
    (statePZ_adjoint_of_centre horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale)
    (statePZ_algebraic P words (statePZ_mul_self_of_centre horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale))

end Chart

end SymPlGH.Evaluation.Ordinary.Palette
