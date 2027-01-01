module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCentrePoints
public import SymPlGH.Evaluation.Symmetric.SuperCentrePoints
public import SymPlGH.Evaluation.Symmetric.SuperPointsCoordAlgebra
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The normalized graded block points of super points of the read strand

Lemmas 17.19, 17.16 and 17.27.

Let super points `U`, `V` of the read strand carry the read product in coordinates, and let `Zb` be graded blocks of
their coordinate superalgebra of one dimension `D`. The graded blocks have no odd coordinates
(`SuperPoints.evenBlocks_odd_zero`), so the normalized block points `z_l = D^(-1/2) Σ_n z_l(n) U_n` are orthonormal
(`SuperPoints.blockPts_orth`); when the centre projection is the projection onto them and a chart of the record code
letter is at the centre projection, they resolve the reading of the chart and are fixed by it
(`SuperPoints.blockPts_sum`, `SuperPoints.blockPts_fix`). The block states are `s √D` times the normalized block points
(`SuperPoints.blockStates_smul`), and combinations of points passing a map literally pass it
(`pointPasses_coordPt`), so the block points pass every crossing the even points pass (`SuperPoints.blockPts_pass`).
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
open scoped Matrix

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}

/-- **A combination of points passing a map literally passes it.** -/
theorem pointPasses_coordPt {L' : Type} {F : Alphabet L'} {R : GeneratedReading d F} {X Y : Word L'} {k : ℕ}
    {u : Fin k → (𝟙_ Q ⟶ R.w X)} {c : R.w (.tensor X Y) ⟶ R.w (.tensor Y X)} (hu : ∀ i, R.PointPasses (u i) c)
    (x : Fin k → ℂ) : R.PointPasses (coordPt u x) c := by
  unfold GeneratedReading.PointPasses at hu ⊢
  rw [coordPt_apply, sum_whiskerRight, Preadditive.sum_comp, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hu i, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    Linear.comp_smul]

variable {R : GeneratedReading d (statePalette P words)} {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {V : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
  {μ : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
  {η : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
  (hP : SuperPoints d ε Pr U V μ η M e) {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ)
  (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
  (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n)
  (Zb : (SuperPoints.coordAlgebra hP eqv s laws hn).EvenBlocks)

open scoped TypedRecord.Ribbon.Notation.Ec

set_option hygiene false in
local notation "zS" => fun l : Fin Zb.r => centrePt U (evenBlockCoord Zb Ec l) Dk

variable {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) (hD : Dk ≠ 0)

/-- **The normalized graded block points pass every map the even points pass literally.** -/
theorem SuperPoints.blockPts_pass {Y : Word (PLetter L.period)}
    {c : R.w (.tensor (Word.letter (some CompiledLetter.even : PLetter L.period)) Y) ⟶
      R.w (.tensor Y (Word.letter (some CompiledLetter.even : PLetter L.period)))}
    (hU : ∀ i, R.PointPasses (U i) c) (l : Fin Zb.r) : R.PointPasses ((zS) l) c :=
  pointPasses_coordPt hU _

include hD in
/-- **The block states are `s √D` times the normalized graded block points.** -/
theorem SuperPoints.blockStates_smul (l : Fin Zb.r) :
    coordPt U (fun k => s * Zb.z l (Ec (.inl k))) = (s * ((Real.sqrt Dk : ℝ) : ℂ)) • (zS) l := by
  have hsq : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hD)).ne'
  beta_reduce
  rw [centrePt, ← map_smul]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, evenBlockCoord]
  field_simp

end SymPlGH.Evaluation.Ordinary.Palette
