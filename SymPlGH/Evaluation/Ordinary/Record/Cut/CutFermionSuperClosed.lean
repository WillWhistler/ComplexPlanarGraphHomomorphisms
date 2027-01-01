module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBlockData

/-!
# The span of the even super points is closed under the read product and contains the read unit

See Lemmas 17.16 and 17.19. For super points of the
read strand, the projection onto the even points fixes the read unit (`SuperPoints.unit_comp_pointsProj_even`), and the
product of two even points lies in their span, so the product on the tensor square of the projection followed by the
projection is the product on the tensor square (`SuperPoints.mul_pointsProj_even_closed`). The graded blocks are of
type M or of type Q (`SuperPoints.of_blockTypes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type*} {instC : Category Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
  (hP : SuperPoints d ε Pr U Wo (mulReadA P words R) (unitReadA P words R) M e)

include hP in
/-- **The projection onto the even super points fixes the read unit.** -/
theorem SuperPoints.unit_comp_pointsProj_even : unitReadA P words R ≫ pointsProj d U = unitReadA P words R := by
  rw [hP.unit, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Linear.smul_comp, point_comp_pointsProj (SuperPoints.pointsOrth_even R hP)]

include hP in
/-- **The span of the even super points is closed under the read product.** -/
theorem SuperPoints.mul_pointsProj_even_closed :
    (pointsProj d U ⊗ₘ pointsProj d U) ≫ mulReadA P words R ≫ pointsProj d U =
      (pointsProj d U ⊗ₘ pointsProj d U) ≫ mulReadA P words R := by
  rw [pointsProj_tensor, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : OpenedPoints.tensorPt (U p.1) (U p.2) ≫ mulReadA P words R =
      ∑ k, M (.inl p.1) (.inl p.2) (.inl k) • U k := by
    rw [OpenedPoints.tensorPt, Category.assoc]
    exact hP.ee p.1 p.2
  rw [Category.assoc, Category.assoc, reassoc_of% h, h, Preadditive.sum_comp]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [Linear.smul_comp, point_comp_pointsProj (SuperPoints.pointsOrth_even R hP)]

include hP in
/-- **The graded blocks of super points of the read strand are of type M or of type Q** (Lemma 17.19): a
statement that holds for blocks of dimension `B²` and for blocks of dimension `2 B²`, `B > 0`, holds. -/
theorem SuperPoints.of_blockTypes {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
    (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0)
    (hε : d.adjoint ε.hom = ε.inv) {c₀ : ℂ}
    (hpin : R.diag (recordGenMapX P words 0) vacPinDiag = c₀ • superProj d U Wo) (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips U Wo (strandCrossRead R)) (hscale : pzScale P * c₀ ^ 20 = s * star s)
    (h1 : 𝟙 (𝟙_ Q) ≠ 0) (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Goal : Prop}
    (hM : ∀ B : ℕ, 0 < B → (∀ l, Zb.k l = B ^ 2) → Goal)
    (hQ : ∀ B : ℕ, 0 < B → (∀ l, Zb.k l = 2 * B ^ 2) → Goal) : Goal := by
  obtain ⟨μ, B, hμ12, hB, hk, -⟩ :=
    SuperPoints.exists_blockDim_of_read R hP eqv hs laws hn hf0 hε hpin hc₀ hX hscale h1 Zb
  rcases hμ12 with rfl | rfl
  · exact hM B hB fun l => (hk l).trans (one_mul _)
  · exact hQ B hB hk

end SymPlGH.Evaluation.Ordinary.Palette
