module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsA
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeLaws
public import SymPlGH.Evaluation.Ordinary.Palette.Notation

/-!
# The tags at block data through matrix units

Lemma 17.19 (the tags `P_g L_i R_j`), Lemma 17.27.

A tag of the strand at block states `ε` (the grade factor of `g`, then the left multiplication by `ε_i` and the right
multiplication by `ε_j`) is the grade reader of its grade followed by the left and the right
multiplications by the sums of the diagonal matrix units of its two blocks, when these sums are the block states and
the grades of the refined tags are injective (`pinLR_blocks`). At super points the diagonal units of a block
`s Σ c_(l p p)` sum to the point of the block unit when `Σ_p c_(l p p) = z_l` (`sum_superEvenPt_diag`), and every
point of a coordinate vector lies in the neutral grade (`superEvenPt_comp_grade`): the fields `hT4` and `hz` of the
even units at the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar
open scoped Matrix

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

open scoped Notation.αA

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words)} {D : ℕ}
  {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D}
  {r : ℕ} {bs : Fin r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))} {cg : ℂ}

/-- **A tag at block states through matrix units**: the grade reader of its grade, then the multiplications by the
sums of the diagonal units of its two blocks. -/
theorem pinLR_blocks {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
    (htr : Function.Injective tagTr) {B : ℕ}
    (f : Fin r → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
    (hblk : ∀ l, ∑ p, f l p p = bs l) (w : Fin (D * (r * r))) :
    (cg • statePinA P words R O (finProdFinEquiv.symm w).1) ≫
        lmulA P words R (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1) ≫
          rmulA P words R (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2) =
      gradeOf (fun t => cg • statePinA _ _ R O t) tagTr (tagTr (finProdFinEquiv.symm w).1) ≫
        lmulA _ _ R (∑ p, f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 p p) ≫
          rmulA _ _ R (∑ q, f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 q q) := by
  have hg : gradeOf (fun t => cg • statePinA _ _ R O t) tagTr (tagTr (finProdFinEquiv.symm w).1) =
      cg • statePinA _ _ R O (finProdFinEquiv.symm w).1 := by
    unfold gradeOf
    refine Finset.sum_eq_single _ (fun s hs hne => absurd (htr (Finset.mem_filter.mp hs).2) hne) fun hn' =>
      (hn' (by simp)).elim
  rw [hg, hblk, hblk]

variable {m m' : ℕ} (U : Fin m → (𝟙_ _ ⟶ R.w αA)) {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)

end SymPlGH.Evaluation.Ordinary.Palette
