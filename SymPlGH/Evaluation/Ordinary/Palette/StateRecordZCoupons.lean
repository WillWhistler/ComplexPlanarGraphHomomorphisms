module

public import SymPlGH.Evaluation.Ordinary.Palette.StateUnitRoles
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZ
public import SymPlGH.Evaluation.Ordinary.Palette.StateZCompiled
public import SymPlGH.Evaluation.Symmetric.ReadingRangeMaps

/-!
# Maps of the record palette at refined tags between words of compiled letters, at a reading

Every compiled letter keeps its own word; for a role `h : S → T` the matrix `i_T h i_S^*` between the whole
words is used, and the empty chart is the identity (Lemma 17.27).

A map read along equalities of its two words reads along the same equalities, between the transports of the objects
(`G_cast`). On a word of compiled letters the record chart is the identity reindexing, so it is a coisometry
(`zChartL_coisometry`), and a map of the palette with field lines on states between words of compiled letters,
reindexed to the coordinates of the record, reads in the record palette at refined tags as its own reading between
the inclusion of the range of its source word and the projection onto the range of its target word, read along the
realization of the words (`recordZReading_G_reindex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

universe u v

section Cast

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {L' : Type} {B : Alphabet L'}
  (R : GeneratedReading d B)

/-- **A map read along equalities of its words reads along the same equalities.** -/
theorem _root_.SymPlGH.Evaluation.Symmetric.GeneratedReading.G_cast {X X' Y Y' : Word L'} (hX : X' = X)
    (hY : Y' = Y) (A : B.homSpan X Y) (M : Mat B.dim X' Y')
    (hM : M = A.1.submatrix (Equiv.cast (congrArg (Index B.dim) hY)) (Equiv.cast (congrArg (Index B.dim) hX)))
    (hm : M ∈ B.homSpan X' Y') :
    R.G ⟨M, hm⟩ = eqToHom (congrArg R.w hX) ≫ R.G A ≫ eqToHom (congrArg R.w hY).symm := by
  subst hX hY hM
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Equiv.cast_refl, Equiv.coe_refl,
    Matrix.submatrix_id_id]

end Cast

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

/-- **The record chart of a word of compiled letters is a coisometry.** -/
theorem zChartL_coisometry (Z : ZChart P words) :
    ∀ X : Word (PLetter L.period), codeFree X → zChartL Z X * (zChartL Z X)ᴴ = 1
  | .empty, _ => by
    change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ = 1
    rw [conjTranspose_one, Matrix.mul_one]
  | .letter none, h => absurd rfl h
  | .letter (some c), _ => by
    change (1 : Matrix (Fin (stateDim P (some c))) (Fin (stateDim P (some c))) ℂ) *
      (1 : Matrix (Fin (stateDim P (some c))) (Fin (stateDim P (some c))) ℂ)ᴴ = 1
    rw [conjTranspose_one, Matrix.mul_one]
  | .tensor X Y, h => by
    change (zChartL Z X ⊗ₖ zChartL Z Y) * (zChartL Z X ⊗ₖ zChartL Z Y)ᴴ = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, zChartL_coisometry Z X h.1, zChartL_coisometry Z Y h.2,
      one_kronecker_one]

/-- **The realization of the record is the identity on a word of compiled letters.** -/
theorem stateZRealization_realize_codeFree (Z : ZChart P words) (X : Word (PLetter L.period)) (hX : codeFree X) :
    (stateZRealization P words Z).realize X = X :=
  (stateZRealization_realize Z X).trans (zRealize_codeFree X hX)

/-- A conjugation by a coisometry read along equivalences of its rows. -/
theorem coisometry_conj_submatrix {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq γ] (CY : Matrix α β ℂ) (CX : Matrix γ δ ℂ) (N : Matrix α γ ℂ) (eY : ε ≃ α)
    (eX : ζ ≃ γ) (hY : CY * CYᴴ = 1) (hX : CX * CXᴴ = 1) :
    CY.submatrix eY id * ((CY)ᴴ * N * CX) * (CX.submatrix eX id)ᴴ = N.submatrix eY eX := by
  have e : CY.submatrix eY id * ((CY)ᴴ * N * CX) * (CX.submatrix eX id)ᴴ =
      (CY * ((CY)ᴴ * N * CX) * CXᴴ).submatrix eY eX := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id]
  rw [e, show CY * ((CY)ᴴ * N * CX) * CXᴴ = (CY * CYᴴ) * N * (CX * CXᴴ) by simp only [Matrix.mul_assoc], hY, hX,
    Matrix.one_mul, Matrix.mul_one]

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} (Z : ZChart P words)
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))

/-- **A map between words of compiled letters, reindexed to the coordinates of the record, reads in the record
palette at refined tags as its own reading** between the inclusion of the range of its source word and the projection
onto the range of its target word, along the realization of the words. -/
theorem recordZReading_G_reindex {X Y : Word (PLetter L.period)} (hX : codeFree X) (hY : codeFree Y)
    (A : (statePalette P words).homSpan X Y)
    (h : A.1.submatrix (zIdxS Z Y hY) (zIdxS Z X hX) ∈ (recordZPalette P words Z).homSpan X Y) :
    (recordZReading Z R).G ⟨A.1.submatrix (zIdxS Z Y hY) (zIdxS Z X hX), h⟩ =
      R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) X ≫
        eqToHom (congrArg R.w (stateZRealization_realize_codeFree Z X hX)) ≫ R.G A ≫
          eqToHom (congrArg R.w (stateZRealization_realize_codeFree Z Y hY)).symm ≫
            R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) Y := by
  change (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).G
    ⟨_, subPalette_homSpan_le _ _ _ _ _ h⟩ = _
  rw [GeneratedReading.ofRealizationIn_G_eq]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [Category.assoc]
  refine R.G_cast (stateZRealization_realize_codeFree Z X hX) (stateZRealization_realize_codeFree Z Y hY) A _ ?_ _
  dsimp only [SymPlGH.Evaluation.Odd.TypedRealization.chartExpand]
  rw [stateZRealization_chart, stateZRealization_chart, recordZ_reindex Z hX hY A.1]
  refine (coisometry_conj_submatrix (zChartL Z Y) (zChartL Z X) _ _ _ (zChartL_coisometry Z Y hY)
    (zChartL_coisometry Z X hX)).trans ?_
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.cast_apply, cast_cast]

/-- **The read projection of a word of compiled letters is the identity.** -/
theorem readProj_codeFree (X : Word (PLetter L.period)) (hX : codeFree X) :
    R.readProj (stateZRealization P words Z) X = 𝟙 _ := by
  refine (R.G_congr ?_).trans (R.G_one _)
  change (stateZRealization P words Z).chart X * ((stateZRealization P words Z).chart X)ᴴ = 1
  rw [stateZRealization_chart]
  have e : (zChartL Z X).submatrix
      (Equiv.cast (congrArg (Index (statePalette P words).dim) (stateZRealization_realize Z X))) id *
      ((zChartL Z X).submatrix
        (Equiv.cast (congrArg (Index (statePalette P words).dim) (stateZRealization_realize Z X))) id)ᴴ =
      (zChartL Z X * (zChartL Z X)ᴴ).submatrix
        (Equiv.cast (congrArg (Index (statePalette P words).dim) (stateZRealization_realize Z X)))
        (Equiv.cast (congrArg (Index (statePalette P words).dim) (stateZRealization_realize Z X))) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id]
  refine e.trans ?_
  rw [zChartL_coisometry Z X hX, Matrix.submatrix_one_equiv]

/-- On a word of compiled letters the projection onto the range followed by its inclusion is the identity. -/
theorem rangeOut_incl_codeFree (X : Word (PLetter L.period)) (hX : codeFree X) :
    R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) X ≫
      R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) X = 𝟙 _ :=
  (R.rangeOut_incl _ _ X).trans (readProj_codeFree Z R X hX)

/-- **The inclusion of the range of a tensor word of compiled letters** is the tensor product of the inclusions,
between the tensor comparisons. -/
theorem rangeIncl_tensor_codeFree (X Y : Word (PLetter L.period)) (hX : codeFree X) (hY : codeFree Y) :
    R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) (.tensor X Y) =
      ((R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e X Y).hom ≫
        (R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) X ⊗ₘ
          R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) Y) ≫
        (R.e ((stateZRealization P words Z).realize X) ((stateZRealization P words Z).realize Y)).inv := by
  rw [GeneratedReading.ofRealizationIn_e_hom]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, rangeOut_incl_codeFree Z R X hX,
    rangeOut_incl_codeFree Z R Y hY, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  erw [Iso.hom_inv_id, Category.comp_id]

/-- **The projection onto the range of a tensor word of compiled letters** is the tensor product of the projections,
between the tensor comparisons. -/
theorem rangeOut_tensor_codeFree (X Y : Word (PLetter L.period)) (hX : codeFree X) (hY : codeFree Y) :
    R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) (.tensor X Y) =
      (R.e ((stateZRealization P words Z).realize X) ((stateZRealization P words Z).realize Y)).hom ≫
        (R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) X ⊗ₘ
          R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) Y) ≫
        ((R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e X Y).inv := by
  rw [GeneratedReading.ofRealizationIn_e_inv]
  simp only [tensorHom_comp_tensorHom_assoc, rangeOut_incl_codeFree Z R X hX, rangeOut_incl_codeFree Z R Y hY,
    MonoidalCategory.id_tensorHom_id, Category.id_comp]
  erw [Iso.hom_inv_id_assoc]

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- The inverse unit comparison of the ranges followed by the inclusion of the range of the empty word is the inverse
unit comparison. -/
theorem e₀_inv_rangeIncl :
    (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e₀.inv ≫
      R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) .empty = R.e₀.inv := by
  rw [GeneratedReading.ofRealizationIn_e₀_inv]
  exact (Category.assoc _ _ _).trans ((congrArg (fun g => R.e₀.inv ≫ g)
    (rangeOut_incl_codeFree Z R .empty trivial)).trans (Category.comp_id _))

/-- **The inclusion of the range of the empty word** is the unit comparison of the ranges followed by the inverse
unit comparison. -/
theorem rangeIncl_empty :
    R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) .empty =
      (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e₀.hom ≫ R.e₀.inv := by
  exact (Iso.hom_inv_id_assoc _ _).symm.trans
    (congrArg (fun g => (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e₀.hom ≫ g)
      (e₀_inv_rangeIncl Z R))

/-- **The projection onto the range of the empty word** is the unit comparison followed by the inverse unit
comparison of the ranges. -/
theorem rangeOut_empty :
    R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) .empty =
      R.e₀.hom ≫ (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e₀.inv := by
  rw [GeneratedReading.ofRealizationIn_e₀_inv]
  exact (Iso.hom_inv_id_assoc _ _).symm

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- The inverse tensor comparison read along equalities of the two words. -/
theorem e_inv_eqToHom {X X' Y Y' : Word (PLetter L.period)} (hX : X' = X) (hY : Y' = Y) :
    (R.e X' Y').inv ≫ eqToHom (congrArg R.w (congrArg₂ Word.tensor hX hY)) =
      (eqToHom (congrArg R.w hX) ⊗ₘ eqToHom (congrArg R.w hY)) ≫ (R.e X Y).inv := by
  subst hX hY
  simp only [eqToHom_refl, Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- The tensor comparison read along equalities of the two words. -/
theorem eqToHom_e_hom {X X' Y Y' : Word (PLetter L.period)} (hX : X' = X) (hY : Y' = Y) :
    eqToHom (congrArg R.w (congrArg₂ Word.tensor hX hY)).symm ≫ (R.e X' Y').hom =
      (R.e X Y).hom ≫ (eqToHom (congrArg R.w hX).symm ⊗ₘ eqToHom (congrArg R.w hY).symm) := by
  subst hX hY
  simp only [eqToHom_refl, Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- **The inclusion of the range of a word of compiled letters**, into the reading of the word itself. -/
def inclW (X : Word (PLetter L.period)) (hX : codeFree X) :
    (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).w X ⟶ R.w X :=
  R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) X ≫
    eqToHom (congrArg R.w (stateZRealization_realize_codeFree Z X hX))

/-- **The projection of the reading of a word of compiled letters onto its range.** -/
def outW (X : Word (PLetter L.period)) (hX : codeFree X) :
    R.w X ⟶ (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).w X :=
  eqToHom (congrArg R.w (stateZRealization_realize_codeFree Z X hX)).symm ≫
    R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) X

/-- The inclusion of a tensor word of compiled letters is the tensor product of the inclusions,
    conjugated by the tensorators. -/
theorem inclW_tensor (X Y : Word (PLetter L.period)) (hX : codeFree X) (hY : codeFree Y) :
    inclW Z R (.tensor X Y) ⟨hX, hY⟩ =
      ((R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e X Y).hom ≫
        (inclW Z R X hX ⊗ₘ inclW Z R Y hY) ≫ (R.e X Y).inv := by
  have hXr := stateZRealization_realize_codeFree Z X hX
  have hYr := stateZRealization_realize_codeFree Z Y hY
  calc inclW Z R (.tensor X Y) ⟨hX, hY⟩
      = (((R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e X Y).hom ≫
          (R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) X ⊗ₘ R.rangeIncl (stateZRealization
              P words Z) (stateZRealization_expands Z) Y) ≫
              (R.e ((stateZRealization P words Z).realize X) ((stateZRealization P words Z).realize Y)).inv) ≫
            eqToHom (congrArg R.w (stateZRealization_realize_codeFree Z (.tensor X Y) ⟨hX, hY⟩)) := by
        unfold inclW
        rw [rangeIncl_tensor_codeFree Z R X Y hX hY]
        rfl
    _ = ((R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e X Y).hom ≫
          (R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) X ⊗ₘ R.rangeIncl (stateZRealization
              P words Z) (stateZRealization_expands Z) Y) ≫
              ((R.e ((stateZRealization P words Z).realize X) ((stateZRealization P words Z).realize Y)).inv ≫
            eqToHom (congrArg R.w (congrArg₂ Word.tensor hXr hYr))) :=
        (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    _ = _ := by
        rw [e_inv_eqToHom R hXr hYr, tensorHom_comp_tensorHom_assoc]
        rfl

/-- The outclusion of a tensor word of compiled letters is the tensor product of the outclusions,
    conjugated by the tensorators. -/
theorem outW_tensor (X Y : Word (PLetter L.period)) (hX : codeFree X) (hY : codeFree Y) :
    outW Z R (.tensor X Y) ⟨hX, hY⟩ =
      (R.e X Y).hom ≫ (outW Z R X hX ⊗ₘ outW Z R Y hY) ≫
        ((R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e X Y).inv := by
  have hXr := stateZRealization_realize_codeFree Z X hX
  have hYr := stateZRealization_realize_codeFree Z Y hY
  calc outW Z R (.tensor X Y) ⟨hX, hY⟩
      = eqToHom (congrArg R.w (stateZRealization_realize_codeFree Z (.tensor X Y) ⟨hX, hY⟩)).symm ≫
          ((R.e ((stateZRealization P words Z).realize X) ((stateZRealization P words Z).realize Y)).hom ≫
            (R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) X ⊗ₘ R.rangeOut (stateZRealization
                P words Z) (stateZRealization_expands Z) Y) ≫
                ((R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e X Y).inv) := by
        unfold outW
        rw [rangeOut_tensor_codeFree Z R X Y hX hY]
        rfl
    _ = (eqToHom (congrArg R.w (congrArg₂ Word.tensor hXr hYr)).symm ≫
        (R.e ((stateZRealization P words Z).realize X) ((stateZRealization P words Z).realize Y)).hom) ≫
          (R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) X ⊗ₘ R.rangeOut (stateZRealization P
              words Z) (stateZRealization_expands Z) Y) ≫
              ((R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e X Y).inv :=
        (Category.assoc _ _ _).symm
    _ = _ := by
        rw [eqToHom_e_hom R hXr hYr, Category.assoc, tensorHom_comp_tensorHom_assoc]
        rfl

/-- The inclusion of the empty word is the composite of the unit isomorphisms. -/
theorem inclW_empty :
    inclW Z R .empty trivial =
      (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e₀.hom ≫ R.e₀.inv := by
  unfold inclW
  rw [rangeIncl_empty Z R]
  exact Category.comp_id _

/-- The outclusion of the empty word is the composite of the unit isomorphisms. -/
theorem outW_empty :
    outW Z R .empty trivial =
      R.e₀.hom ≫ (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).e₀.inv := by
  unfold outW
  rw [rangeOut_empty Z R]
  exact Category.id_comp _

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The coherence of the copy through the ranges**: a map `m : A ⟶ A ⊗ A` read between the words of one and two
letters through one comparison is, through a second comparison isomorphic to it by `i` and `o` on the letters, the
conjugate `i ≫ m ≫ (o ⊗ o)` between the words read through the second. -/
theorem copy_coherence {a z ta tt A Z TA TT : C} (ez : ta ≅ a ⊗ z) (eZ : TA ≅ A ⊗ Z) (e0 : z ≅ 𝟙_ C) (eO : Z ≅ 𝟙_ C)
    (ett : tt ≅ a ⊗ ta) (eTT : TT ≅ A ⊗ TA) (i : a ⟶ A) (o : A ⟶ a) (m : A ⟶ A ⊗ A) :
    (ez.hom ≫ (i ⊗ₘ (e0.hom ≫ eO.inv)) ≫ eZ.inv) ≫
        (eZ.hom ≫ (A ◁ eO.hom) ≫ (ρ_ A).hom ≫ m ≫ (A ◁ ((ρ_ A).inv ≫ (A ◁ eO.inv) ≫ eZ.inv)) ≫ eTT.inv) ≫
          eTT.hom ≫ (o ⊗ₘ (eZ.hom ≫ (o ⊗ₘ (eO.hom ≫ e0.inv)) ≫ ez.inv)) ≫ ett.inv =
      ez.hom ≫ (a ◁ e0.hom) ≫ (ρ_ a).hom ≫ i ≫ m ≫ (o ⊗ₘ o) ≫ (a ◁ ((ρ_ a).inv ≫ (a ◁ e0.inv) ≫ ez.inv)) ≫ ett.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  have p1 : (i ⊗ₘ (e0.hom ≫ eO.inv)) ≫ A ◁ eO.hom ≫ (ρ_ A).hom = a ◁ e0.hom ≫ (ρ_ a).hom ≫ i := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality]
  have p2 : A ◁ ((ρ_ A).inv ≫ A ◁ eO.inv ≫ eZ.inv) ≫ (o ⊗ₘ (eZ.hom ≫ (o ⊗ₘ (eO.hom ≫ e0.inv)) ≫ ez.inv)) =
      (o ⊗ₘ o) ≫ a ◁ ((ρ_ a).inv ≫ a ◁ e0.inv ≫ ez.inv) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, ← id_tensorHom a, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
    congr 1
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id_assoc,
        MonoidalCategory.tensorHom_def,
      Category.assoc, ← rightUnitor_inv_naturality_assoc]
  rw [reassoc_of% p1, reassoc_of% p2]

/-- **The coherence of the counit through the ranges.** -/
theorem counit_coherence {a z ta A Z TA : C} (ez : ta ≅ a ⊗ z) (eZ : TA ≅ A ⊗ Z) (e0 : z ≅ 𝟙_ C)
    (eO : Z ≅ 𝟙_ C) (i : a ⟶ A) (u : A ⟶ 𝟙_ C) :
    (ez.hom ≫ (i ⊗ₘ (e0.hom ≫ eO.inv)) ≫ eZ.inv) ≫ (eZ.hom ≫ (A ◁ eO.hom) ≫ (ρ_ A).hom ≫ u ≫ eO.inv) ≫
        eO.hom ≫ e0.inv =
      ez.hom ≫ (a ◁ e0.hom) ≫ (ρ_ a).hom ≫ i ≫ u ≫ e0.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality_assoc]

/-- **The coherence of the root through the ranges.** -/
theorem root_coherence {a z ta A Z TA : C} (ez : ta ≅ a ⊗ z) (eZ : TA ≅ A ⊗ Z) (e0 : z ≅ 𝟙_ C)
    (eO : Z ≅ 𝟙_ C) (o : A ⟶ a) (v : 𝟙_ C ⟶ A) :
    (e0.hom ≫ eO.inv) ≫ (eO.hom ≫ v ≫ (ρ_ A).inv ≫ (A ◁ eO.inv) ≫ eZ.inv) ≫ eZ.hom ≫
        (o ⊗ₘ (eO.hom ≫ e0.inv)) ≫ ez.inv =
      e0.hom ≫ (v ≫ o) ≫ (ρ_ a).inv ≫ (a ◁ e0.inv) ≫ ez.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 2
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]

end Coherence

end SymPlGH.Evaluation.Ordinary.Palette
