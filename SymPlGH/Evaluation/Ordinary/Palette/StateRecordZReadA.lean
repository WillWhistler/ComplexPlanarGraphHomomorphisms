module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreOps
public import SymPlGH.Evaluation.Symmetric.OpenedCodeComponents

/-!
# The controlled projector of the strand at the refined tags

Theorem 17.23 (a tag specifies a full opened point, including the two centre choices, pinned in the fibre; a
reader is a single controlled tensor with columns given by these operators), Lemma 17.19 (the centre code of the
neutral part and its points), Lemmas 17.16 and 17.19 (the tags `P̂_g L_i R_j` of `A`).

The reader of the strand at the refined tags reads the grade by the grade reader and the two centre choices by the
adjoint product of the strand, once for the left and once for the right multiplication, the middle factor passed to the
right of the right code leg by the adjoint crossing, and the code legs grouped as the record code letter
`κ ⊗ (A ⊗ A)` (`rqCentreDiag`, `rqDiagA`). Its normalized compression is a map of the record palette at refined tags
(`recordZReadA`), a multiple of the reading of one diagram.

In a reading of the palette with field lines on states, the expansion of the reader is the diagram between the range
projections of the record chart (`expandReadA_eq`). At a product point `p_g ⊗ (z_i ⊗ z_j)` of points `z` of the strand
in the range of `Π` that pass the crossing of the strand with itself, the expanded reader pins to the pin of the grade
reader at `p_g` followed by the adjoints of the left multiplication by `z_i` and of the right multiplication by `z_j`
(`pin_expandReadA`): the left factor from the adjoint product pinned on its first leg, the right factor from the
adjoint product followed by the adjoint crossing pinned on its first leg, which the point passes. So the reader of the
record pinned at the points of the record code letter is that composite between the inclusion and the projection of the
range of the strand (`recordZReadA_pinned`).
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
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "κAA" => (Word.tensor (Word.letter (none : PLetter L.period))
  (Word.tensor (Word.letter (some CompiledLetter.even : PLetter L.period))
    (Word.letter (some CompiledLetter.even : PLetter L.period))))

/-! ## The diagrams of the reader -/

section Diagrams

variable (L words)

/-- **The centre choices of the strand**: the adjoint product, then the adjoint product followed by the adjoint
crossing on the second leg, the two code legs grouped on the left. -/
def rqCentreDiag : Diagram (RecordGenX L.period words) αA (.tensor (.tensor αA αA) αA) :=
  .comp (.adjoint (.gen .mulA))
    (.comp (.tensor (.id αA) (.comp (.adjoint (.gen .mulA)) (.adjoint (crossDiag αA αA))))
      (.adjoint (.assoc αA αA αA)))

/-- **The reader of the strand at the refined tags**: the grade reader followed by the centre choices, the code legs
grouped as the realized word of the record code letter. -/
def rqDiagA : Diagram (RecordGenX L.period words) αA (.tensor κAA αA) :=
  .comp (.gen (.old (.pal .readA)))
    (.comp (.tensor (.id κ) (rqCentreDiag L words)) (.adjoint (.assoc κ (.tensor αA αA) αA)))

end Diagrams

variable (P words)

/-- **The controlled projector of the strand at the refined tags**, normalized by `cA`. -/
def recordZReadA (Z : ZChart P words) (cA : ℂ) :
    Mat (recordZPalette P words Z).dim αA (.tensor κ αA) :=
  cA • (recordZPalette P words Z).read' (X := αA) (Y := .tensor κ αA) (.gen (rqDiagA L words))

/-- The controlled projector of the strand at refined tags is real for the record legs. -/
theorem recordZReadA_real (Z : ZChart P words) (cA : ℂ) :
    RReal (F := recordZPalette P words Z) (recordZReadA P words Z cA) :=
  ⟨cA, _, rfl⟩

/-- The controlled projector of the strand as a generated map of the record palette. -/
def recordZReadAH (Z : ZChart P words) (cA : ℂ) :
    (recordZPalette P words Z).homSpan αA (.tensor κ αA) :=
  ⟨recordZReadA P words Z cA, (recordZReadA_real P words Z cA).mem⟩

variable {P words}

/-! ## The reader at the product points -/

section Product

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q}
  (Z : ZChart P words) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words)) {D m : ℕ}
  (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **The expanded controlled projector of the strand** is its diagram followed by the range projection of the record
chart on the code leg. -/
theorem expandReadA_eq (cA : ℂ) :
    R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z) (zSub Z (recordZReadAH P words Z cA)) =
      cA • (R.diag (recordGenMapX P words Z.proj) (rqDiagA L words) ≫
        R.diag (recordGenMapX P words Z.proj) (.tensor projDiag (.id αA))) := by
  have hm : (stateZRealization P words Z).chartExpand (zSub Z (recordZReadAH P words Z cA)).1 =
      cA • (recordPaletteX P words Z.proj).read' (.comp (.id αA)
        (.comp (rqDiagA L words) (.tensor projDiag (.id αA)))) :=
    compress_sandwich_smul (zChartX Z (.tensor κ αA)) (zChartX Z αA)
      ((recordPaletteX P words Z.proj).read' (rqDiagA L words)) cA _ _ (zRangeDiag_read Z _) (zRangeDiag_read Z _)
  have hg := R.G_read' (recordGenMapX P words Z.proj)
    (.comp (.id αA) (.comp (rqDiagA L words) (.tensor projDiag (.id αA))))
  have h := ((R.G_congr (f := ⟨_, stateZRealization_expands Z (zSub Z (recordZReadAH P words Z cA)).2⟩)
    (g := cA • (⟨_, subPalette_homSpan_le _ _ _ _ _ ((recordPaletteX P words Z.proj).read_mem
      (.comp (.id αA) (.comp (rqDiagA L words) (.tensor projDiag (.id αA)))))⟩ :
      (statePalette P words).homSpan αA (.tensor κAA αA))) hm).trans (R.G_smul _ _)).trans
    (congrArg (fun t => cA • t) hg)
  rw [GeneratedReading.diag_comp, GeneratedReading.diag_id, Category.id_comp, GeneratedReading.diag_comp] at h
  exact h

/-- The adjoint product of the strand pinned on its first leg is the adjoint of the left multiplication. -/
theorem pin_adjoint_mulA (x : 𝟙_ _ ⟶ R.w αA) :
    pin (DaggerKaroubi.monoidalDagger d)
        ((DaggerKaroubi.monoidalDagger d).adjoint (R.G (stateMulA P words)) ≫ (R.e αA αA).hom) x =
      (DaggerKaroubi.monoidalDagger d).adjoint (lmulA P words R x) := by
  rw [lmulA, adjoint_point_read, mulReadA, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    GeneratedReading.adjoint_e_inv]

/-- **The adjoint product followed by the adjoint crossing, pinned on its first leg at a point passing the crossing**,
is the adjoint of the right multiplication by the point. -/
theorem pin_adjoint_mulA_cross (x : 𝟙_ _ ⟶ R.w αA)
    (hx : R.PointPasses x (R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even)))) :
    pin (DaggerKaroubi.monoidalDagger d)
        (((DaggerKaroubi.monoidalDagger d).adjoint (R.G (stateMulA P words)) ≫
          (DaggerKaroubi.monoidalDagger d).adjoint
            (R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even)))) ≫
          (R.e αA αA).hom) x =
      (DaggerKaroubi.monoidalDagger d).adjoint (rmulA P words R x) := by
  have h := congrArg (DaggerKaroubi.monoidalDagger d).adjoint hx
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, R.e_unitary, GeneratedReading.adjoint_e_inv,
    Category.assoc] at h
  have hρ : (DaggerKaroubi.monoidalDagger d).adjoint (ρ_ (R.w αA)).inv = (ρ_ (R.w αA)).hom := by
    rw [← (DaggerKaroubi.monoidalDagger d).adjoint_rightUnitor, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint]
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_leftUnitor, hρ] at h
  have h' : (DaggerKaroubi.monoidalDagger d).adjoint
        (R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even))) ≫
        (R.e αA αA).hom ≫ ((DaggerKaroubi.monoidalDagger d).adjoint x ▷ R.w αA) ≫ (λ_ (R.w αA)).hom =
      (R.e αA αA).hom ≫ (R.w αA ◁ (DaggerKaroubi.monoidalDagger d).adjoint x) ≫ (ρ_ (R.w αA)).hom := by
    calc _ = (R.e αA αA).hom ≫ ((R.e αA αA).inv ≫ (DaggerKaroubi.monoidalDagger d).adjoint
          (R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even))) ≫
          (R.e αA αA).hom ≫ ((DaggerKaroubi.monoidalDagger d).adjoint x ▷ R.w αA)) ≫ (λ_ (R.w αA)).hom := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [h]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [rmulA, (DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, hρ, mulReadA, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    GeneratedReading.adjoint_e_inv]
  unfold pin
  simp only [Category.assoc]
  rw [h']

/-- **The expanded controlled projector of the strand pinned at a product point** `p_g ⊗ (z_i ⊗ z_j)`: the pin of
the grade reader at `p_g`, then the adjoints of the left multiplication by `z_i` and of the right multiplication by
`z_j`, for points in the range of `Π` passing the crossing of the strand with itself. -/
theorem pin_expandReadA (cA : ℂ) (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (hpass : ∀ j, R.PointPasses (z j)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even))))
    (k : Fin (D * (m * m))) :
    pin (DaggerKaroubi.monoidalDagger d)
        (R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
            (zSub Z (recordZReadAH P words Z cA)) ≫ (R.e κAA αA).hom) (productPoints R O z k) =
      cA • (statePinA P words R O (finProdFinEquiv.symm k).1 ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (lmulA P words R (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1)) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (rmulA P words R (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2))) := by
  have hP : productPoints R O z k ≫ (DaggerKaroubi.monoidalDagger d).adjoint (projK Z R) = productPoints R O z k :=
    (congrArg (productPoints R O z k ≫ ·)
      (R.readProj_adjoint (stateZRealization P words Z) (Word.letter none))).trans (productPoints_projK Z R O z zr k)
  have hT : R.diag (recordGenMapX P words Z.proj) (.tensor projDiag (.id αA)) ≫ (R.e κAA αA).hom =
      (R.e κAA αA).hom ≫ (projK Z R ▷ R.w αA) := by
    rw [projK_eq]
    simp only [GeneratedReading.diag, Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.tensorHom_id]
  have e1 : R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
        (zSub Z (recordZReadAH P words Z cA)) ≫ (R.e κAA αA).hom =
      cA • ((R.diag (recordGenMapX P words Z.proj) (rqDiagA L words) ≫ (R.e κAA αA).hom) ≫
        (projK Z R ▷ R.w αA)) := by
    rw [expandReadA_eq]
    exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (cA • ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hT).trans (Category.assoc _ _ _).symm)))
  have e2 := R.pin_diag_tensorPoint (recordGenMapX P words Z.proj) (.gen (.old (.pal .readA))) (rqCentreDiag L words)
    (O.pt (finProdFinEquiv.symm k).1) (centrePairs R z (finProdFinEquiv.symm k).2)
  have e3 := R.pin_diag_tensorPoint (recordGenMapX P words Z.proj) (.adjoint (.gen .mulA))
    (.comp (.adjoint (.gen .mulA)) (.adjoint (crossDiag αA αA)))
    (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1) (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)
  refine (congrArg (fun x => pin (DaggerKaroubi.monoidalDagger d) x (productPoints R O z k)) e1).trans
    ((pin_smul _ _ _ _).trans (congrArg (cA • ·) ((pin_comp_fixed _ _ _ _ hP).trans ?_)))
  exact e2.trans (congrArg₂ (· ≫ ·) rfl (e3.trans
    (congrArg₂ (· ≫ ·) (pin_adjoint_mulA R _) (pin_adjoint_mulA_cross R _ (hpass _)))))

/-- **The controlled projector of the record pinned at the points of the record code letter** is the expanded pin
between the inclusion and the projection of the range of the strand. -/
theorem recordZReadA_pinned (cA : ℂ) (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj)
    (hpass : ∀ j, R.PointPasses (z j)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some CompiledLetter.even))))
    (k : Fin (D * (m * m))) :
    (recordZReading Z R).pinned (recordZPoints Z R (productPoints R O z) (productPoints_projK Z R O z zr)
        (productPoints_orth R O z zo) (productPoints_sumK Z R O z zs)) (recordZReadAH P words Z cA) k =
      R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) αA ≫
        (cA • (statePinA P words R O (finProdFinEquiv.symm k).1 ≫
          (DaggerKaroubi.monoidalDagger d).adjoint
            (lmulA P words R (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1)) ≫
          (DaggerKaroubi.monoidalDagger d).adjoint
            (rmulA P words R (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)))) ≫
        R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) αA := by
  rw [← pin_expandReadA Z R O z cA zr hpass k]
  exact R.rangeOpenedPoints_pinned (stateZRealization P words Z) (stateZRealization_expands Z)
    (zSub Z (recordZReadAH P words Z cA)) (productPoints R O z) (productPoints_projK Z R O z zr)
    (productPoints_orth R O z zo) (productPoints_sumK Z R O z zs) k

end Product

end SymPlGH.Evaluation.Ordinary.Palette
