module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZReadA

/-!
# The controlled projector of an odd strand at the refined tags

Theorem 17.23 (on a typed `X` only the total grade reader `E_k = j^* Π_k j` is put, a reader being a single
controlled tensor with columns given by these operators; the left and right even-centre readers on `X` are the
two balanced actions of the centre code of Lemma 17.19, resolutions by orthogonal projections commuting with
`E_k`).

The reader of an odd strand at the refined tags reads the total grade by the total grade reader of the strand
and the two centres by the two centre readers (Theorem 17.23): the adjoint of the left action of the strand on
the odd strand on the first centre leg (`leftActDiagX`, built from the read projections of the odd strand into
its pair and back, the product of the strand and the left action on the dual), and on the second the split as a
map `X → X ⊗ A` (`splitDiag`) with its strand leg passed to the left of the odd strand by the adjoint crossing
(`rqSplitDiag`), the code legs grouped as the realized word `κ ⊗ (A ⊗ A)` of the record code letter
(`rqDiagX`). Its normalized compression is a map of the record palette at refined tags (`recordZReadX`), a
multiple of the reading of one diagram.

In a reading of the palette with field lines on states, the expansion of the reader is the diagram between the range
projections of the record chart (`expandReadX_eq`). The adjoint left action pinned at a point is the adjoint of the
left action of the point (`pin_leftReader`, `lmulX`), and the split followed by the adjoint crossing, pinned at a point
passing the crossing of the strand past the odd strand, is the adjoint of the right action of the point through the
split (`pin_split_cross`, `rmulX`). So at a product point `p_k ⊗ (z_i ⊗ z_j)` the expanded reader pins to the pin of the
total grade reader at `p_k` followed by the adjoints of the left action of `z_i` and of the right action of `z_j`
(`pin_expandReadX`), and the reader of the record pinned at the points of the record code letter is that composite
between the inclusion and the projection of the range of the odd strand (`recordZReadX_pinned`).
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

/-- **The split of an odd strand as a map `X → X ⊗ A`**: the split role between its right-nested words. -/
def splitDiag (o : Bool) :
    Diagram (RecordGenX L.period words) (.letter (some (CompiledLetter.odd o)))
      (.tensor (.letter (some (CompiledLetter.odd o))) αA) :=
  .comp (.adjoint (.unitR _))
    (.comp (.gen (.old (.pal (.role (.split o) trivial)))) (.tensor (.id _) (.unitR αA)))

/-- **The left action of the strand on an odd strand** `A ⊗ X → X` in the enlarged record palette: on `X` the product
on the first strand of the pair between the read projections, on its dual the generated left action. -/
def leftActDiagX : (o : Bool) →
    Diagram (RecordGenX L.period words) (.tensor αA (.letter (some (CompiledLetter.odd o))))
      (.letter (some (CompiledLetter.odd o)))
  | true => .comp (.tensor (.id αA) (.gen (.pairOpen true)))
      (.comp (.adjoint (.assoc αA αA αA)) (.comp (.tensor (.gen .mulA) (.id αA)) (.gen (.pairClose true))))
  | false => .gen .leftDual

/-- **The two centre readers of an odd strand** (Theorem 17.23): the adjoint of
the left action of the strand on the first centre leg, then the split with its strand leg passed to the left of the odd
strand by the adjoint crossing on the second, the two centre legs grouped. -/
def rqSplitDiag (o : Bool) :
    Diagram (RecordGenX L.period words) (.letter (some (CompiledLetter.odd o)))
      (.tensor (.tensor αA αA) (.letter (some (CompiledLetter.odd o)))) :=
  .comp (.adjoint (leftActDiagX L words o))
    (.comp (.tensor (.id αA) (.comp (splitDiag L words o)
      (.adjoint (crossDiag αA (.letter (some (CompiledLetter.odd o)))))))
      (.adjoint (.assoc αA αA (.letter (some (CompiledLetter.odd o))))))

/-- **The reader of an odd strand at the refined tags**: the total grade reader followed by the centre choice, the code
legs grouped as the realized word of the record code letter. -/
def rqDiagX (o : Bool) :
    Diagram (RecordGenX L.period words) (.letter (some (CompiledLetter.odd o)))
      (.tensor κAA (.letter (some (CompiledLetter.odd o)))) :=
  .comp (.gen (.old (.pal (.readX o))))
    (.comp (.tensor (.id κ) (rqSplitDiag L words o)) (.adjoint (.assoc κ (.tensor αA αA) _)))

end Diagrams

variable (P words)

/-- **The controlled projector of an odd strand at the refined tags**, normalized by `cX`. -/
def recordZReadX (Z : ZChart P words) (o : Bool) (cX : ℂ) :
    Mat (recordZPalette P words Z).dim (.letter (some (CompiledLetter.odd o)))
      (.tensor κ (.letter (some (CompiledLetter.odd o)))) :=
  cX • (recordZPalette P words Z).read' (X := .letter (some (CompiledLetter.odd o)))
    (Y := .tensor κ (.letter (some (CompiledLetter.odd o)))) (.gen (rqDiagX L words o))

/-- The controlled projector of an odd strand at refined tags is real for the record legs. -/
theorem recordZReadX_real (Z : ZChart P words) (o : Bool) (cX : ℂ) :
    RReal (F := recordZPalette P words Z) (recordZReadX P words Z o cX) :=
  ⟨cX, _, rfl⟩

/-- The controlled projector of an odd strand as a generated map of the record palette. -/
def recordZReadXH (Z : ZChart P words) (o : Bool) (cX : ℂ) :
    (recordZPalette P words Z).homSpan (.letter (some (CompiledLetter.odd o)))
      (.tensor κ (.letter (some (CompiledLetter.odd o)))) :=
  ⟨recordZReadX P words Z o cX, (recordZReadX_real P words Z o cX).mem⟩

/-- **The total grade reader of an odd strand** `X → κ ⊗ X`, as a map of the palette. -/
def stateReadX (o : Bool) :
    (statePalette P words).homSpan (.letter (some (CompiledLetter.odd o)))
      (.tensor (.letter none) (.letter (some (CompiledLetter.odd o)))) :=
  ⟨(statePalette P words).read (statePaletteGen P words (.readX o)), (statePalette P words).gen_mem _⟩

variable {P words}

/-! ## Pins -/

section Pins

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] (d : MonoidalDagger Q)

end Pins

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

/-- **The expanded controlled projector of an odd strand** is its diagram followed by the range projection of the
record chart on the code leg. -/
theorem expandReadX_eq (o : Bool) (cX : ℂ) :
    R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z) (zSub Z (recordZReadXH P words Z o cX)) =
      cX • (R.diag (recordGenMapX P words Z.proj) (rqDiagX L words o) ≫
        R.diag (recordGenMapX P words Z.proj) (.tensor projDiag (.id (.letter (some (CompiledLetter.odd o)))))) := by
  have hm : (stateZRealization P words Z).chartExpand (zSub Z (recordZReadXH P words Z o cX)).1 =
      cX • (recordPaletteX P words Z.proj).read' (.comp (.id (.letter (some (CompiledLetter.odd o))))
        (.comp (rqDiagX L words o) (.tensor projDiag (.id (.letter (some (CompiledLetter.odd o))))))) :=
    compress_sandwich_smul (zChartX Z (.tensor κ (.letter (some (CompiledLetter.odd o)))))
      (zChartX Z (.letter (some (CompiledLetter.odd o))))
      ((recordPaletteX P words Z.proj).read' (rqDiagX L words o)) cX _ _ (zRangeDiag_read Z _) (zRangeDiag_read Z _)
  have hg := R.G_read' (recordGenMapX P words Z.proj)
    (.comp (.id (.letter (some (CompiledLetter.odd o))))
      (.comp (rqDiagX L words o) (.tensor projDiag (.id (.letter (some (CompiledLetter.odd o)))))))
  have h := ((R.G_congr (f := ⟨_, stateZRealization_expands Z (zSub Z (recordZReadXH P words Z o cX)).2⟩)
    (g := cX • (⟨_, subPalette_homSpan_le _ _ _ _ _ ((recordPaletteX P words Z.proj).read_mem
      (.comp (.id (.letter (some (CompiledLetter.odd o))))
        (.comp (rqDiagX L words o) (.tensor projDiag (.id (.letter (some (CompiledLetter.odd o))))))))⟩ :
      (statePalette P words).homSpan (.letter (some (CompiledLetter.odd o)))
        (.tensor κAA (.letter (some (CompiledLetter.odd o)))))) hm).trans (R.G_smul _ _)).trans
    (congrArg (fun t => cX • t) hg)
  rw [GeneratedReading.diag_comp, GeneratedReading.diag_id, Category.id_comp, GeneratedReading.diag_comp] at h
  exact h

/-- **The right action of a point of the strand on an odd strand through the split**: `x ↦ split* (1 ⊗ x)`. -/
def rmulX (o : Bool) (x : 𝟙_ _ ⟶ R.w αA) :
    R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ x) ≫
    (R.e (.letter (some (CompiledLetter.odd o))) αA).inv ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (R.diag (recordGenMapX P words Z.proj) (splitDiag L words o))

/-- **The left action of a point of the strand on an odd strand**: `x ↦ λ (x ⊗ 1)` followed by the left action. -/
def lmulX (o : Bool) (x : 𝟙_ _ ⟶ R.w αA) :
    R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫
    (R.e αA (.letter (some (CompiledLetter.odd o)))).inv ≫
      R.diag (recordGenMapX P words Z.proj) (leftActDiagX L words o)

/-- **The adjoint left action pinned on its strand leg at a point** is the adjoint of the left action of the point. -/
theorem pin_leftReader (o : Bool) (x : 𝟙_ _ ⟶ R.w αA) :
    pin (DaggerKaroubi.monoidalDagger d)
        (R.diag (recordGenMapX P words Z.proj) (.adjoint (leftActDiagX L words o)) ≫
          (R.e αA (.letter (some (CompiledLetter.odd o)))).hom) x =
      (DaggerKaroubi.monoidalDagger d).adjoint (lmulX Z R o x) := by
  have hlu : (DaggerKaroubi.monoidalDagger d).adjoint (λ_ (R.w (.letter (some (CompiledLetter.odd o))))).inv =
      (λ_ (R.w (.letter (some (CompiledLetter.odd o))))).hom := by
    rw [← (DaggerKaroubi.monoidalDagger d).adjoint_leftUnitor, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint]
  unfold pin lmulX
  simp only [GeneratedReading.diag, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight, GeneratedReading.adjoint_e_inv, hlu, Category.assoc]

/-- **The split followed by the adjoint crossing, pinned on its strand leg at a point passing the crossing of the
strand past the odd strand**, is the adjoint of the right action of the point. -/
theorem pin_split_cross (o : Bool) (x : 𝟙_ _ ⟶ R.w αA)
    (hx : R.PointPasses x (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    pin (DaggerKaroubi.monoidalDagger d)
        (R.diag (recordGenMapX P words Z.proj) (.comp (splitDiag L words o)
          (.adjoint (crossDiag αA (.letter (some (CompiledLetter.odd o)))))) ≫
          (R.e αA (.letter (some (CompiledLetter.odd o)))).hom) x =
      (DaggerKaroubi.monoidalDagger d).adjoint (rmulX Z R o x) := by
  have h := congrArg (DaggerKaroubi.monoidalDagger d).adjoint hx
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, R.e_unitary, GeneratedReading.adjoint_e_inv,
    Category.assoc] at h
  have hρ : (DaggerKaroubi.monoidalDagger d).adjoint (ρ_ (R.w (.letter (some (CompiledLetter.odd o))))).inv =
      (ρ_ (R.w (.letter (some (CompiledLetter.odd o))))).hom := by
    rw [← (DaggerKaroubi.monoidalDagger d).adjoint_rightUnitor, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint]
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_leftUnitor, hρ] at h
  have h' : (DaggerKaroubi.monoidalDagger d).adjoint
        (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))) ≫
        (R.e αA (.letter (some (CompiledLetter.odd o)))).hom ≫
        ((DaggerKaroubi.monoidalDagger d).adjoint x ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫
        (λ_ (R.w (.letter (some (CompiledLetter.odd o))))).hom =
      (R.e (.letter (some (CompiledLetter.odd o))) αA).hom ≫
        (R.w (.letter (some (CompiledLetter.odd o))) ◁ (DaggerKaroubi.monoidalDagger d).adjoint x) ≫
        (ρ_ (R.w (.letter (some (CompiledLetter.odd o))))).hom := by
    calc _ = (R.e (.letter (some (CompiledLetter.odd o))) αA).hom ≫
          ((R.e (.letter (some (CompiledLetter.odd o))) αA).inv ≫ (DaggerKaroubi.monoidalDagger d).adjoint
            (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))) ≫
          (R.e αA (.letter (some (CompiledLetter.odd o)))).hom ≫
          ((DaggerKaroubi.monoidalDagger d).adjoint x ▷ R.w (.letter (some (CompiledLetter.odd o))))) ≫
          (λ_ (R.w (.letter (some (CompiledLetter.odd o))))).hom := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [h]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [rmulX, (DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, hρ,
    (DaggerKaroubi.monoidalDagger d).adjoint_adjoint, GeneratedReading.adjoint_e_inv]
  unfold pin
  simp only [GeneratedReading.diag_comp, Category.assoc]
  rw [show R.diag (recordGenMapX P words Z.proj) (.adjoint (crossDiag αA (.letter (some (CompiledLetter.odd o))))) =
    (DaggerKaroubi.monoidalDagger d).adjoint
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))) from rfl, h']

/-- **The expanded controlled projector of an odd strand pinned at a product point** `p_k ⊗ (z_i ⊗ z_j)`: the pin of
the total grade reader at `p_k`, then the adjoint of the left action of `z_i` and the adjoint of the right action of
`z_j` through the split, for points in the range of `Π` passing the crossing of the strand past the odd strand. -/
theorem pin_expandReadX (o : Bool) (cX : ℂ) (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (k : Fin (D * (m * m))) :
    pin (DaggerKaroubi.monoidalDagger d)
        (R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
            (zSub Z (recordZReadXH P words Z o cX)) ≫ (R.e κAA (.letter (some (CompiledLetter.odd o)))).hom)
        (productPoints R O z k) =
      cX • (pin (DaggerKaroubi.monoidalDagger d) (R.G (stateReadX P words o) ≫
          (R.e (.letter none) (.letter (some (CompiledLetter.odd o)))).hom) (O.pt (finProdFinEquiv.symm k).1) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (lmulX Z R o (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1)) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (rmulX Z R o (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2))) := by
  have hP : productPoints R O z k ≫ (DaggerKaroubi.monoidalDagger d).adjoint (projK Z R) = productPoints R O z k :=
    (congrArg (productPoints R O z k ≫ ·)
      (R.readProj_adjoint (stateZRealization P words Z) (Word.letter none))).trans (productPoints_projK Z R O z zr k)
  have hT : R.diag (recordGenMapX P words Z.proj) (.tensor projDiag (.id (.letter (some (CompiledLetter.odd o))))) ≫
      (R.e κAA (.letter (some (CompiledLetter.odd o)))).hom =
      (R.e κAA (.letter (some (CompiledLetter.odd o)))).hom ≫
        (projK Z R ▷ R.w (.letter (some (CompiledLetter.odd o)))) := by
    rw [projK_eq]
    simp only [GeneratedReading.diag, Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.tensorHom_id]
  have e1 : R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
        (zSub Z (recordZReadXH P words Z o cX)) ≫ (R.e κAA (.letter (some (CompiledLetter.odd o)))).hom =
      cX • ((R.diag (recordGenMapX P words Z.proj) (rqDiagX L words o) ≫
        (R.e κAA (.letter (some (CompiledLetter.odd o)))).hom) ≫
        (projK Z R ▷ R.w (.letter (some (CompiledLetter.odd o))))) := by
    rw [expandReadX_eq]
    exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (cX • ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hT).trans (Category.assoc _ _ _).symm)))
  have e2 := R.pin_diag_tensorPoint (recordGenMapX P words Z.proj) (.gen (.old (.pal (.readX o))))
    (rqSplitDiag L words o) (O.pt (finProdFinEquiv.symm k).1) (centrePairs R z (finProdFinEquiv.symm k).2)
  have e3 := R.pin_diag_tensorPoint (recordGenMapX P words Z.proj) (.adjoint (leftActDiagX L words o))
    (.comp (splitDiag L words o) (.adjoint (crossDiag αA (.letter (some (CompiledLetter.odd o))))))
    (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1) (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)
  refine (congrArg (fun x => pin (DaggerKaroubi.monoidalDagger d) x (productPoints R O z k)) e1).trans
    ((pin_smul _ _ _ _).trans (congrArg (cX • ·) ((pin_comp_fixed _ _ _ _ hP).trans ?_)))
  refine e2.trans (congrArg₂ (· ≫ ·) rfl ?_)
  refine e3.trans ?_
  rw [pin_leftReader, pin_split_cross Z R o _ (hpass _)]

/-- **The controlled projector of an odd strand pinned at the points of the record code letter** is the expanded pin
between the inclusion and the projection of the range of the odd strand. -/
theorem recordZReadX_pinned (o : Bool) (cX : ℂ) (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (k : Fin (D * (m * m))) :
    (recordZReading Z R).pinned (recordZPoints Z R (productPoints R O z) (productPoints_projK Z R O z zr)
        (productPoints_orth R O z zo) (productPoints_sumK Z R O z zs)) (recordZReadXH P words Z o cX) k =
      R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some (CompiledLetter.odd o))) ≫
        (cX • (pin (DaggerKaroubi.monoidalDagger d) (R.G (stateReadX P words o) ≫
            (R.e (.letter none) (.letter (some (CompiledLetter.odd o)))).hom) (O.pt (finProdFinEquiv.symm k).1) ≫
          (DaggerKaroubi.monoidalDagger d).adjoint
            (lmulX Z R o (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1)) ≫
          (DaggerKaroubi.monoidalDagger d).adjoint
            (rmulX Z R o (z (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2)))) ≫
        R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z)
          (.letter (some (CompiledLetter.odd o))) := by
  rw [← pin_expandReadX Z R O z o cX zr hpass k]
  exact R.rangeOpenedPoints_pinned (stateZRealization P words Z) (stateZRealization_expands Z)
    (zSub Z (recordZReadXH P words Z o cX)) (productPoints R O z) (productPoints_projK Z R O z zr)
    (productPoints_orth R O z zo) (productPoints_sumK Z R O z zs) k

end Product

end SymPlGH.Evaluation.Ordinary.Palette
