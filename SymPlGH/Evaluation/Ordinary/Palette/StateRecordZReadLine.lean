module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsA

/-!
# The controlled projector of a line at the refined tags

Lemmas 17.19 and 17.27 (the centre
code of the neutral part; the unit of the centre code is available without singling out a point).

A line carries no grade of its own: its reader is the identity of the line beside the point of the record code letter
made of the vacuum of the grade code and the unit of the strand on both centre legs (`vacZDiag`, `rqDiagVac`). The
chart compression of the record palette projects the centre legs onto the range of `Π`. Pinned at a product point
`p_g ⊗ (z_i ⊗ z_j)` the reader is the scalar pairing of the two points (`pin_unitL_tensor`): one at the vacuum grade
and zero elsewhere, times the pairings of the unit with `z_i` and `z_j`. Normalized by the inverse of the squared
pairing and of the squared number of centre points, the components at the opened points of the record code letter are
`[g = g₀] / m²` times the identity (`recordZReadVac_pinned`), and they sum to one (`recordZReadVac_codeComp_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open scoped Matrix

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

/-- **The vacuum of the record code letter**: the vacuum of the grade code and the unit of the strand on both centre
legs. -/
def vacZDiag : Diagram (RecordGenX L.period words) .empty κAA :=
  .comp (.adjoint (.unitL .empty)) (.tensor (.gen (.old .vacuum))
    (.comp (.adjoint (.unitL .empty)) (.tensor (.gen .unitA) (.gen .unitA))))

/-- **The vacuum reader of a letter**: the vacuum of the record code letter beside the identity of the letter. -/
def rqDiagVac (y : CompiledLetter L.period) :
    Diagram (RecordGenX L.period words) (.letter (some y)) (.tensor κAA (.letter (some y))) :=
  .comp (.adjoint (.unitL (.letter (some y)))) (.tensor (vacZDiag L words) (.id (.letter (some y))))

end Diagrams

variable (P words)

/-- **The vacuum reader of a letter** in the record palette at refined tags, normalized by `c`. -/
def recordZReadVac (Z : ZChart P words) (y : CompiledLetter L.period) (c : ℂ) :
    Mat (recordZPalette P words Z).dim (.letter (some y)) (.tensor κ (.letter (some y))) :=
  c • (recordZPalette P words Z).read' (X := .letter (some y)) (Y := .tensor κ (.letter (some y)))
    (.gen (rqDiagVac L words y))

/-- The controlled projector of a line at refined tags is real for the record legs. -/
theorem recordZReadVac_real (Z : ZChart P words) (y : CompiledLetter L.period) (c : ℂ) :
    RReal (F := recordZPalette P words Z) (recordZReadVac P words Z y c) :=
  ⟨c, _, rfl⟩

/-- The vacuum reader of a letter as a generated map of the record palette. -/
def recordZReadVacH (Z : ZChart P words) (y : CompiledLetter L.period) (c : ℂ) :
    (recordZPalette P words Z).homSpan (.letter (some y)) (.tensor κ (.letter (some y))) :=
  ⟨recordZReadVac P words Z y c, (recordZReadVac_real P words Z y c).mem⟩

variable {P words}

/-! ## Readers beside a point -/

section Generic

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
variable {Λ : Type} {F : Alphabet Λ} (R : GeneratedReading d F)
  {Gen : Word Λ → Word Λ → Type} (read : ∀ {X Y : Word Λ}, Gen X Y → F.homSpan X Y)

/-- **A pair of states read through the adjoint left unitor** is their tensor point. -/
theorem e₀_diag_unitL_tensor {X Y : Word Λ} (D₁ : Diagram Gen .empty X) (D₂ : Diagram Gen .empty Y) :
    R.e₀.inv ≫ R.diag read (.comp (.adjoint (.unitL .empty)) (.tensor D₁ D₂)) =
      R.tensorPoint (R.e₀.inv ≫ R.diag read D₁) (R.e₀.inv ≫ R.diag read D₂) := by
  have hl : d.adjoint (λ_ (R.w .empty)).hom = (λ_ (R.w .empty)).inv := d.adjoint_leftUnitor _
  simp only [GeneratedReading.diag, d.adjoint_comp, d.adjoint_whiskerRight, hl, R.e_unitary, R.e₀_unitary,
    Category.assoc, Iso.inv_hom_id_assoc]
  unfold GeneratedReading.tensorPoint OpenedPoints.tensorPt
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← MonoidalCategory.tensorHom_def_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

/-- **A reader made of a state beside the identity, pinned at a point**, is the pairing of the state with the point
acting on the letter. -/
theorem pin_unitL_tensor {X Y : Word Λ} (D : Diagram Gen .empty X) (p : 𝟙_ Q ⟶ R.w X) :
    pin d (R.diag read (.comp (.adjoint (.unitL Y)) (.tensor D (.id Y))) ≫ (R.e X Y).hom) p =
      (λ_ (R.w Y)).inv ≫ (((R.e₀.inv ≫ R.diag read D) ≫ d.adjoint p) ▷ R.w Y) ≫ (λ_ (R.w Y)).hom := by
  have hl : d.adjoint (λ_ (R.w Y)).hom = (λ_ (R.w Y)).inv := d.adjoint_leftUnitor _
  unfold pin
  simp only [GeneratedReading.diag, d.adjoint_comp, d.adjoint_whiskerRight, hl, R.e_unitary, R.e₀_unitary,
    Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_id, comp_whiskerRight]

/-- A scalar acting beside an object through the unitors is that scalar multiple of the identity. -/
theorem leftUnitor_smul_whiskerRight (X : Q) (s : ℂ) :
    (λ_ X).inv ≫ ((s • 𝟙 (𝟙_ Q)) ▷ X) ≫ (λ_ X).hom = s • 𝟙 X := by
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.inv_hom_id]

/-- The pairing of two tensor points with scalar pairings is the product of the scalars. -/
theorem tensorPoint_pair_smul {X Y : Word Λ} {p p' : 𝟙_ Q ⟶ R.w X} {q q' : 𝟙_ Q ⟶ R.w Y} {a b : ℂ}
    (hp : p ≫ d.adjoint p' = a • 𝟙 _) (hq : q ≫ d.adjoint q' = b • 𝟙 _) :
    R.tensorPoint p q ≫ d.adjoint (R.tensorPoint p' q') = (a * b) • 𝟙 _ := by
  rw [GeneratedReading.tensorPoint_comp_adjoint, OpenedPoints.tensorPt_comp_adjoint, hp, hq]
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    smul_smul, Iso.inv_hom_id]
  rw [mul_comm]

end Generic

/-! ## The vacuum reader at the product points -/

section Product

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  (Z : ZChart P words) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words)) {D m : ℕ}
  (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))

/-- **The expanded vacuum reader of a letter** is its diagram followed by the range projection of the record chart on
the code leg. -/
theorem expandReadVac_eq (y : CompiledLetter L.period) (c : ℂ) :
    R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z) (zSub Z (recordZReadVacH P words Z y c)) =
      c • (R.diag (recordGenMapX P words Z.proj) (rqDiagVac L words y) ≫
        R.diag (recordGenMapX P words Z.proj) (.tensor projDiag (.id (.letter (some y))))) := by
  have hm : (stateZRealization P words Z).chartExpand (zSub Z (recordZReadVacH P words Z y c)).1 =
      c • (recordPaletteX P words Z.proj).read' (.comp (.id (.letter (some y)))
        (.comp (rqDiagVac L words y) (.tensor projDiag (.id (.letter (some y)))))) :=
    compress_sandwich_smul (zChartX Z (.tensor κ (.letter (some y)))) (zChartX Z (.letter (some y)))
      ((recordPaletteX P words Z.proj).read' (rqDiagVac L words y)) c _ _ (zRangeDiag_read Z _)
      (zRangeDiag_read Z _)
  have hg := R.G_read' (recordGenMapX P words Z.proj)
    (.comp (.id (.letter (some y))) (.comp (rqDiagVac L words y) (.tensor projDiag (.id (.letter (some y))))))
  have h := ((R.G_congr (f := ⟨_, stateZRealization_expands Z (zSub Z (recordZReadVacH P words Z y c)).2⟩)
    (g := c • (⟨_, subPalette_homSpan_le _ _ _ _ _ ((recordPaletteX P words Z.proj).read_mem
      (.comp (.id (.letter (some y))) (.comp (rqDiagVac L words y) (.tensor projDiag (.id (.letter (some y)))))))⟩ :
      (statePalette P words).homSpan (.letter (some y)) (.tensor κAA (.letter (some y))))) hm).trans
    (R.G_smul _ _)).trans (congrArg (fun t => c • t) hg)
  rw [GeneratedReading.diag_comp, GeneratedReading.diag_id, Category.id_comp, GeneratedReading.diag_comp] at h
  exact h

/-- **The pairing of the vacuum of the record code letter with a product point**: one at the vacuum grade and zero
elsewhere, times the pairings of the unit of the strand with the two centre points. -/
theorem vacZ_pair {t₀ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) {cZ : ℂ}
    (hzu : ∀ i, unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = cZ • 𝟙 _)
    (k : Fin (D * (m * m))) :
    (R.e₀.inv ≫ R.diag (recordGenMapX P words Z.proj) (vacZDiag L words)) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (productPoints R O z k) =
      ((if (finProdFinEquiv.symm k).1 = t₀ then 1 else 0) * (cZ * cZ)) • 𝟙 _ := by
  unfold vacZDiag productPoints centrePairs
  rw [e₀_diag_unitL_tensor, e₀_diag_unitL_tensor]
  refine tensorPoint_pair_smul R ?_ (tensorPoint_pair_smul R (hzu _) (hzu _))
  rw [show R.e₀.inv ≫ R.diag (recordGenMapX P words Z.proj) (.gen (.old .vacuum)) = O.pt t₀ from hvac, O.orth]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

/-- **The expanded vacuum reader pinned at a product point** is the pairing of the vacuum of the record code letter
with the point, times the normalization. -/
theorem pin_expandReadVac (y : CompiledLetter L.period) (c : ℂ) (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    {t₀ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) {cZ : ℂ}
    (hzu : ∀ i, unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = cZ • 𝟙 _)
    (k : Fin (D * (m * m))) :
    pin (DaggerKaroubi.monoidalDagger d)
        (R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
            (zSub Z (recordZReadVacH P words Z y c)) ≫ (R.e κAA (.letter (some y))).hom) (productPoints R O z k) =
      (c * ((if (finProdFinEquiv.symm k).1 = t₀ then 1 else 0) * (cZ * cZ))) • 𝟙 _ := by
  have hP : productPoints R O z k ≫ (DaggerKaroubi.monoidalDagger d).adjoint (projK Z R) = productPoints R O z k :=
    (congrArg (productPoints R O z k ≫ ·)
      (R.readProj_adjoint (stateZRealization P words Z) (Word.letter none))).trans (productPoints_projK Z R O z zr k)
  have hT : R.diag (recordGenMapX P words Z.proj) (.tensor projDiag (.id (.letter (some y)))) ≫
        (R.e κAA (.letter (some y))).hom = (R.e κAA (.letter (some y))).hom ≫ (projK Z R ▷ R.w (.letter (some y))) := by
    rw [projK_eq]
    simp only [GeneratedReading.diag, Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.tensorHom_id]
  have e1 : R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
        (zSub Z (recordZReadVacH P words Z y c)) ≫ (R.e κAA (.letter (some y))).hom =
      c • ((R.diag (recordGenMapX P words Z.proj) (rqDiagVac L words y) ≫ (R.e κAA (.letter (some y))).hom) ≫
        (projK Z R ▷ R.w (.letter (some y)))) := by
    rw [expandReadVac_eq]
    exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (c • ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hT).trans (Category.assoc _ _ _).symm)))
  have e2 : pin (DaggerKaroubi.monoidalDagger d)
        (R.diag (recordGenMapX P words Z.proj) (rqDiagVac L words y) ≫ (R.e κAA (.letter (some y))).hom)
        (productPoints R O z k) =
      ((if (finProdFinEquiv.symm k).1 = t₀ then 1 else 0) * (cZ * cZ)) • 𝟙 _ :=
    (pin_unitL_tensor R (recordGenMapX P words Z.proj) (vacZDiag L words) (productPoints R O z k)).trans
      ((congrArg (fun X => (λ_ _).inv ≫ (X ▷ R.w (.letter (some y))) ≫ (λ_ _).hom)
        (vacZ_pair Z R O z hvac hzu k)).trans (leftUnitor_smul_whiskerRight _ _))
  exact (congrArg (fun x => pin (DaggerKaroubi.monoidalDagger d) x (productPoints R O z k)) e1).trans
    ((pin_smul _ _ _ _).trans ((congrArg (c • ·) ((pin_comp_fixed _ _ _ _ hP).trans e2)).trans (smul_smul _ _ _)))

/-- **The vacuum reader of a letter pinned at the points of the record code letter**, normalized by the inverse of
the squared pairing of the unit with the centre points and of the squared number of centre points: `[g = g₀] / m²`
times the identity. -/
theorem recordZReadVac_pinned (y : CompiledLetter L.period) (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj)
    {t₀ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = cZ • 𝟙 _)
    (k : Fin (D * (m * m))) :
    (recordZReading Z R).pinned (recordZPoints Z R (productPoints R O z) (productPoints_projK Z R O z zr)
        (productPoints_orth R O z zo) (productPoints_sumK Z R O z zs))
        (recordZReadVacH P words Z y (cZ * cZ * ((m : ℂ) * m))⁻¹) k =
      (if (finProdFinEquiv.symm k).1 = t₀ then ((m : ℂ) * m)⁻¹ else 0) • 𝟙 _ := by
  have hs : (cZ * cZ * ((m : ℂ) * m))⁻¹ * ((if (finProdFinEquiv.symm k).1 = t₀ then 1 else 0) * (cZ * cZ)) =
      if (finProdFinEquiv.symm k).1 = t₀ then ((m : ℂ) * m)⁻¹ else 0 := by
    split_ifs
    · rw [one_mul, mul_inv, mul_comm (cZ * cZ)⁻¹, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hcZ hcZ), mul_one]
    · rw [zero_mul, mul_zero]
  refine (R.rangeOpenedPoints_pinned (stateZRealization P words Z) (stateZRealization_expands Z)
    (zSub Z (recordZReadVacH P words Z y (cZ * cZ * ((m : ℂ) * m))⁻¹)) (productPoints R O z)
    (productPoints_projK Z R O z zr) (productPoints_orth R O z zo) (productPoints_sumK Z R O z zs) k).trans ?_
  refine (congrArg (fun X => R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z)
    (.letter (some y)) ≫ X ≫ R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z)
      (.letter (some y))) (pin_expandReadVac Z R O z y _ zr hvac hzu k)).trans ?_
  refine (congrArg (_ ≫ ·) ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg (_ • ·) (Category.id_comp _)))).trans ?_
  refine (Linear.comp_smul _ _ _ _ _ _).trans ?_
  rw [R.rangeIncl_out (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some y)), hs]
  rfl

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- The weights `[g = g₀] / m²` at the product points sum to one. -/
theorem sum_vacWeight (hm : m ≠ 0) (t₀ : Fin D) :
    ∑ k : Fin (D * (m * m)), (if (finProdFinEquiv.symm k).1 = t₀ then ((m : ℂ) * m)⁻¹ else 0) = 1 := by
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun k : Fin (D * (m * m)) => if (finProdFinEquiv.symm k).1 = t₀ then ((m : ℂ) * m)⁻¹ else 0)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_ite_eq' Finset.univ t₀ _]
  simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : ((m : ℂ) * m) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hm)
  push_cast
  exact mul_inv_cancel₀ hm'

/-- **The pins of the vacuum reader resolve the identity.** -/
theorem recordZReadVac_pinned_sum (y : CompiledLetter L.period) (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj)
    {t₀ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = cZ • 𝟙 _) (hm : m ≠ 0) :
    ∑ k, (recordZReading Z R).pinned (recordZPoints Z R (productPoints R O z) (productPoints_projK Z R O z zr)
        (productPoints_orth R O z zo) (productPoints_sumK Z R O z zs))
        (recordZReadVacH P words Z y (cZ * cZ * ((m : ℂ) * m))⁻¹) k = 𝟙 _ := by
  simp only [recordZReadVac_pinned Z R O z y zr zo zs hvac hcZ hzu]
  rw [← Finset.sum_smul, sum_vacWeight hm t₀, one_smul]

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {line neutral evenSort : PLetter L.period → Prop}
  {reader : ∀ W : Word (PLetter L.period), Set (Mat (recordZPalette P words Z).dim W W)}
  (PP : PlainPalette ((recordZReading Z R).regularFibre Pl) line neutral evenSort reader)

/-- **The components of the vacuum reader at the opened points of the record code letter sum to one.** -/
theorem recordZReadVac_codeComp_sum (y : CompiledLetter L.period) (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj)
    {t₀ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum P words) = O.pt t₀) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = cZ • 𝟙 _) (hm : m ≠ 0)
    (a b : Lab) :
    ∑ k, codeCompOf ((recordZReading Z R).openedCodeFibre Pl (recordZPoints Z R (productPoints R O z)
        (productPoints_projK Z R O z zr) (productPoints_orth R O z zo) (productPoints_sumK Z R O z zs)) PP)
        (recordZReadVacH P words Z y (cZ * cZ * ((m : ℂ) * m))⁻¹) a b k = 1 :=
  GeneratedReading.codeCompOf_openedCodeFibre_sum Pl (recordZReading Z R) _ PP _
    (recordZReadVac_pinned_sum Z R O z y zr zo zs hvac hcZ hzu hm) a b

end Product

end SymPlGH.Evaluation.Ordinary.Palette
