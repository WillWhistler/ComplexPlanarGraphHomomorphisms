module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineAlphaUnits

/-!
# The closed scalars on the two sides of a field line

See Lemmas 17.9, 17.19 and 17.27.

A closed scalar acting on a field line from the left acts on it from the right as a unique closed scalar
(`lineThetaR`, `lineThetaR_spec`), read off with the dual cup of the line; this transport is a ring homomorphism
preserving the adjoint (`lineThetaR_comp`, `lineThetaR_add`, `lineThetaR_id`, `lineThetaR_adjoint`). On the fibres at
the labels `(a, c)` a closed scalar acting from the right of the target reads as its value at the right label `c`
(`fibreMor_comp_ract`). So the value at `c` of the transport across the line is an evaluation of the closed scalars
(`evRLine`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators

universe u v

section Ract

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- **The action of a closed scalar from the right of an object.** -/
abbrev ract (κ : 𝟙_ Q ⟶ 𝟙_ Q) (X : Q) : X ⟶ X := (ρ_ X).inv ≫ (X ◁ κ) ≫ (ρ_ X).hom

/-- **The action of a closed scalar from the right commutes with every map.** -/
theorem ract_natural (κ : 𝟙_ Q ⟶ 𝟙_ Q) {X Y : Q} (v : X ⟶ Y) : v ≫ ract κ Y = ract κ X ≫ v := by
  simp only [ract, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- Whiskering the right scalar action on `Y` by `X` is the right scalar action on `X ⊗ Y`. -/
theorem whiskerLeft_ract (κ : 𝟙_ Q ⟶ 𝟙_ Q) (X Y : Q) : X ◁ ract κ Y = ract κ (X ⊗ Y) := by
  simp only [ract]
  monoidal

/-- The right scalar action on `X`, whiskered by `Y`, is `X` whiskered by the left scalar action on
    `Y`. -/
theorem ract_whiskerRight_lact (κ : 𝟙_ Q ⟶ 𝟙_ Q) (X Y : Q) : ract κ X ▷ Y = X ◁ lact κ Y := by
  simp only [ract, lact]
  monoidal

/-- The right scalar action is multiplicative. -/
theorem ract_comp (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) (X : Q) : ract (κ ≫ κ') X = ract κ X ≫ ract κ' X := by
  simp only [ract, MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- The left scalar action is multiplicative. -/
theorem lact_comp (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) (X : Q) : lact (κ ≫ κ') X = lact κ X ≫ lact κ' X := by
  simp only [lact, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- The right scalar action is additive. -/
theorem ract_add (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) (X : Q) : ract (κ + κ') X = ract κ X + ract κ' X := by
  simp only [ract, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The left scalar action is additive. -/
theorem lact_add (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) (X : Q) : lact (κ + κ') X = lact κ X + lact κ' X := by
  simp only [lact, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

/-- The right scalar action of the identity is the identity. -/
theorem ract_id (X : Q) : ract (𝟙 _) X = 𝟙 X := by
  simp only [ract, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- The left scalar action of the identity is the identity. -/
theorem lact_id (X : Q) : lact (𝟙 _) X = 𝟙 X := by
  simp only [lact, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab]
  [DecidableEq Lab] (Pl : PointedLabels d Lab) {L' : Type} {F : Alphabet L'} (R' : GeneratedReading d F)

/-- **A closed scalar acting on the target of a map from the right reads on the fibre as its value at the right
label.** -/
theorem fibreMor_comp_ract {X Y : Word L'} (w : R'.w X ⟶ R'.w Y) (κ : 𝟙_ Q ⟶ 𝟙_ Q) (a b : Lab) :
    R'.fibreMor Pl (w ≫ ract κ (R'.w Y)) a b = evL d Pl b κ • R'.fibreMor Pl w a b := by
  have h : (Pl.rowState a).right ((w ≫ ract κ (R'.w Y)) ▷ Pl.obj b) =
      evL d Pl b κ • (Pl.rowState a).right (w ▷ Pl.obj b) := by
    ext x
    obtain ⟨x', rfl⟩ := ((Pl.rowState a).vector _).surjective x
    rw [LinearMap.smul_apply, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector,
      comp_whiskerRight, ract_whiskerRight_lact, show lact κ (Pl.obj b) = evL d Pl b κ • 𝟙 _ from evL_spec d Pl b κ,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul, Linear.comp_smul,
      Category.comp_id, map_smul]
  unfold GeneratedReading.fibreMor
  rw [h, GeneratedReading.basisMat_smul]

end Ract

section Line

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The transport of a closed scalar across a line from left to right**, read off with the dual cup. -/
def lineThetaR (r : Fin L.period) (dd : Bool) (κ : 𝟙_ Q ⟶ 𝟙_ Q) : 𝟙_ Q ⟶ 𝟙_ Q :=
  linePointR (lineDualCupRead R r dd) (d.adjoint (lineDualCupRead R r dd))
    (lact κ (R.w (.letter (some (CompiledLetter.line r dd)))) ≫ (ρ_ _).inv)

/-- **A closed scalar on the left of a line acts as its transport on the right.** -/
theorem lineThetaR_spec (r : Fin L.period) (dd : Bool) (κ : 𝟙_ Q ⟶ 𝟙_ Q) :
    lact κ (R.w (.letter (some (CompiledLetter.line r dd)))) =
      ract (lineThetaR R r dd κ) (R.w (.letter (some (CompiledLetter.line r dd)))) := by
  have hz := congrArg d.adjoint (line_zigzag_read R r dd (lineDualCup r dd) (lineDualCup_read r dd))
  have hs := line_cap_swap_read R r dd (lineDualCup r dd) (lineDualCup_read r dd)
  have ha : ∀ X Y Z : Q, d.adjoint (α_ X Y Z).hom = (α_ X Y Z).inv := fun X Y Z => d.adjoint_associator X Y Z
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, ha, adjoint_leftUnitor_inv',
    d.adjoint_rightUnitor, d.adjoint_adjoint, d.adjoint_id, Category.assoc] at hz
  have h := linePointR_spec (d.adjoint (lineCupRead R r dd)) (lineDualCupRead R r dd)
    (d.adjoint (lineDualCupRead R r dd)) ?_ ?_ (lact κ (R.w (.letter (some (CompiledLetter.line r dd)))) ≫ (ρ_ _).inv)
  · unfold lineThetaR
    calc lact κ (R.w (.letter (some (CompiledLetter.line r dd))))
        = (lact κ (R.w (.letter (some (CompiledLetter.line r dd)))) ≫ (ρ_ _).inv) ≫ (ρ_ _).hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by
          conv_lhs => rw [h]
          rw [Category.assoc]
  · simp only [lineCupRead, lineDualCupRead, d.adjoint_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc] at hz ⊢
    exact hz
  · rw [hs]
    simp only [Iso.hom_inv_id_assoc]

/-- **The action of a closed scalar from the right of a line determines the scalar.** -/
theorem lineRact_inj (r : Fin L.period) (dd : Bool) {κ κ' : 𝟙_ Q ⟶ 𝟙_ Q}
    (h : ract κ (R.w (.letter (some (CompiledLetter.line r dd)))) =
      ract κ' (R.w (.letter (some (CompiledLetter.line r dd))))) : κ = κ' := by
  have e : ∀ κ'' : 𝟙_ Q ⟶ 𝟙_ Q, linePointR (lineDualCupRead R r dd) (d.adjoint (lineDualCupRead R r dd))
      (ract κ'' (R.w (.letter (some (CompiledLetter.line r dd)))) ≫ (ρ_ _).inv) = κ'' := fun κ'' => by
    simp only [ract, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact linePointR_whisker _ _ (lineDualCupRead_adj R r dd) κ''
  rw [← e κ, h, e κ']

/-- The right line scalar map is multiplicative. -/
theorem lineThetaR_comp (r : Fin L.period) (dd : Bool) (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) :
    lineThetaR R r dd (κ ≫ κ') = lineThetaR R r dd κ ≫ lineThetaR R r dd κ' := by
  apply lineRact_inj R r dd
  rw [← lineThetaR_spec, ract_comp, ← lineThetaR_spec, ← lineThetaR_spec, lact_comp]

/-- The right line scalar map is additive. -/
theorem lineThetaR_add (r : Fin L.period) (dd : Bool) (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) :
    lineThetaR R r dd (κ + κ') = lineThetaR R r dd κ + lineThetaR R r dd κ' := by
  apply lineRact_inj R r dd
  rw [← lineThetaR_spec, ract_add, ← lineThetaR_spec, ← lineThetaR_spec, lact_add]

/-- The right line scalar map preserves the identity. -/
theorem lineThetaR_id (r : Fin L.period) (dd : Bool) : lineThetaR R r dd (𝟙 _) = 𝟙 _ := by
  apply lineRact_inj R r dd
  rw [← lineThetaR_spec, ract_id, lact_id]

/-- The right line scalar map preserves zero. -/
theorem lineThetaR_zero (r : Fin L.period) (dd : Bool) : lineThetaR R r dd 0 = 0 := by
  have h := lineThetaR_add R r dd 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- The right line scalar map commutes with adjoints. -/
theorem lineThetaR_adjoint (r : Fin L.period) (dd : Bool) (κ : 𝟙_ Q ⟶ 𝟙_ Q) :
    lineThetaR R r dd (d.adjoint κ) = d.adjoint (lineThetaR R r dd κ) := by
  apply lineRact_inj R r dd
  have hl : ∀ (κ'' : 𝟙_ Q ⟶ 𝟙_ Q) (X : Q), lact (d.adjoint κ'') X = d.adjoint (lact κ'' X) := fun κ'' X => by
    simp only [lact, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_leftUnitor, adjoint_leftUnitor_inv',
      Category.assoc]
  have hr : ∀ (κ'' : 𝟙_ Q ⟶ 𝟙_ Q) (X : Q), ract (d.adjoint κ'') X = d.adjoint (ract κ'' X) := fun κ'' X => by
    simp only [ract, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_rightUnitor, adjoint_rightUnitor_inv',
      Category.assoc]
  rw [← lineThetaR_spec, hl, lineThetaR_spec, hr]

/-- The transport across a line as an additive map. -/
def lineThetaRAdd (r : Fin L.period) (dd : Bool) : (𝟙_ Q ⟶ 𝟙_ Q) →+ (𝟙_ Q ⟶ 𝟙_ Q) where
  toFun := lineThetaR R r dd
  map_zero' := lineThetaR_zero R r dd
  map_add' := lineThetaR_add R r dd

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab)

/-- **The value at a label of the transport of a closed scalar across a line**: an evaluation of the closed
scalars. -/
def evRLine (r : Fin L.period) (dd : Bool) (c : Lab) : (𝟙_ Q ⟶ 𝟙_ Q) →+ ℂ :=
  (evLAdd d Pl c).comp (lineThetaRAdd R r dd)

/-- The right scalar evaluation at a line is multiplicative. -/
theorem evRLine_comp (r : Fin L.period) (dd : Bool) (c : Lab) (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) :
    evRLine R Pl r dd c (κ ≫ κ') = evRLine R Pl r dd c κ * evRLine R Pl r dd c κ' :=
  (congrArg (evL d Pl c) (lineThetaR_comp R r dd κ κ')).trans (evL_comp d Pl c _ _)

/-- The right scalar evaluation at a line sends the identity to `1`. -/
theorem evRLine_id (r : Fin L.period) (dd : Bool) (c : Lab) : evRLine R Pl r dd c (𝟙 _) = 1 :=
  (congrArg (evL d Pl c) (lineThetaR_id R r dd)).trans (evL_id d Pl c)

/-- The right scalar evaluation at a line sends adjoints to conjugates. -/
theorem evRLine_adjoint (r : Fin L.period) (dd : Bool) (c : Lab) (κ : 𝟙_ Q ⟶ 𝟙_ Q) :
    evRLine R Pl r dd c (d.adjoint κ) = star (evRLine R Pl r dd c κ) :=
  (congrArg (evL d Pl c) (lineThetaR_adjoint R r dd κ)).trans (evL_adjoint d Pl c _)

/-- **A right action through the split by a state with a closed scalar is the right action of the scalar before
it.** -/
theorem splitActX_scalar (o : Bool) (κ : 𝟙_ Q ⟶ 𝟙_ Q)
    (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    splitActX P words R o (κ ≫ z) = ract κ _ ≫ splitActX P words R o z := by
  simp only [splitActX, ract, MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]

end Line

end SymPlGH.Evaluation.Ordinary.Palette
