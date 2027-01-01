module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutActA
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSplitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutConj
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineForms
public import SymPlGH.Decision.Spaces.Graded.Presented
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutSwapLaws

/-!
# The actions of the strand on the odd letter at the cut and the module laws of the split, the cup and the cap

Section 17 (the left action of the strand on `X` and the right action
through the split), Lemma 17.27 (the matrix of a role `h : S → T` between the whole realized words;
the cap is the counit after the adjoint cup).

At a reading the split is a map of modules and its adjoint an associative right action (`splitRead_tail`,
`splitRead_head`, `splitRead_mid`); the cup of an odd letter contracted with the cap of its dual is the left action
(`leftRead_contract`); the cup and its adjoint are maps of modules (`cupRead_head`, `cupRead_tail`,
`cupAdjRead_head`, `cupAdjRead_tail`) and the adjoint cup and the cap are balanced (`cupRead_mid`, `capRead_mid`, by
the mate of the slide of the whole-pair cup).

At the cut the actions are independent of the record field: on the odd letter the right action is the adjoint split
between the unitors (`actRX`) and the left action is the cup contracted with the cap of the dual (`actLX`); they read
as the actions of the reading in the ranges (`G_actRX`, `G_actLX`). With the product `mulF` on `A` they form `qActL`,
`qActR`, for which the copy, the split, the cup and the cap satisfy their module and balance laws
(`cut_palette_copy_split_cup_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette splitReadX leftReadX mulReadA
  unitReadA cupReadX capReadX pairCupGenR pairOpenR pairCloseR leftActX splitActX)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

section ContractCoherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit after a cup through a left action is the cup followed by the unit action. -/
theorem unit_cupAct {A Y X : C} (η : 𝟙_ C ⟶ A) (Ω' : 𝟙_ C ⟶ Y ⊗ X) (l' : A ⊗ Y ⟶ Y) :
    η ≫ (ρ_ A).inv ≫ (A ◁ Ω') ≫ (α_ _ _ _).inv ≫ (l' ▷ X) =
      Ω' ≫ (((λ_ Y).inv ≫ (η ▷ Y) ≫ l') ▷ X) := by
  calc η ≫ (ρ_ A).inv ≫ (A ◁ Ω') ≫ (α_ _ _ _).inv ≫ (l' ▷ X)
      = (ρ_ _).inv ≫ (𝟙_ C ◁ Ω') ≫ (α_ _ _ _).inv ≫ ((η ▷ Y) ▷ X) ≫ (l' ▷ X) := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
    _ = _ := by simp only [comp_whiskerRight]; monoidal

/-- **The contraction of the cup through a left action with the cap of the unit is the left action**, when the two
cups are a duality, the unit action is a projection sliding through the cup and absorbed by the action. -/
theorem contract_left {A X Y : C} (l : A ⊗ X ⟶ X) (Ω : 𝟙_ C ⟶ X ⊗ Y) (Ω'a : Y ⊗ X ⟶ 𝟙_ C)
    (P : X ⟶ X) (P' : Y ⟶ Y) (cap : Y ⊗ X ⟶ 𝟙_ C) (hcap : cap = (P' ▷ X) ≫ Ω'a)
    (hzig : (Ω ▷ X) ≫ (α_ _ _ _).hom ≫ (X ◁ Ω'a) = (λ_ X).hom ≫ (ρ_ X).inv)
    (hslide : Ω ≫ (X ◁ P') = Ω ≫ (P ▷ Y)) (habs : (A ◁ P) ≫ l = l) :
    (((ρ_ A).inv ≫ (A ◁ Ω) ≫ (α_ _ _ _).inv ≫ (l ▷ Y)) ▷ X) ≫ (α_ _ _ _).hom ≫ (X ◁ cap) ≫ (ρ_ X).hom = l := by
  have e1 : ((l ▷ Y) ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ (P' ▷ X)) =
      (((A ⊗ X) ◁ P') ▷ X) ≫ ((l ▷ Y) ▷ X) ≫ (α_ X Y X).hom := by
    rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      whisker_exchange]
  have e2 : ((A ◁ Ω) ▷ X) ≫ ((α_ A X Y).inv ▷ X) ≫ (((A ⊗ X) ◁ P') ▷ X) ≫ ((l ▷ Y) ▷ X) =
      ((A ◁ Ω) ▷ X) ≫ ((α_ A X Y).inv ▷ X) ≫ ((l ▷ Y) ▷ X) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight,
      ← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hslide,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      habs, comp_whiskerRight, comp_whiskerRight]
  have e3 : ((l ▷ Y) ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ Ω'a) ≫ (ρ_ X).hom =
      (α_ (A ⊗ X) Y X).hom ≫ ((A ⊗ X) ◁ Ω'a) ≫ (ρ_ (A ⊗ X)).hom ≫ l := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  have e4 : (ρ_ A).inv ▷ X ≫ ((A ◁ Ω) ▷ X) ≫ ((α_ A X Y).inv ▷ X) ≫ (α_ (A ⊗ X) Y X).hom ≫
      ((A ⊗ X) ◁ Ω'a) ≫ (ρ_ (A ⊗ X)).hom =
        (A ◁ (λ_ X).inv) ≫ (A ◁ ((Ω ▷ X) ≫ (α_ _ _ _).hom ≫ (X ◁ Ω'a))) ≫ (A ◁ (ρ_ X).hom) := by
    simp only [MonoidalCategory.whiskerLeft_comp]; monoidal
  rw [hcap]
  calc _ = ((ρ_ A).inv ▷ X) ≫ ((A ◁ Ω) ▷ X) ≫ ((α_ A X Y).inv ▷ X) ≫
        (((l ▷ Y) ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ (P' ▷ X))) ≫ (X ◁ Ω'a) ≫ (ρ_ X).hom := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((ρ_ A).inv ▷ X) ≫ (((A ◁ Ω) ▷ X) ≫ ((α_ A X Y).inv ▷ X) ≫ (((A ⊗ X) ◁ P') ▷ X) ≫ ((l ▷ Y) ▷ X)) ≫
        (α_ X Y X).hom ≫ (X ◁ Ω'a) ≫ (ρ_ X).hom := by rw [e1]; simp only [Category.assoc]
    _ = ((ρ_ A).inv ▷ X) ≫ ((A ◁ Ω) ▷ X) ≫ ((α_ A X Y).inv ▷ X) ≫
        (((l ▷ Y) ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ Ω'a) ≫ (ρ_ X).hom) := by rw [e2]; simp only [Category.assoc]
    _ = (((ρ_ A).inv ▷ X) ≫ ((A ◁ Ω) ▷ X) ≫ ((α_ A X Y).inv ▷ X) ≫ (α_ (A ⊗ X) Y X).hom ≫
        ((A ⊗ X) ◁ Ω'a) ≫ (ρ_ (A ⊗ X)).hom) ≫ l := by rw [e3]; simp only [Category.assoc]
    _ = l := by rw [e4, hzig]; simp only [← MonoidalCategory.whiskerLeft_comp]; simp

end ContractCoherence

section StateLaws

variable {q' : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q') (Fin q') K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P' : Palette.PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P' words))

/-- The cup of the strand after the product is the coproduct (the Frobenius law beside the unit). -/
theorem mulRead_cup_coprod :
    (ρ_ _).inv ≫ (R.w (.letter (some CompiledLetter.even)) ◁
        (unitReadA P' words R ≫ d.adjoint (mulReadA P' words R))) ≫ (α_ _ _ _).inv ≫
      (mulReadA P' words R ▷ R.w (.letter (some CompiledLetter.even))) = d.adjoint (mulReadA P' words R) := by
  have hF := Palette.mulReadA_frobenius P' words R
  have hU := Palette.mulReadA_unit P' words R
  calc _ = (ρ_ _).inv ≫ (R.w (.letter (some CompiledLetter.even)) ◁ unitReadA P' words R) ≫
        ((R.w (.letter (some CompiledLetter.even)) ◁ d.adjoint (mulReadA P' words R)) ≫ (α_ _ _ _).inv ≫
          (mulReadA P' words R ▷ R.w (.letter (some CompiledLetter.even)))) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (ρ_ _).inv ≫ ((R.w (.letter (some CompiledLetter.even)) ◁ unitReadA P' words R) ≫
        mulReadA P' words R) ≫ d.adjoint (mulReadA P' words R) := by rw [hF]; simp only [Category.assoc]
    _ = _ := by rw [hU, Iso.inv_hom_id_assoc]

/-- **The split is a map of right modules** at a reading: `(s ⊗ 1) α (1 ⊗ μ) = s* s`. -/
theorem splitRead_tail (o : Bool) :
    (splitReadX P' words R o ▷ R.w (.letter (some CompiledLetter.even))) ≫ (α_ _ _ _).hom ≫
        (R.w (.letter (some (CompiledLetter.odd o))) ◁ mulReadA P' words R) =
      d.adjoint (splitReadX P' words R o) ≫ splitReadX P' words R o := by
  have h := split_frob_right (splitReadX P' words R o) (d.adjoint (splitReadX P' words R o)) (mulReadA P' words R)
    (unitReadA P' words R ≫ d.adjoint (mulReadA P' words R)) (d.adjoint (mulReadA P' words R))
    (Palette.splitReadX_frob P' words R o) (Palette.splitReadX_assoc P' words R o) (mulRead_cup_coprod P' words R)
  have hα : ∀ X Y Z : Q, d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  have h' := congrArg d.adjoint h
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint, hα,
    Category.assoc] at h'
  exact h'.symm

/-- **The adjoint split is an associative right action** at a reading. -/
theorem splitRead_mid (o : Bool) :
    (α_ _ _ _).inv ≫ (d.adjoint (splitReadX P' words R o) ▷ R.w (.letter (some CompiledLetter.even))) ≫
        d.adjoint (splitReadX P' words R o) =
      (R.w (.letter (some (CompiledLetter.odd o))) ◁ mulReadA P' words R) ≫ d.adjoint (splitReadX P' words R o) := by
  rw [Palette.splitReadX_assoc, Iso.inv_hom_id_assoc]

/-- **The split is a map of left modules** at a reading. -/
theorem splitRead_head (o : Bool) :
    (R.w (.letter (some CompiledLetter.even)) ◁ splitReadX P' words R o) ≫ (α_ _ _ _).inv ≫
        (leftReadX P' words R o ▷ R.w (.letter (some CompiledLetter.even))) =
      leftReadX P' words R o ≫ splitReadX P' words R o :=
  split_left_comm _ _ _ _ (Palette.splitReadX_frob P' words R o) (Palette.leftReadX_split P' words R o)

/-- The read projection of an odd strand is self-adjoint. -/
theorem pairProj_adjoint (o : Bool) :
    d.adjoint (pairOpenR P' words R o ≫ pairCloseR P' words R o) =
      pairOpenR P' words R o ≫ pairCloseR P' words R o := by
  rw [Palette.pairCloseR_eq_adjoint, d.adjoint_comp, d.adjoint_adjoint]

/-- **The cap of an odd letter is the whole-pair cup adjoint after the read projection of its first letter.** -/
theorem capRead_proj (o : Bool) :
    capReadX P' words R o = ((pairOpenR P' words R o ≫ pairCloseR P' words R o) ▷ _) ≫
      d.adjoint (pairCupGenR P' words R o (!o)) := by
  have hu := unit_cupAct (unitReadA P' words R) (pairCupGenR P' words R o (!o)) (leftReadX P' words R o)
  rw [← Palette.cupReadX_eq, ← Palette.leftActX_eq, Palette.leftActX_unit] at hu
  rw [Palette.capReadX_eq, ← d.adjoint_comp, hu, d.adjoint_comp, d.adjoint_whiskerRight, pairProj_adjoint]

/-- **The left action absorbs the read projection of its odd strand.** -/
theorem leftRead_proj (o : Bool) :
    (R.w (.letter (some CompiledLetter.even)) ◁ (pairOpenR P' words R o ≫ pairCloseR P' words R o)) ≫
      leftReadX P' words R o = leftReadX P' words R o := by
  rw [← Palette.leftActX_unit, Palette.leftActX_eq, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Palette.leftReadX_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, Palette.mulReadA_unit]
  monoidal

/-- **The contraction of the cup of an odd letter with the cap of its dual is the left action** at a reading. -/
theorem leftRead_contract (o : Bool) :
    ((cupReadX P' words R o) ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫ (α_ _ _ _).hom ≫
        (R.w (.letter (some (CompiledLetter.odd o))) ◁
          (((pairOpenR P' words R (!o) ≫ pairCloseR P' words R (!o)) ▷ _) ≫
            d.adjoint (pairCupGenR P' words R (!o) o))) ≫ (ρ_ _).hom =
      leftReadX P' words R o := by
  rw [Palette.cupReadX_eq]
  refine contract_left (P := pairOpenR P' words R o ≫ pairCloseR P' words R o) _ _ _ _ _ rfl
    (Palette.pairCupGenR_zigL P' words R o (!o)) ?_ (leftRead_proj P' words R o)
  have h := Palette.pairCupGenR_splitActX P' words R o (!o) (Bool.not_not o).symm (unitReadA P' words R)
  rwa [Palette.splitActX_unit, Palette.leftActX_unit] at h

/-- **The whole-pair cup slides the right action through the split on its second leg to the left action on its
first**, as maps from the strand (the identity of maps of the palette behind `pairCupGenR_splitActX`). -/
theorem pairCup_slide (o₁ o₂ : Bool) (ho : o₁ = !o₂) :
    (λ_ _).inv ≫ (pairCupGenR P' words R o₁ o₂ ▷ R.w (.letter (some CompiledLetter.even))) ≫ (α_ _ _ _).hom ≫
        (R.w (.letter (some (CompiledLetter.odd o₁))) ◁ d.adjoint (splitReadX P' words R o₂)) =
      (ρ_ _).inv ≫ (R.w (.letter (some CompiledLetter.even)) ◁ pairCupGenR P' words R o₁ o₂) ≫ (α_ _ _ _).inv ≫
        (leftReadX P' words R o₁ ▷ R.w (.letter (some (CompiledLetter.odd o₂)))) := by
  have hd := Palette.diag_eq_of_read' P' words R (Palette.slide_route P' words o₁ o₂ ho)
  have h1 := Palette.diag_slideSplit P' words R o₁ o₂
  have h2 := Palette.diag_slideLeft P' words R o₁ o₂
  rw [hd] at h1
  rw [Palette.splitReadX, d.adjoint_comp, R.e_unitary, Palette.leftReadX, ← h1, h2]

/-- **The cup of an odd letter is a map of left modules** at a reading. -/
theorem cupRead_head (o : Bool) :
    (R.w (.letter (some CompiledLetter.even)) ◁ cupReadX P' words R o) ≫ (α_ _ _ _).inv ≫
        (leftReadX P' words R o ▷ R.w (.letter (some (CompiledLetter.odd (!o))))) =
      mulReadA P' words R ≫ cupReadX P' words R o := by
  rw [Palette.cupReadX_eq]
  exact cup_left_comm _ _ _ (Palette.leftReadX_assoc P' words R o)

/-- **The cup of an odd letter is a map of right modules** at a reading, through the split of the dual letter. -/
theorem cupRead_tail (o : Bool) :
    (cupReadX P' words R o ▷ R.w (.letter (some CompiledLetter.even))) ≫ (α_ _ _ _).hom ≫
        (R.w (.letter (some (CompiledLetter.odd o))) ◁ d.adjoint (splitReadX P' words R (!o))) =
      mulReadA P' words R ≫ cupReadX P' words R o := by
  rw [Palette.cupReadX_eq, ← pairCup_slide P' words R o (!o) (Bool.not_not o).symm]
  exact cup_right_comm _ _ _ (Palette.splitReadX_assoc P' words R (!o))

/-- **The adjoint left action commutes with the right action through the split** at a reading. -/
theorem leftAdj_split (o : Bool) :
    d.adjoint (splitReadX P' words R o) ≫ d.adjoint (leftReadX P' words R o) =
      (d.adjoint (leftReadX P' words R o) ▷ R.w (.letter (some CompiledLetter.even))) ≫ (α_ _ _ _).hom ≫
        (R.w (.letter (some CompiledLetter.even)) ◁ d.adjoint (splitReadX P' words R o)) :=
  adjLeft_right_comm _ _ _ _ (Palette.leftReadX_frob P' words R o) (Palette.leftReadX_split P' words R o)

/-- **The adjoint cup of an odd letter is balanced on its inputs** at a reading: the right action through the split on
`X` and the left action on its dual. -/
theorem cupRead_mid (o : Bool) :
    (α_ _ _ _).inv ≫ (d.adjoint (splitReadX P' words R o) ▷ R.w (.letter (some (CompiledLetter.odd (!o))))) ≫
        d.adjoint (cupReadX P' words R o) =
      (R.w (.letter (some (CompiledLetter.odd o))) ◁ leftReadX P' words R (!o)) ≫
        d.adjoint (cupReadX P' words R o) := by
  have hα : ∀ X Y Z : Q, d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  have hρ : ∀ X : Q, d.adjoint (ρ_ X).inv = (ρ_ X).hom := fun X => by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have hc : d.adjoint (cupReadX P' words R o) =
      (d.adjoint (leftReadX P' words R o) ▷ _) ≫ (α_ _ _ _).hom ≫
        (_ ◁ d.adjoint (pairCupGenR P' words R o (!o))) ≫ (ρ_ _).hom := by
    rw [Palette.cupReadX_eq]
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hα, hρ, Category.assoc]
  rw [hc]
  exact cupAdj_mid _ _ _ _ (leftAdj_split P' words R o)
    (mate_middle (pairCupGenR P' words R (!o) o) (d.adjoint (pairCupGenR P' words R o (!o)))
      (Palette.pairCupGenR_zigR P' words R (!o) o) (Palette.pairCupGenR_zigL P' words R (!o) o) _ _
      (pairCup_slide P' words R (!o) o rfl))

/-- **The cap of an odd letter is balanced on its inputs** at a reading. -/
theorem capRead_mid (o : Bool) :
    (α_ _ _ _).inv ≫ (d.adjoint (splitReadX P' words R o) ▷ R.w (.letter (some (CompiledLetter.odd (!o))))) ≫
        capReadX P' words R o =
      (R.w (.letter (some (CompiledLetter.odd o))) ◁ leftReadX P' words R (!o)) ≫ capReadX P' words R o := by
  rw [Palette.capReadX_eq, reassoc_of% (cupRead_mid P' words R o)]

/-- The cup of the strand before the product is the coproduct (the mirrored Frobenius law beside the unit). -/
theorem mulRead_cup_coprodL :
    (λ_ _).inv ≫ ((unitReadA P' words R ≫ d.adjoint (mulReadA P' words R)) ▷
        R.w (.letter (some CompiledLetter.even))) ≫ (α_ _ _ _).hom ≫
      (R.w (.letter (some CompiledLetter.even)) ◁ mulReadA P' words R) = d.adjoint (mulReadA P' words R) := by
  have hF := Palette.mulReadA_frobenius' P' words R
  have hU := Palette.unitReadA_mul P' words R
  calc _ = (λ_ _).inv ≫ (unitReadA P' words R ▷ R.w (.letter (some CompiledLetter.even))) ≫
        ((d.adjoint (mulReadA P' words R) ▷ R.w (.letter (some CompiledLetter.even))) ≫ (α_ _ _ _).hom ≫
          (R.w (.letter (some CompiledLetter.even)) ◁ mulReadA P' words R)) := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = (λ_ _).inv ≫ ((unitReadA P' words R ▷ R.w (.letter (some CompiledLetter.even))) ≫
        mulReadA P' words R) ≫ d.adjoint (mulReadA P' words R) := by rw [hF]; simp only [Category.assoc]
    _ = _ := by rw [hU, Iso.inv_hom_id_assoc]

/-- **The adjoint cup of an odd letter is a map of left modules** at a reading. -/
theorem cupAdjRead_head (o : Bool) :
    (α_ _ _ _).inv ≫ (leftReadX P' words R o ▷ R.w (.letter (some (CompiledLetter.odd (!o))))) ≫
        d.adjoint (cupReadX P' words R o) =
      (R.w (.letter (some CompiledLetter.even)) ◁ d.adjoint (cupReadX P' words R o)) ≫ mulReadA P' words R := by
  have h := cup_adjLeft _ _ _ _ _ _ (Palette.leftReadX_frob P' words R o) (mulRead_cup_coprodL P' words R)
    (cupRead_head P' words R o)
  have hα : ∀ X Y Z : Q, d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  have h' := congrArg d.adjoint h
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
    d.adjoint_associator, Category.assoc] at h'
  exact h'

/-- **The adjoint cup of an odd letter is a map of right modules** at a reading, through the split of the dual. -/
theorem cupAdjRead_tail (o : Bool) :
    (α_ _ _ _).hom ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ d.adjoint (splitReadX P' words R (!o))) ≫
        d.adjoint (cupReadX P' words R o) =
      (d.adjoint (cupReadX P' words R o) ▷ R.w (.letter (some CompiledLetter.even))) ≫ mulReadA P' words R := by
  have h := cup_adjRight _ _ _ _ _ _ (Palette.splitReadX_frob P' words R (!o)) (mulRead_cup_coprod P' words R)
    (cupRead_tail P' words R o)
  have hα : ∀ X Y Z : Q, d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  have h' := congrArg d.adjoint h
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint, hα,
    Category.assoc] at h'
  exact h'

end StateLaws

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)

open scoped Notation.PD_PW

/-- The parity of the split. -/
theorem split_parity (o : Bool) : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀
    (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ (.split o))) := by
  rw [cutRole_qIdx]; trivial

/-- **The right action of the strand on the odd letter at the cut**: the adjoint of the split between the right
unitors of its words. -/
def actRX (o : Bool) :
    (cutPalB pd).homSpan (.tensor (.letter (cutL (.odd o))) (.letter (cutL .even))) (.letter (cutL (.odd o))) :=
  adj12 cutLt _ _ (compiledLetterIdx Lf.period (.odd o)) (compiledLetterIdx Lf.period (.odd o))
    (compiledLetterIdx Lf.period .even) (qIdx_input (.split o)) (qIdx_output (.split o))
    (qCoupon pd (.split o) (split_parity o))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- The presented split is its expanded generator (scale `1`). -/
theorem presRole_split_one (o : Bool) (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : RoleParity k) (e : k = .split o) :
    (Palette.presRoleMat (PD) (PW) P.field k).submatrix ⇑(Palette.wordTransport (PD) (PW) (k.output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) k.input).symm =
      (1 : ℂ) • Palette.expandGen (PD) (PW) (Palette.PalGen.role k hk) := by
  subst e
  exact Palette.presRole_split (PD) (PW) P.field o hk

/-- The inclusion of the range of a compiled letter followed by the projection is the identity. -/
theorem cutIncl_out (c : CompiledLetter Lf.period) : cutIncl pd Rd c ≫ cutOut pd Rd c = 𝟙 _ :=
  GeneratedReading.rangeIncl_out (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z) Rd _

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- **The split at the cut reads as the split of the odd strand** in the ranges of its letters (scale `1`). -/
theorem cutReadingB_G_split_one (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o)))) :
    (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.split o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigIn_split T R o)).hom ≫
        conjAt12 pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (splitReadX _ _ Rd o) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigOut_split T R o)).inv :=
  (cutReadingB_G_gRZ_of pd Rd T R _ h 1 (presRole_split_one o _ h (physRoles_roleOf_coupon T R (.split o)))).trans
    ((congrArg ((1 : ℂ) • ·) (cutSplit_form_list pd Rd T R o _ _ (cutSigIn_split T R o) (cutSigOut_split T R o) _
      (physRoles_roleOf_coupon T R (.split o)) h _ _)).trans (one_smul _ _))

include T R in
/-- **The right action of the strand on the odd letter at the cut reads as the adjoint split in the ranges.** -/
theorem G_actRX (o : Bool) :
    (cutReadingB pd Rd).G (actRX pd o) = ((cutReadingB pd Rd).e _ _).hom ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) _ _
        (cutL_eq .even) (splitReadX _ _ Rd o)) :=
  G_adj12 (cutReadingB pd Rd) cutLt _ _ _ _ _ _ _ (qCoupon pd (.split o) (split_parity o)) _
    ((congrArg (cutReadingB pd Rd).G (Subtype.ext (cutCoupon_val pd T R (.split o) (split_parity o)).symm)).trans
      (cutReadingB_G_split_one pd Rd T R o (split_parity o)))

/-- The adjoint of a map from one letter to two read in the ranges is its adjoint read in the ranges. -/
theorem adjoint_conj12 (c₀ c₁ c₂ : CompiledLetter Lf.period)
    (g : Rd.w (.letter (some c₀)) ⟶ Rd.w (.letter (some c₁)) ⊗ Rd.w (.letter (some c₂))) :
    (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd c₀ _ rfl c₁ _ rfl c₂ _ rfl g) =
      (cutIncl pd Rd c₁ ⊗ₘ cutIncl pd Rd c₂) ≫ (DaggerKaroubi.monoidalDagger d).adjoint g ≫ cutOut pd Rd c₀ := by
  change (DaggerKaroubi.monoidalDagger d).adjoint (cutIncl pd Rd c₀ ≫ g ≫
    (cutOut pd Rd c₁ ⊗ₘ cutOut pd Rd c₂)) = _
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, adjoint_cutOut, adjoint_cutOut, adjoint_cutIncl,
    Category.assoc]

/-- **The split at the cut is a map of right modules**, at letters equal to `X` and `A`. -/
theorem cut_split_tail_at (o : Bool) (cX : CompiledLetter Lf.period) (hX : cX = .odd o)
    (cA : CompiledLetter Lf.period) (hA : cA = .even) :
    (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o) ▷ _) ≫ (α_ _ _ _).hom ≫
        (_ ◁ mulCutAt pd Rd cA hA) =
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) ≫
        conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o) := by
  subst hX hA
  rw [adjoint_conj12]
  exact conj_tail12 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutOut pd Rd (.odd o)) (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutOut_incl' _)
    (cutIncl_out pd Rd .even) (cutOut_incl' _) (cutOut_incl' _) _ _ _ (splitRead_tail _ _ Rd o)

/-- **The adjoint split at the cut is an associative right action**, at letters equal to `X` and `A`. -/
theorem cut_split_mid_at (o : Bool) (cX : CompiledLetter Lf.period) (hX : cX = .odd o)
    (cA : CompiledLetter Lf.period) (hA : cA = .even) :
    (α_ _ _ _).inv ≫ ((DaggerKaroubi.monoidalDagger d).adjoint
        (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) ▷ _) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) =
      (_ ◁ mulCutAt pd Rd cA hA) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) := by
  subst hX hA
  rw [adjoint_conj12]
  exact conj_mid12 (cutIncl pd Rd .even) (cutOut pd Rd (.odd o)) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd .even) _ _ _
    (splitRead_mid _ _ Rd o)

section SplitLaws

variable (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))

include Rd in
/-- **The split at the cut is a map of right modules and its adjoint is balanced on its outputs** Lemma 17.7,
when the actions of the strand on `A` are its product and its right action on the odd letter is `actRX`. -/
theorem cut_split_laws (hLA : actL (cutL .even) = mulF pd) (hRA : actR (cutL .even) = mulF pd)
    (hRX : ∀ o, actR (cutL (.odd o)) = actRX pd o) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o)))) :
    QTailNat T actR R (.split o) h ∧ QMidNatAdj T actL actR R (.split o) h := by
  have hGA : (cutReadingB pd Rd).G (actR (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hRA]; exact G_mulF pd Rd T R
  have hGLA : (cutReadingB pd Rd).G (actL (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hLA]; exact G_mulF pd Rd T R
  have hGX : (cutReadingB pd Rd).G (actR (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) _ _
        (cutL_eq .even) (splitReadX _ _ Rd o)) := by
    rw [hRX]; exact G_actRX pd Rd T R o
  refine ⟨?_, ?_⟩
  · exact tail_nat12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (cutSigIn_split T R o)
      (cutSigOut_split T R o) (cutCoupon (pd := pd) T R (.split o) h) (fun y => actR (someL (physLetterT T R) y))
      _ (mulCut pd Rd) _ hGX hGA (cutReadingB_G_split_one pd Rd T R o h)
      (cut_split_tail_at pd Rd o _ (cutL_eq (.odd o)) _ (cutL_eq .even))
  · exact mid_nat_adj12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (cutSigIn_split T R o)
      (cutSigOut_split T R o) (cutCoupon (pd := pd) T R (.split o) h) (fun y => actL (someL (physLetterT T R) y))
      (fun y => actR (someL (physLetterT T R) y)) _ (mulCut pd Rd) _ hGX hGLA
      (cutReadingB_G_split_one pd Rd T R o h) (cut_split_mid_at pd Rd o _ (cutL_eq (.odd o)) _ (cutL_eq .even))

end SplitLaws

section LeftAct

/-- The presented cup is its expanded generator (scale `1`). -/
alias presRole_cup_one := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.presRole_cup_of

/-- The presented cap is its expanded generator (scale `1`). -/
theorem presRole_cap_one (o : Bool) (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : RoleParity k) (e : k = .cap o) :
    (Palette.presRoleMat (PD) (PW) P.field k).submatrix ⇑(Palette.wordTransport (PD) (PW) (k.output (PW))).symm
        ⇑(Palette.wordTransport (PD) (PW) k.input).symm =
      (1 : ℂ) • Palette.expandGen (PD) (PW) (Palette.PalGen.role k hk) := by
  subst e
  exact Palette.presRole_cap (PD) (PW) P.field o hk

/-- **The cup at the cut reads as the cup of the odd letter** in the ranges of its letters (scale `1`). -/
theorem cutReadingB_G_cup_one (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o)))) :
    (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cup o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigIn_cup T R o)).hom ≫
        conjAt12 pd Rd (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.odd (!o)))) _ (cutL_eq (.odd (!o))) (cupReadX _ _ Rd o) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigOut_cup T R o)).inv :=
  (cutReadingB_G_gRZ_of pd Rd T R _ h 1 (presRole_cup_one o _ h (physRoles_roleOf_coupon T R (.cup o)))).trans
    ((congrArg ((1 : ℂ) • ·) (cutCup_form_list pd Rd T R o _ _ (cutSigIn_cup T R o) (cutSigOut_cup T R o) _
      (physRoles_roleOf_coupon T R (.cup o)) h _ _)).trans (one_smul _ _))

/-- **The cap at the cut reads as the cap of the odd letter** in the ranges of its letters (scale `1`). -/
theorem cutReadingB_G_cap_one (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap o)))) :
    (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cap o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigIn_cap T R o)).hom ≫
        conjAt20 pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.odd (!o)))) _ (cutL_eq (.odd (!o))) (capReadX _ _ Rd o) ≫
        (wordZero (cutReadingB pd Rd) (someL (physLetterT T R)) _ (cutSigOut_cap T R o)).inv :=
  (cutReadingB_G_gRZ_of pd Rd T R _ h 1 (presRole_cap_one o _ h (physRoles_roleOf_coupon T R (.cap o)))).trans
    ((congrArg ((1 : ℂ) • ·) (cutCap_form_list pd Rd T R o _ _ (cutSigIn_cap T R o) (cutSigOut_cap T R o) _
      (physRoles_roleOf_coupon T R (.cap o)) h _ _)).trans (one_smul _ _))

/-- **The contraction of the cup with the cap of the dual at the cut is the left action**, at letters equal to `A`
and `X`. -/
theorem cut_contract_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o))
    (hX' : cX = .odd (!(!o))) :
    (conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o) ▷ _) ≫ (α_ _ _ _).hom ≫
        (_ ◁ conjAt20 pd Rd cY _ hY cX _ hX' (capReadX _ _ Rd (!o))) ≫ (ρ_ _).hom =
      conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) := by
  subst hA hX hY
  cases o
  · change ((cutIncl pd Rd .even ≫ cupReadX _ _ Rd false ≫
        (cutOut pd Rd (.odd false) ⊗ₘ cutOut pd Rd (.odd true))) ▷ _) ≫ (α_ _ _ _).hom ≫
        (_ ◁ ((cutIncl pd Rd (.odd true) ⊗ₘ cutIncl pd Rd (.odd false)) ≫ capReadX _ _ Rd true)) ≫ (ρ_ _).hom =
      (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd (.odd false)) ≫ leftReadX _ _ Rd false ≫ cutOut pd Rd (.odd false)
    have h : (cupReadX _ _ Rd false ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ capReadX _ _ Rd true) ≫ (ρ_ _).hom =
        leftReadX _ _ Rd false := by
      rw [capRead_proj]
      exact leftRead_contract _ _ Rd false
    refine (conj_contract _ _ _ _ _ (cutOut_incl' _) (cutIncl_out pd Rd _) (cutOut_incl' _) _ _).trans ?_
    exact congrArg (fun f => (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd (.odd false)) ≫ f ≫ cutOut pd Rd (.odd false)) h
  · change ((cutIncl pd Rd .even ≫ cupReadX _ _ Rd true ≫
        (cutOut pd Rd (.odd true) ⊗ₘ cutOut pd Rd (.odd false))) ▷ _) ≫ (α_ _ _ _).hom ≫
        (_ ◁ ((cutIncl pd Rd (.odd false) ⊗ₘ cutIncl pd Rd (.odd true)) ≫ capReadX _ _ Rd false)) ≫ (ρ_ _).hom =
      (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd (.odd true)) ≫ leftReadX _ _ Rd true ≫ cutOut pd Rd (.odd true)
    have h : (cupReadX _ _ Rd true ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ capReadX _ _ Rd false) ≫ (ρ_ _).hom =
        leftReadX _ _ Rd true := by
      rw [capRead_proj]
      exact leftRead_contract _ _ Rd true
    refine (conj_contract _ _ _ _ _ (cutOut_incl' _) (cutIncl_out pd Rd _) (cutOut_incl' _) _ _).trans ?_
    exact congrArg (fun f => (cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd (.odd true)) ≫ f ≫ cutOut pd Rd (.odd true)) h

/-- The parity of the cup. -/
theorem cup_parity (o : Bool) : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀
    (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ (.cup o))) := by
  rw [cutRole_qIdx]; trivial

/-- The parity of the cap. -/
theorem cap_parity (o : Bool) : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀
    (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ (.cap o))) := by
  rw [cutRole_qIdx]; trivial

/-- **The left action of the strand on the odd letter at the cut** (Lemma 17.27): the cup of the odd letter contracted
with the cap of its dual. -/
def actLX : ∀ o : Bool,
    (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) (.letter (cutL (.odd o)))) (.letter (cutL (.odd o)))
  | true => contract12 cutLt _ _ _ _ (compiledLetterIdx Lf.period .even) (compiledLetterIdx Lf.period (.odd true))
      (compiledLetterIdx Lf.period (.odd false)) (qIdx_input (.cup true)) (qIdx_output (.cup true))
      (qIdx_input (.cap false)) (qIdx_output (.cap false)) (qCoupon pd (.cup true) (cup_parity true))
      (qCoupon pd (.cap false) (cap_parity false))
  | false => contract12 cutLt _ _ _ _ (compiledLetterIdx Lf.period .even) (compiledLetterIdx Lf.period (.odd false))
      (compiledLetterIdx Lf.period (.odd true)) (qIdx_input (.cup false)) (qIdx_output (.cup false))
      (qIdx_input (.cap true)) (qIdx_output (.cap true)) (qCoupon pd (.cup false) (cup_parity false))
      (qCoupon pd (.cap true) (cap_parity true))

include T R in
/-- **The left action of the strand on the odd letter at the cut reads as the left action in the ranges.** -/
theorem G_actLX (o : Bool) :
    (cutReadingB pd Rd).G (actLX pd o) = ((cutReadingB pd Rd).e _ _).hom ≫
      conjAt21 pd Rd _ _ (cutL_eq .even) _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) (leftReadX _ _ Rd o) := by
  cases o
  · refine (G_contract12 (cutReadingB pd Rd) cutLt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((congrArg (cutReadingB pd Rd).G (Subtype.ext (cutCoupon_val pd T R (.cup false) (cup_parity false)).symm)).trans
        (cutReadingB_G_cup_one pd Rd T R false (cup_parity false)))
      ((congrArg (cutReadingB pd Rd).G (Subtype.ext (cutCoupon_val pd T R (.cap true) (cap_parity true)).symm)).trans
        (cutReadingB_G_cap_one pd Rd T R true (cap_parity true)))).trans ?_
    exact congrArg (_ ≫ ·) (cut_contract_at pd Rd false _ (cutL_eq .even) _ (cutL_eq (.odd false)) _
      (cutL_eq (.odd true)) (cutL_eq (.odd false)))
  · refine (G_contract12 (cutReadingB pd Rd) cutLt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((congrArg (cutReadingB pd Rd).G (Subtype.ext (cutCoupon_val pd T R (.cup true) (cup_parity true)).symm)).trans
        (cutReadingB_G_cup_one pd Rd T R true (cup_parity true)))
      ((congrArg (cutReadingB pd Rd).G (Subtype.ext (cutCoupon_val pd T R (.cap false) (cap_parity false)).symm)).trans
        (cutReadingB_G_cap_one pd Rd T R false (cap_parity false)))).trans ?_
    exact congrArg (_ ≫ ·) (cut_contract_at pd Rd true _ (cutL_eq .even) _ (cutL_eq (.odd true)) _
      (cutL_eq (.odd false)) (cutL_eq (.odd true)))

/-- **The split at the cut is a map of left modules**, at letters equal to `X` and `A`. -/
theorem cut_split_head_at (o : Bool) (cX : CompiledLetter Lf.period) (hX : cX = .odd o)
    (cA : CompiledLetter Lf.period) (hA : cA = .even) :
    (_ ◁ conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) ≫ (α_ _ _ _).inv ≫
        (conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) ▷ _) =
      conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) ≫
        conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o) := by
  subst hX hA
  exact conj_head12 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o)) (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutOut_incl' _)
    (cutIncl_out pd Rd _) (cutOut_incl' _) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _) _ _ _
    (splitRead_head _ _ Rd o)

variable (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))

include Rd in
/-- **The split at the cut is a map of left modules** Lemma 17.7, when the left action of the strand on the odd
letter is `actLX`. -/
theorem cut_split_head (hLX : ∀ o, actL (cutL (.odd o)) = actLX pd o) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o)))) : QHeadNat T actL R (.split o) h := by
  have hG : (cutReadingB pd Rd).G (actL (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
      conjAt21 pd Rd _ _ (cutL_eq .even) _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) (leftReadX _ _ Rd o) := by
    rw [hLX]; exact G_actLX pd Rd T R o
  exact head_nat12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (cutSigIn_split T R o)
    (cutSigOut_split T R o) (cutCoupon (pd := pd) T R (.split o) h) (fun y => actL (someL (physLetterT T R) y))
    _ _ _ hG hG (cutReadingB_G_split_one pd Rd T R o h)
    (cut_split_head_at pd Rd o _ (cutL_eq (.odd o)) _ (cutL_eq .even))

/-- **The cup at the cut is a map of left modules**, at letters equal to `A`, `X` and its dual. -/
theorem cut_cup_head_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) :
    (_ ◁ conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o)) ≫ (α_ _ _ _).inv ≫
        (conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) ▷ _) =
      mulCutAt pd Rd cA hA ≫ conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o) := by
  subst hA hX hY
  exact conj_head12 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd .even) (cutOut pd Rd .even)
    (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o)) (cutIncl pd Rd (.odd (!o))) (cutOut pd Rd (.odd (!o)))
    (cutOut_incl' _) (cutIncl_out pd Rd _) (cutOut_incl' _) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _)
    _ _ _ (cupRead_head _ _ Rd o)

/-- **The cup at the cut is a map of right modules**, at letters equal to `A`, `X` and its dual. -/
theorem cut_cup_tail_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) :
    (conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o) ▷ _) ≫ (α_ _ _ _).hom ≫
        (_ ◁ (DaggerKaroubi.monoidalDagger d).adjoint
          (conjAt12 pd Rd cY _ hY cY _ hY cA _ hA (splitReadX _ _ Rd (!o)))) =
      mulCutAt pd Rd cA hA ≫ conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o) := by
  subst hA hX hY
  rw [adjoint_conj12]
  exact conj_tail12 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd .even) (cutOut pd Rd .even)
    (cutOut pd Rd (.odd o)) (cutIncl pd Rd (.odd (!o))) (cutOut pd Rd (.odd (!o))) (cutOut_incl' _)
    (cutIncl_out pd Rd .even) (cutOut_incl' _) (cutOut_incl' _) _ _ _ (cupRead_tail _ _ Rd o)

variable (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))

include Rd in
/-- **The cup at the cut is a map of left and right modules** (Lemmas 17.27 and 17.7), for the actions of the strand
`mulF`, `actLX`, `actRX`. -/
theorem cut_cup_laws (hLA : actL (cutL .even) = mulF pd) (hRA : actR (cutL .even) = mulF pd)
    (hLX : ∀ o, actL (cutL (.odd o)) = actLX pd o) (hRX : ∀ o, actR (cutL (.odd o)) = actRX pd o) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o)))) :
    QHeadNat T actL R (.cup o) h ∧ QTailNat T actR R (.cup o) h := by
  have hGLA : (cutReadingB pd Rd).G (actL (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hLA]; exact G_mulF pd Rd T R
  have hGRA : (cutReadingB pd Rd).G (actR (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hRA]; exact G_mulF pd Rd T R
  have hGLX : (cutReadingB pd Rd).G (actL (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
      conjAt21 pd Rd _ _ (cutL_eq .even) _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) (leftReadX _ _ Rd o) := by
    rw [hLX]; exact G_actLX pd Rd T R o
  have hGRX : (cutReadingB pd Rd).G (actR (cutL (.odd (!o)))) = ((cutReadingB pd Rd).e _ _).hom ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd _ _ (cutL_eq (.odd (!o))) _ _ (cutL_eq (.odd (!o)))
        _ _ (cutL_eq .even) (splitReadX _ _ Rd (!o))) := by
    rw [hRX]; exact G_actRX pd Rd T R (!o)
  refine ⟨?_, ?_⟩
  · exact head_nat12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (cutSigIn_cup T R o)
      (cutSigOut_cup T R o) (cutCoupon (pd := pd) T R (.cup o) h) (fun y => actL (someL (physLetterT T R) y))
      _ _ _ hGLA hGLX (cutReadingB_G_cup_one pd Rd T R o h)
      (cut_cup_head_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))))
  · exact tail_nat12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (cutSigIn_cup T R o)
      (cutSigOut_cup T R o) (cutCoupon (pd := pd) T R (.cup o) h) (fun y => actR (someL (physLetterT T R) y))
      _ _ _ hGRA hGRX (cutReadingB_G_cup_one pd Rd T R o h)
      (cut_cup_tail_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))))

/-- **The adjoint cup at the cut is balanced on its inputs**, at letters equal to `A`, `X` and its dual. -/
theorem cut_cup_mid_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) :
    (α_ _ _ _).inv ≫ ((DaggerKaroubi.monoidalDagger d).adjoint
        (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) ▷ _) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o)) =
      (_ ◁ conjAt21 pd Rd cA _ hA cY _ hY cY _ hY (leftReadX _ _ Rd (!o))) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o)) := by
  subst hA hX hY
  rw [adjoint_conj12, adjoint_conj12]
  exact conj_mid12 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutIncl pd Rd (.odd (!o))) (cutOut pd Rd (.odd (!o))) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _)
    _ _ _ (cupRead_mid _ _ Rd o)

include Rd in
/-- **The adjoint cup at the cut is balanced on its outputs** (Section 17), for the actions `actLX`, `actRX`. -/
theorem cut_cup_mid (hLX : ∀ o, actL (cutL (.odd o)) = actLX pd o) (hRX : ∀ o, actR (cutL (.odd o)) = actRX pd o)
    (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o)))) :
    QMidNatAdj T actL actR R (.cup o) h := by
  have hGLY : (cutReadingB pd Rd).G (actL (cutL (.odd (!o)))) = ((cutReadingB pd Rd).e _ _).hom ≫
      conjAt21 pd Rd _ _ (cutL_eq .even) _ _ (cutL_eq (.odd (!o))) _ _ (cutL_eq (.odd (!o)))
        (leftReadX _ _ Rd (!o)) := by
    rw [hLX]; exact G_actLX pd Rd T R (!o)
  have hGRX : (cutReadingB pd Rd).G (actR (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o))
        _ _ (cutL_eq .even) (splitReadX _ _ Rd o)) := by
    rw [hRX]; exact G_actRX pd Rd T R o
  exact mid_nat_adj12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ (cutSigIn_cup T R o)
    (cutSigOut_cup T R o) (cutCoupon (pd := pd) T R (.cup o) h) (fun y => actL (someL (physLetterT T R) y))
    (fun y => actR (someL (physLetterT T R) y)) _ _ _ hGRX hGLY (cutReadingB_G_cup_one pd Rd T R o h)
    (cut_cup_mid_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))))

/-- **The cap at the cut is balanced on its inputs**, at letters equal to `X`, its dual and `A`. -/
theorem cut_cap_mid_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) :
    (α_ _ _ _).inv ≫ ((DaggerKaroubi.monoidalDagger d).adjoint
        (conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o)) ▷ _) ≫
        conjAt20 pd Rd cX _ hX cY _ hY (capReadX _ _ Rd o) =
      (_ ◁ conjAt21 pd Rd cA _ hA cY _ hY cY _ hY (leftReadX _ _ Rd (!o))) ≫
        conjAt20 pd Rd cX _ hX cY _ hY (capReadX _ _ Rd o) := by
  subst hA hX hY
  rw [adjoint_conj12]
  have h := conj_mid12 (cutIncl pd Rd .even) (𝟙 (𝟙_ _)) (cutIncl pd Rd (.odd o)) (cutOut pd Rd (.odd o))
    (cutIncl pd Rd (.odd (!o))) (cutOut pd Rd (.odd (!o))) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _)
    _ _ _ (capRead_mid _ _ Rd o)
  simp only [Category.comp_id] at h
  exact h

/-- **The cap at the cut is the counit after the adjoint cup**, at letters equal to `X`, its dual and `A`. -/
theorem cut_cap_factor_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) :
    conjAt20 pd Rd cX _ hX cY _ hY (capReadX _ _ Rd o) =
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o)) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (unitCutAt pd Rd cA hA) := by
  subst hA hX hY
  rw [adjoint_conj12]
  change (cutIncl pd Rd (.odd o) ⊗ₘ cutIncl pd Rd (.odd (!o))) ≫ capReadX _ _ Rd o = _ ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (unitReadA _ _ Rd ≫ cutOut pd Rd .even)
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_cutOut, Palette.capReadX_eq]
  simp only [Category.assoc, reassoc_of% (cutOut_incl' (pd := pd) (Rd := Rd) CompiledLetter.even)]

/-- **The adjoint cup at the cut is a map of left modules**, at letters equal to `A`, `X` and its dual. -/
theorem cut_cupAdj_head_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) :
    (α_ _ _ _).inv ≫ (conjAt21 pd Rd cA _ hA cX _ hX cX _ hX (leftReadX _ _ Rd o) ▷ _) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o)) =
      (_ ◁ (DaggerKaroubi.monoidalDagger d).adjoint
          (conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o))) ≫ mulCutAt pd Rd cA hA := by
  subst hA hX hY
  rw [adjoint_conj12]
  exact conj_head21 (cutIncl pd Rd .even) (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd (.odd o))
    (cutOut pd Rd (.odd o)) (cutIncl pd Rd (.odd (!o))) (cutOut pd Rd (.odd (!o))) (cutOut_incl' _)
    (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _) _ _ _ (cupAdjRead_head _ _ Rd o)

/-- **The adjoint cup at the cut is a map of right modules**, at letters equal to `A`, `X` and its dual. -/
theorem cut_cupAdj_tail_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) :
    (α_ _ _ _).hom ≫ (_ ◁ (DaggerKaroubi.monoidalDagger d).adjoint
          (conjAt12 pd Rd cY _ hY cY _ hY cA _ hA (splitReadX _ _ Rd (!o)))) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o)) =
      ((DaggerKaroubi.monoidalDagger d).adjoint
          (conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (cupReadX _ _ Rd o)) ▷ _) ≫ mulCutAt pd Rd cA hA := by
  subst hA hX hY
  rw [adjoint_conj12, adjoint_conj12]
  exact conj_tail21 (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd .even) (cutOut pd Rd .even)
    (cutIncl pd Rd (.odd o)) (cutIncl pd Rd (.odd (!o))) (cutOut pd Rd (.odd (!o))) (cutOut_incl' _)
    (cutIncl_out pd Rd _) (cutOut_incl' _) (cutOut_incl' _) _ _ _ (cupAdjRead_tail _ _ Rd o)

/-- The parity of the counit. -/
theorem counit_parity : RoleParity (cutRole Lf hdiag scale frt hr₀ hrh₀ hW₀
    (qIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ .counit)) := by
  rw [cutRole_qIdx]; trivial

include Rd in
/-- **The cap at the cut is balanced on its inputs and factors through the strand as a map of modules** (Lemma 17.27,
the cap is the counit after the adjoint cup), for the actions `mulF`, `actLX`, `actRX`. -/
theorem cut_cap_laws (hLA : actL (cutL .even) = mulF pd) (hRA : actR (cutL .even) = mulF pd)
    (hLX : ∀ o, actL (cutL (.odd o)) = actLX pd o) (hRX : ∀ o, actR (cutL (.odd o)) = actRX pd o) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap o)))) :
    QMidNat T actL actR R (.cap o) h ∧ QCapFactor T actL actR R o h := by
  have hGLA : (cutReadingB pd Rd).G (actL (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hLA]; exact G_mulF pd Rd T R
  have hGRA : (cutReadingB pd Rd).G (actR (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
    rw [hRA]; exact G_mulF pd Rd T R
  have hGLX : (cutReadingB pd Rd).G (actL (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
      conjAt21 pd Rd _ _ (cutL_eq .even) _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) (leftReadX _ _ Rd o) := by
    rw [hLX]; exact G_actLX pd Rd T R o
  have hGLY : (cutReadingB pd Rd).G (actL (cutL (.odd (!o)))) = ((cutReadingB pd Rd).e _ _).hom ≫
      conjAt21 pd Rd _ _ (cutL_eq .even) _ _ (cutL_eq (.odd (!o))) _ _ (cutL_eq (.odd (!o)))
        (leftReadX _ _ Rd (!o)) := by
    rw [hLX]; exact G_actLX pd Rd T R (!o)
  have hGRX : (cutReadingB pd Rd).G (actR (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o))
        _ _ (cutL_eq .even) (splitReadX _ _ Rd o)) := by
    rw [hRX]; exact G_actRX pd Rd T R o
  have hGRY : (cutReadingB pd Rd).G (actR (cutL (.odd (!o)))) = ((cutReadingB pd Rd).e _ _).hom ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd _ _ (cutL_eq (.odd (!o))) _ _
        (cutL_eq (.odd (!o))) _ _ (cutL_eq .even) (splitReadX _ _ Rd (!o))) := by
    rw [hRX]; exact G_actRX pd Rd T R (!o)
  refine ⟨?_, ?_⟩
  · exact mid_nat20 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ (cutSigIn_cap T R o)
      (cutSigOut_cap T R o) (cutCoupon (pd := pd) T R (.cap o) h) (fun y => actL (someL (physLetterT T R) y))
      (fun y => actR (someL (physLetterT T R) y)) _ _ _ hGRX hGLY (cutReadingB_G_cap_one pd Rd T R o h)
      (cut_cap_mid_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))))
  · obtain ⟨Φ, e, h1, h2, h3, hQ⟩ := cap_factor12 (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ _ _ _ _ _ _
      (cutSigIn_cap T R o) (cutSigOut_cap T R o) (cutSigIn_cup T R o) (cutSigOut_cup T R o) (cutSigIn_counit T R)
      (cutSigOut_counit T R) (cutCoupon (pd := pd) T R (.cap o) h)
      (cutCoupon (pd := pd) T R (.cup o) (cup_parity o)) (cutCoupon (pd := pd) T R .counit counit_parity)
      (fun y => actL (someL (physLetterT T R) y)) (fun y => actR (someL (physLetterT T R) y)) _ _ _ _ _ _ _
      (cutReadingB_G_cap_one pd Rd T R o h) (cutReadingB_G_cup_one pd Rd T R o (cup_parity o))
      (cutReadingB_G_counit_one pd Rd T R counit_parity)
      (cut_cap_factor_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))))
      hGLX hGLA hGRY hGRA
      (cut_cupAdj_head_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))))
      (cut_cupAdj_tail_at pd Rd o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))))
    exact ⟨Φ, e, h1, h2, h3, fun Q hQc => hQ Q (hQc counit_parity)⟩

end LeftAct

section Actions

/-- **The left actions of the strand at the cut**: the product on `A`, `actLX` on the odd letters, zero elsewhere. -/
def qActL (y : PLetter Lf.period) : (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y) :=
  if h : y = cutL .even then
    (congrArg (fun y => (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y)) h).mpr (mulF pd)
  else if h : y = cutL (.odd true) then
    (congrArg (fun y => (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y)) h).mpr
      (actLX pd true)
  else if h : y = cutL (.odd false) then
    (congrArg (fun y => (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y)) h).mpr
      (actLX pd false)
  else 0

/-- **The right actions of the strand at the cut**: the product on `A`, `actRX` on the odd letters, zero
elsewhere. -/
def qActR (y : PLetter Lf.period) : (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y) :=
  if h : y = cutL .even then
    (congrArg (fun y => (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y)) h).mpr (mulF pd)
  else if h : y = cutL (.odd true) then
    (congrArg (fun y => (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y)) h).mpr
      (actRX pd true)
  else if h : y = cutL (.odd false) then
    (congrArg (fun y => (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y)) h).mpr
      (actRX pd false)
  else 0

/-- An odd letter at the cut is not the strand letter. -/
theorem cutL_odd_ne_even (o : Bool) : cutL (Lf := Lf) (.odd o) ≠ cutL .even := by
  intro h
  have h' := Option.some.inj h
  rw [cutL_eq, cutL_eq] at h'
  cases h'

/-- The two odd letters at the cut are distinct. -/
theorem cutL_odd_false_ne : cutL (Lf := Lf) (.odd false) ≠ cutL (.odd true) := by
  intro h
  have h' := Option.some.inj h
  rw [cutL_eq, cutL_eq] at h'
  cases h'

/-- The left action at the strand is the multiplication. -/
theorem qActL_even : qActL pd (cutL .even) = mulF pd := by
  unfold qActL
  split_ifs <;> first | rfl | contradiction

/-- The right action at the strand is the multiplication. -/
theorem qActR_even : qActR pd (cutL .even) = mulF pd := by
  unfold qActR
  split_ifs <;> first | rfl | contradiction

/-- The left action at an odd letter is its left action by the strand. -/
theorem qActL_odd (o : Bool) : qActL pd (cutL (.odd o)) = actLX pd o := by
  have h1 := cutL_odd_ne_even (Lf := Lf) o
  have h2 := cutL_odd_false_ne (Lf := Lf)
  unfold qActL
  cases o <;> split_ifs <;> first | rfl | contradiction

/-- The right action at an odd letter is its right action by the strand. -/
theorem qActR_odd (o : Bool) : qActR pd (cutL (.odd o)) = actRX pd o := by
  have h1 := cutL_odd_ne_even (Lf := Lf) o
  have h2 := cutL_odd_false_ne (Lf := Lf)
  unfold qActR
  cases o <;> split_ifs <;> first | rfl | contradiction

include Rd in
/-- **The palette hypotheses of the copy, the split, the cup and the cap at the cut** (the hypotheses `hCopy`,
`hSplit`, `hCup`, `hCap` of `roleBitLaws_odd`), for the actions `qActL`, `qActR`. -/
theorem cut_palette_copy_split_cup_cap :
    (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) h,
      QHeadNat T (qActL pd) R .copy h ∧ QTailNat T (qActR pd) R .copy h ∧
        QMidNatAdj T (qActL pd) (qActR pd) R .copy h) ∧
    (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QHeadNat T (qActL pd) R (.split o) h ∧ QTailNat T (qActR pd) R (.split o) h ∧
        QMidNatAdj T (qActL pd) (qActR pd) R (.split o) h) ∧
    (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QHeadNat T (qActL pd) R (.cup o) h ∧ QTailNat T (qActR pd) R (.cup o) h ∧
        QMidNatAdj T (qActL pd) (qActR pd) R (.cup o) h) ∧
    (∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QMidNat T (qActL pd) (qActR pd) R (.cap o) h ∧ QCapFactor T (qActL pd) (qActR pd) R o h) := by
  refine ⟨fun R h => cut_copy_laws pd Rd T _ _ (qActL_even pd) (qActR_even pd) R h, fun R o h => ?_,
    fun R o h => ?_, fun R o h => cut_cap_laws pd Rd T R _ _ (qActL_even pd) (qActR_even pd) (qActL_odd pd)
      (qActR_odd pd) o h⟩
  · obtain ⟨ht, hm⟩ := cut_split_laws pd Rd T R _ _ (qActL_even pd) (qActR_even pd) (qActR_odd pd) o h
    exact ⟨cut_split_head pd Rd T R _ (qActL_odd pd) o h, ht, hm⟩
  · obtain ⟨hh, ht⟩ := cut_cup_laws pd Rd T R _ _ (qActL_even pd) (qActR_even pd) (qActL_odd pd)
      (qActR_odd pd) o h
    exact ⟨hh, ht, cut_cup_mid pd Rd T R _ _ (qActL_odd pd) (qActR_odd pd) o h⟩

end Actions

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
