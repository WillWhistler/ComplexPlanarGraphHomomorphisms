module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsX
public import SymPlGH.Evaluation.Ordinary.Palette.StateXPairCupSlide

/-!
# The unit laws of the cup and the cap at the cut

To draw the cup with a class input and outputs $X^\vee X$, the nested pair cup is first inserted beside that input
and the first output is acted on by the left action on the dual; this realizes
$(j^\vee\otimes j)\Delta$ (Lemmas 17.20 and 17.27).

The cup of an odd letter expands to COPY between the two charts (`stateExp_cupDiagS`), which is the left action on the
first leg of the whole-pair cup beside the strand (`cup_route`, against `slide_host_right`), and the cap is the counit
after the adjoint cup (`cap_route`). So the cup carries the left and the right multiplications of the strand to the
left action on its first output and the right action through the split on its second (`cup_lmulA`, `cup_rmulA`, by
the slide of the whole-pair cup `pairCupGenR_splitActX`), and for matrix units balances the right action of its first
output with the left action of its second (`cup_middle_units`, by the slide `pairCupGenR_leftActX`); the cap balances
the two pairs of actions of matrix units on its inputs (`cap_middle_units`, `cap_outer_units`, through the adjoint
cup and the counit). Read at the cut (`cutReadingB_G_cup`, `cutReadingB_G_cap`), these give the fields `hmCup` and
`hmCap` (`cutUnits_cup`, `cutUnits_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The cup of an odd letter** as a generator between its right-nested words. -/
def cupGenO (o : Bool) :
    (statePalette P words).Gen (.tensor (.letter (some CompiledLetter.even)) .empty)
      (.tensor (.letter (some (CompiledLetter.odd o))) (.tensor (.letter (some (CompiledLetter.odd (!o)))) .empty)) :=
  statePaletteGen P words (PalGen.role (.cup o) trivial)

/-- **The cup of an odd letter** as a diagram from the strand to the odd letter and its dual. -/
def cupDiagS (o : Bool) :
    Diagram (statePalette P words).Gen (.letter (some CompiledLetter.even))
      (.tensor (.letter (some (CompiledLetter.odd o))) (.letter (some (CompiledLetter.odd (!o))))) :=
  .comp (.adjoint (.unitR _)) (.comp (.gen (cupGenO P words o)) (.tensor (.id _) (.unitR _)))

/-- The cup generator of orientation `o` through the odd charts. -/
theorem cupGenO_val (o : Bool) :
    (cupGenO P words o).1 =
      (oddChartOf P o ⊗ₖ (oddChartOf P (!o) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
        (classCopy (n := L.order)).submatrix (pu (Fin L.order) (Fin L.order)) (Equiv.prodUnique (Fin L.order) Unit) *
        ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ := by
  change expandGen P words (PalGen.role (.cup o) trivial) = _
  rw [expandGen_eq]
  refine (sandwich_one' _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  rw [read_cup P words o trivial]
  cases o <;> rfl

/-- COPY regrouped by the unitor on its second output. -/
theorem copy_sub_reshape {n : ℕ} :
    ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) *
        (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) *
      (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ = classCopy (n := n) := by
  ext ⟨a, b⟩ C
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, kroneckerMap_apply, classCopy,
    Matrix.conjTranspose_apply, ite_and]
  by_cases h1 : C = a <;> by_cases h2 : b = a <;> simp_all [eq_comm]

/-- **The cup regrouped by the unitors is COPY between the two charts**, in host coordinates. -/
theorem cupO_reshape {n : ℕ} (J₁ J₂ : Matrix (Fin n × Fin n) (Fin n) ℂ) :
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))) *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
            ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
          ((J₁ ⊗ₖ (J₂ ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
              (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) *
            ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) *
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
      (ofEquiv (Equiv.prodUnique (Fin n) Unit) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ =
    (J₁ ⊗ₖ J₂) * classCopy (n := n) := by
  simp only [one_kronecker_one, Matrix.one_mul, Matrix.mul_one, conjTranspose_one]
  have e1 : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit)) *
      (J₁ ⊗ₖ (J₂ ⊗ₖ (1 : Matrix Unit Unit ℂ))) =
      (J₁ ⊗ₖ J₂) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_prodUnique_kronecker]
  rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (ofEquiv _)ᴴ,
    copy_sub_reshape]

/-- The state expansion of the cup diagram is the tensor of the odd charts applied to the class
    copy. -/
theorem stateExp_cupDiagS (o : Bool) :
    stateExp P words ((statePalette P words).read' (cupDiagS P words o)) =
      (oddChartOf P o ⊗ₖ oddChartOf P (!o)) * classCopy (n := L.order) := by
  simp only [cupDiagS, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_unitR, stateExp_read'_gen, stateRange_tensor, stateRange_even, stateRange_odd, stateRange_empty,
    cupGenO_val]
  exact cupO_reshape _ _

/-- **The cup of an odd letter is the left action on the first leg of the whole-pair cup beside the strand**
(Lemma 17.27). -/
theorem cup_route (o : Bool) :
    (statePalette P words).read' (cupDiagS P words o) =
      (statePalette P words).read' (slideLeftDiag P words o (!o)) := by
  apply stateExp_injective
  rw [stateExp_cupDiagS]
  simp only [slideLeftDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_unitR, stateExp_pairCupDiag, stateExp_leftActDiag, stateRange_even,
    stateRange_odd]
  exact (slide_host_right _ _ (oddChartOf_mate P o (!o) (Bool.not_not o).symm)).symm

/-- **The cap of an odd letter** as a generator from its right-nested word. -/
def capGenS (o : Bool) :
    (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.odd o))) (.tensor (.letter (some (CompiledLetter.odd (!o)))) .empty))
      .empty :=
  statePaletteGen P words (PalGen.role (.cap o) trivial)

/-- **The cap of an odd letter** as a diagram from the odd letter and its dual. -/
def capDiagS (o : Bool) :
    Diagram (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.odd o))) (.letter (some (CompiledLetter.odd (!o))))) .empty :=
  .comp (.tensor (.id _) (.adjoint (.unitR _))) (.gen (capGenS P words o))

/-- The cap generator of orientation `o` through the class cap. -/
theorem capGenS_val (o : Bool) :
    (capGenS P words o).1 =
      (1 : Matrix Unit Unit ℂ) * (classCap (n := L.order)).submatrix id (pu (Fin L.order) (Fin L.order)) *
        (oddChartOf P o ⊗ₖ (oddChartOf P (!o) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ := by
  change expandGen P words (PalGen.role (.cap o) trivial) = _
  rw [expandGen_eq]
  refine (sandwich_one' _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  rw [read_cap P words o trivial]
  cases o <;> rfl

/-- The pairing regrouped by the unitor on its second input. -/
theorem cap_sub_reshape {n : ℕ} :
    (classCap (n := n)).submatrix id (pu (Fin n) (Fin n)) *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ = classCap (n := n) := by
  ext u ⟨a, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, kroneckerMap_apply, classCap,
    Matrix.conjTranspose_apply]
  by_cases h : a = b <;> simp [h, eq_comm]

/-- **The cap regrouped by the unitor is the pairing between the two charts**, in host coordinates. -/
theorem cap_reshape {n : ℕ} (J₁ J₂ : Matrix (Fin n × Fin n) (Fin n) ℂ) :
    (1 : Matrix Unit Unit ℂ) *
          ((1 : Matrix Unit Unit ℂ) * (classCap (n := n)).submatrix id (pu (Fin n) (Fin n)) *
            (J₁ ⊗ₖ (J₂ ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) =
    classCap (n := n) * (J₁ ⊗ₖ J₂)ᴴ := by
  simp only [one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  rw [show (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ =
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ by
    rw [conjTranspose_kronecker, conjTranspose_one]]
  have e1 : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit)) *
      (J₁ ⊗ₖ (J₂ ⊗ₖ (1 : Matrix Unit Unit ℂ))) =
      (J₁ ⊗ₖ J₂) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_prodUnique_kronecker]
  rw [Matrix.mul_assoc, ← conjTranspose_mul, e1, conjTranspose_mul, ← Matrix.mul_assoc, cap_sub_reshape]

/-- The state expansion of the cap diagram is the class cap composed with the adjoint odd charts. -/
theorem stateExp_capDiagS (o : Bool) :
    stateExp P words ((statePalette P words).read' (capDiagS P words o)) =
      classCap (n := L.order) * (oddChartOf P o ⊗ₖ oddChartOf P (!o))ᴴ := by
  simp only [capDiagS, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_unitR, stateExp_read'_gen, stateRange_tensor, stateRange_odd, stateRange_empty, capGenS_val]
  exact cap_reshape _ _

/-- The adjoint unit vector after the adjoint of COPY is the pairing. -/
theorem unit_copy_adj {n : ℕ} :
    (unitMatrix (n := n))ᴴ * (classCopy (n := n))ᴴ = classCap (n := n) := by
  ext u ⟨a, b⟩
  simp [Matrix.mul_apply, unitMatrix, classCopy, classCap, Matrix.conjTranspose_apply]
  by_cases h : a = b
  · subst h
    simp only [and_self, ite_true]
    rw [Finset.filter_eq Finset.univ a]
    simp
  · simp only [h, ite_false, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact h (hx.1.trans hx.2.symm)

/-- The cap between two charts in host coordinates. -/
theorem cap_host {n : ℕ} (J₁ J₂ : Matrix (Fin n × Fin n) (Fin n) ℂ) :
    classCap (n := n) * (J₁ ⊗ₖ J₂)ᴴ =
      ((1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ))ᴴ *
        ((J₁ ⊗ₖ J₂) * classCopy (n := n))ᴴ := by
  rw [Matrix.one_mul, Matrix.mul_one, conjTranspose_mul, ← Matrix.mul_assoc, unit_copy_adj]

/-- **The cap of an odd letter is the counit after the adjoint of its cup** (Lemma 17.27). -/
theorem cap_route (o : Bool) :
    (statePalette P words).read' (capDiagS P words o) =
      (statePalette P words).read' (.comp (.adjoint (cupDiagS P words o)) (.adjoint (.gen (unitAGen P words)))) := by
  apply stateExp_injective
  rw [stateExp_capDiagS]
  simp only [stateExp_read'_comp, stateExp_read'_adjoint, stateExp_read'_gen, stateRange_even, stateRange_empty,
    unitAGen_val, stateExp_cupDiagS]
  exact cap_host _ _

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The cup of an odd letter at a reading**, `A → X ⊗ X̄`. -/
def cupReadX (o : Bool) :
    R.w (.letter (some CompiledLetter.even)) ⟶
      R.w (.letter (some (CompiledLetter.odd o))) ⊗ R.w (.letter (some (CompiledLetter.odd (!o)))) :=
  R.diag (fun g => stateGenH P words g) (cupDiagS P words o) ≫ (R.e _ _).hom

/-- **The cup of an odd letter reads as the left action on the first leg of the whole-pair cup.** -/
theorem cupReadX_eq (o : Bool) :
    cupReadX P words R o =
      (ρ_ _).inv ≫ (R.w (.letter (some CompiledLetter.even)) ◁ pairCupGenR P words R o (!o)) ≫ (α_ _ _ _).inv ≫
        (leftReadX P words R o ▷ R.w (.letter (some (CompiledLetter.odd (!o))))) := by
  unfold cupReadX
  rw [diag_eq_of_read' P words R (cup_route P words o)]
  exact diag_slideLeft P words R o (!o)


/-- **The cap of an odd letter at a reading**, `X ⊗ X̄ → 𝟙`. -/
def capReadX (o : Bool) :
    R.w (.letter (some (CompiledLetter.odd o))) ⊗ R.w (.letter (some (CompiledLetter.odd (!o)))) ⟶ 𝟙_ Q :=
  (R.e _ _).inv ≫ R.diag (fun g => stateGenH P words g) (capDiagS P words o) ≫ R.e₀.hom

/-- **The cap reads as the adjoint unit of the strand after the adjoint cup.** -/
theorem capReadX_eq (o : Bool) :
    capReadX P words R o = d.adjoint (cupReadX P words R o) ≫ d.adjoint (unitReadA P words R) := by
  unfold capReadX cupReadX
  rw [diag_eq_of_read' P words R (cap_route P words o)]
  simp only [GeneratedReading.diag, d.adjoint_comp, R.e_unitary]
  have hu : R.G (stateGenH P words (unitAGen P words)) = R.e₀.hom ≫ unitReadA P words R := by
    rw [unitReadA, stateUnitA_eq, Iso.hom_inv_id_assoc]
  rw [hu, d.adjoint_comp, R.e₀_unitary]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {R}

/-- **A left multiplication before the left action is a left action after it.** -/
theorem leftRead_lmulA (o : Bool) (z : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (lmulA P words R z ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫
        leftReadX P words R o = leftReadX P words R o ≫ leftActX P words R o z := by
  have h := leftReadX_assoc P words R o
  have h' : (mulReadA P words R ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫ leftReadX P words R o =
      (α_ _ _ _).hom ≫ (R.w (.letter (some CompiledLetter.even)) ◁ leftReadX P words R o) ≫ leftReadX P words R o := by
    rw [h, Iso.hom_inv_id_assoc]
  unfold lmulA
  simp only [comp_whiskerRight, Category.assoc]
  rw [h', associator_naturality_left_assoc, leftActX_eq, leftUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  monoidal

/-- **A right multiplication before the left action is a left action of the odd letter after it.** -/
theorem leftRead_rmulA (o : Bool) (z : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    (rmulA P words R z ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫ leftReadX P words R o =
      (R.w (.letter (some CompiledLetter.even)) ◁ leftActX P words R o z) ≫ leftReadX P words R o := by
  have h := leftReadX_assoc P words R o
  have h' : (mulReadA P words R ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫ leftReadX P words R o =
      (α_ _ _ _).hom ≫ (R.w (.letter (some CompiledLetter.even)) ◁ leftReadX P words R o) ≫ leftReadX P words R o := by
    rw [h, Iso.hom_inv_id_assoc]
  unfold rmulA
  simp only [comp_whiskerRight, Category.assoc]
  rw [h', associator_naturality_middle_assoc, leftActX_eq]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- **The left action is followed by a right action through the split as the right action of its odd letter.** -/
theorem leftRead_splitActX (o : Bool) (z : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    leftReadX P words R o ≫
        splitActX P words R o z = (R.w (.letter (some CompiledLetter.even)) ◁ splitActX P words R o z) ≫
        leftReadX P words R o := by
  rw [splitActX_eq, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, leftReadX_split]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- **The whole-pair cup slides the left action on its second leg to the right action through the split on its
first**, when the adjoints of the two actions of the state are the actions of one state. -/
theorem pairCupGenR_leftActX (o₁ o₂ : Bool) (ho : o₂ = !o₁) (a a' : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even)))
    (hL : d.adjoint (leftActX P words R o₂ a) = leftActX P words R o₂ a')
    (hS : d.adjoint (splitActX P words R o₁ a) = splitActX P words R o₁ a') :
    pairCupGenR P words R o₁ o₂ ≫ (R.w _ ◁ leftActX P words R o₂ a) =
      pairCupGenR P words R o₁ o₂ ≫ (splitActX P words R o₁ a ▷ R.w _) := by
  have hL' : d.adjoint (leftActX P words R o₂ a') = leftActX P words R o₂ a := by
    rw [← hL, d.adjoint_adjoint]
  have hS' : d.adjoint (splitActX P words R o₁ a') = splitActX P words R o₁ a := by
    rw [← hS, d.adjoint_adjoint]
  have h1 := congrArg d.adjoint (pairCupGenR_splitActX P words R o₂ o₁ ho a')
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hL', hS'] at h1
  exact cup_eq_of_cap _ _ (pairCupGenR_zigL P words R o₁ o₂) (pairCupGenR_zigR P words R o₁ o₂) h1.symm

/-- **The cup carries a left multiplication of the strand to the left action on its first output.** -/
theorem cup_lmulA (o : Bool) (z : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    lmulA P words R z ≫ cupReadX P words R o = cupReadX P words R o ≫
        (leftActX P words R o z ▷ R.w (.letter (some (CompiledLetter.odd (!o))))) := by
  rw [cupReadX_eq]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, leftRead_lmulA, comp_whiskerRight]

/-- **The cup carries a right multiplication of the strand to the right action through the split on its second
output.** -/
theorem cup_rmulA (o : Bool) (z : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    rmulA P words R z ≫ cupReadX P words R o = cupReadX P words R o ≫
        (R.w (.letter (some (CompiledLetter.odd o))) ◁ splitActX P words R (!o) z) := by
  rw [cupReadX_eq]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, leftRead_rmulA, comp_whiskerRight, ← associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← pairCupGenR_splitActX P words R o (!o) (Bool.not_not o).symm z, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}

/-- **The cup balances the right action through the split of a matrix unit on its first output with its left action
on its second.** -/
theorem cup_middle_units (hf : StateMatrixUnits P words R f) (o : Bool) (i : Blk) (p q : Fin B) :
    cupReadX P words R o ≫ (splitActX P words R o (f i p q) ▷ R.w (.letter (some (CompiledLetter.odd (!o))))) =
      cupReadX P words R o ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ leftActX P words R (!o) (f i p q)) := by
  have hs := pairCupGenR_leftActX P words (R := R) o (!o) rfl (f i p q) (f i q p)
    (by rw [leftActX_adjoint, hf.star]) (by rw [splitActX_adjoint, hf.starR])
  rw [cupReadX_eq]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, leftRead_splitActX, comp_whiskerRight, ← associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← hs, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

/-- **The cap balances the right action through the split of a matrix unit on its first input with its left action on
its second.** -/
theorem cap_middle_units (hf : StateMatrixUnits P words R f) (o : Bool) (i : Blk) (p q : Fin B) :
    (splitActX P words R o (f i p q) ▷ R.w (.letter (some (CompiledLetter.odd (!o))))) ≫ capReadX P words R o =
      (R.w (.letter (some (CompiledLetter.odd o))) ◁ leftActX P words R (!o) (f i p q)) ≫ capReadX P words R o := by
  have h := congrArg d.adjoint (cup_middle_units P words hf o i q p)
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, splitActX_adjoint, leftActX_adjoint,
    hf.starR, hf.star] at h
  rw [capReadX_eq, reassoc_of% h]

/-- **The cap balances the left action of a matrix unit on its first input with its right action through the split
on its second**: both move through the adjoint cup onto the strand, where the counit sees them alike. -/
theorem cap_outer_units (hf : StateMatrixUnits P words R f) (o : Bool) (i : Blk) (p q : Fin B) :
    (leftActX P words R o (f i p q) ▷ R.w (.letter (some (CompiledLetter.odd (!o))))) ≫ capReadX P words R o =
      (R.w (.letter (some (CompiledLetter.odd o))) ◁ splitActX P words R (!o) (f i p q)) ≫ capReadX P words R o := by
  have h1 := congrArg d.adjoint (cup_lmulA P words (R := R) o (f i q p))
  have h2 := congrArg d.adjoint (cup_rmulA P words (R := R) o (f i q p))
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, splitActX_adjoint, leftActX_adjoint,
    lmulA_adjoint, rmulA_adjoint, hf.starR, hf.star] at h1 h2
  rw [capReadX_eq, ← reassoc_of% h1, ← reassoc_of% h2, counit_units hf]

end Reading

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette StateMatrixUnits stateGenH
  statePaletteGen PalGen leftActX splitActX lmulA rmulA)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v


namespace Ribbon

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}

section Words

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The input word of the cup is `A`. -/
theorem cutSigIn_cup (o : Bool) : cutSigIn T R (.cup o) = [(physRoles T R).letter .even] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the cup is the odd letter and its dual. -/
theorem cutSigOut_cup (o : Bool) :
    cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

end Words

variable {pd Rd}

/-- **The left units move through the cup at the cut onto its first output.** -/
theorem cut_cupL_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) (i : Blk) (p q : Fin B) :
    conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (Palette.cupReadX _ _ Rd o) ≫
        (cutLetterUnitL pd Rd f (some cX) i p q ⊗ₘ 𝟙 _) =
      cutLetterUnitL pd Rd f (some cA) i p q ≫ conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (Palette.cupReadX _ _ Rd o) := by
  subst hA hX hY
  exact conj12_L _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _ (Palette.cup_lmulA _ _ o (f i p q)).symm

/-- **The right units move through the cup at the cut onto its second output.** -/
theorem cut_cupR_at (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) (i : Blk) (p q : Fin B) :
    conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (Palette.cupReadX _ _ Rd o) ≫
        (𝟙 _ ⊗ₘ cutLetterUnitR pd Rd f (some cY) i p q) =
      cutLetterUnitR pd Rd f (some cA) i p q ≫ conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (Palette.cupReadX _ _ Rd o) := by
  subst hA hX hY
  exact conj12_R _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _ (Palette.cup_rmulA _ _ o (f i p q)).symm

/-- **The cup at the cut balances the right units of its first output with the left units of its second.** -/
theorem cut_cupM_at (hf : StateMatrixUnits _ _ Rd f) (o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o))
    (i : Blk) (p q : Fin B) :
    conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (Palette.cupReadX _ _ Rd o) ≫
        (cutLetterUnitR pd Rd f (some cX) i p q ⊗ₘ 𝟙 _) =
      conjAt12 pd Rd cA _ hA cX _ hX cY _ hY (Palette.cupReadX _ _ Rd o) ≫
        (𝟙 _ ⊗ₘ cutLetterUnitL pd Rd f (some cY) i p q) := by
  subst hA hX hY
  exact conj12_M _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _ (Palette.cup_middle_units _ _ hf o i p q)

section Cup

variable (pd Rd)
variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- At the cut, the cup coupon satisfies its unit law. -/
theorem cutCup_form_list (o : Bool) (w₁ w₂ : List (Fin (physTables T R).letters)) (hw₁ : w₁ =
    [((physRoles T R).letter .even)])
    (hw₂ : w₂ = [((physRoles T R).letter (.odd o)),
        ((physRoles T R).letter (.odd (!o)))]) (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : k = .cup o) (hpar : RoleParity k)
    (e1 : Rd.w ((Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale
        frt hr₀ hrh₀ hW₀) pd.Z).realize (ofList (someL (physLetterT T R)) w₁)) = Rd.w (Palette.roleWord k.input))
    (e2 : Rd.w (Palette.roleWord (k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))) =
      Rd.w ((Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
          hr₀ hrh₀ hW₀) pd.Z).realize (ofList (someL (physLetterT T R)) w₂))) :
    Rd.rangeIncl (Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
        scale frt hr₀ hrh₀ hW₀) pd.Z) (Palette.stateZRealization_expands pd.Z) (ofList (someL (physLetterT T R)) w₁) ≫
        eqToHom e1 ≫
        Rd.G (stateGenH (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
            (statePaletteGen (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀
            hW₀) (PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
              scale frt hr₀ hrh₀ hW₀) pd.Z) (Palette.stateZRealization_expands pd.Z) (ofList (someL (physLetterT T R))
              w₂) =
      (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) w₁ _ hw₁).hom ≫
          conjAt12 pd Rd (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (physLetterT T R
          ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R ((physRoles T R).letter (.odd
          (!o)))) _ (cutL_eq (.odd (!o))) (Palette.cupReadX _ _ Rd o) ≫
          (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) w₂ _ _ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact cut_form_12 pd Rd _ _ (cutL_eq _) _ _ (cutL_eq _) _ _ (cutL_eq _) (Palette.cupGenO _ _ o) _ rfl e1 e2

/-- **The cup at the cut reads as a multiple of the cup of the odd letter** conjugated in the ranges of its letters,
between the readings of its words of one and two letters. -/
theorem cutReadingB_G_cup (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o)))) :
    ∃ s : ℂ, (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cup o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      s • ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigIn_cup T R o)).hom ≫
          conjAt12 pd Rd (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (physLetterT T R
          ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R ((physRoles T R).letter (.odd
          (!o)))) _ (cutL_eq (.odd (!o))) (Palette.cupReadX _ _ Rd o) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigOut_cup T R o)).inv) := by
  obtain ⟨s, hs⟩ := cutReadingB_G_gRZ pd Rd T R _ h
  exact ⟨s, hs.trans (congrArg (s • ·) (cutCup_form_list pd Rd T R o _ _ (cutSigIn_cup T R o)
    (cutSigOut_cup T R o) _ (physRoles_roleOf_coupon T R (.cup o)) h _ _))⟩

end Cup

section CupField

variable (pd Rd) {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- **The unit law of the cup at the cut** Section 17: the field `hmCup` of the inputs of the
records assembly at the cut, for matrix units of the neutral algebra. -/
theorem cutUnits_cup (hf : StateMatrixUnits _ _ Rd f) :
    UnitLawCup T (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) := by
  intro extra R o h i p q a c
  obtain ⟨s, hs⟩ := cutReadingB_G_cup pd Rd T R o h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) (.cup o) h a c =
      s • (cutReadingB pd Rd).fibreMor Pl ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigIn_cup T
      R o)).hom ≫
      conjAt12 pd Rd (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (physLetterT T R ((physRoles T
          R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R ((physRoles T R).letter (.odd (!o)))) _ (cutL_eq
          (.odd (!o))) (Palette.cupReadX _ _ Rd o) ≫
          (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigOut_cup T R o)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hL0 := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _
    (cutSigIn_cup T R o) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have hR0 := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _
    (cutSigIn_cup T R o) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have hL1 := shapeAt_wordTwo_fst (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_cup T R o) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q)
        (fun _ _ => rfl) a c
  have hR1 := shapeAt_wordTwo_fst (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_cup T R o) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q)
        (fun _ _ => rfl) a c
  have hL2 := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_cup T R o) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd (!o)))) i p
        q) (fun _ _ => rfl) a c
  have hR2 := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_cup T R o) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd (!o)))) i p
        q) (fun _ _ => rfl) a c
  have kL := cut_cupL_at (pd := pd) (Rd := Rd) (f := f) o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _
    (cutL_eq (.odd (!o))) i p q
  have kR := cut_cupR_at (pd := pd) (Rd := Rd) (f := f) o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _
    (cutL_eq (.odd (!o))) i p q
  have kM := cut_cupM_at (pd := pd) (Rd := Rd) hf o _ (cutL_eq .even) _ (cutL_eq (.odd o)) _
    (cutL_eq (.odd (!o))) i p q
  refine ⟨?_, ?_, ?_⟩
  · change shapeAt _ _ _ _ 0 a c * _ = _ * shapeAt _ _ _ _ 0 a c
    rw [hL1, hF, hL0]
    exact fibreMor_comm_of_mor (cutReadingB pd Rd) Pl _ s _ _ (conj_word_comm _ _ _ _ _ kL) a c
  · change shapeAt _ _ _ _ 1 a c * _ = _ * shapeAt _ _ _ _ 0 a c
    rw [hR2, hF, hR0]
    exact fibreMor_comm_of_mor (cutReadingB pd Rd) Pl _ s _ _ (conj_word_comm _ _ _ _ _ kR) a c
  · change shapeAt _ _ _ _ 0 a c * _ = shapeAt _ _ _ _ 1 a c * _
    rw [hR1, hF, hL2]
    exact fibreMor_eq_after (cutReadingB pd Rd) Pl _ s _ _ (conj_word_after _ _ _ _ _ kM) a c

end CupField

section Cap

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The input word of the cap is the odd letter and its dual. -/
theorem cutSigIn_cap (o : Bool) :
    cutSigIn T R (.cap o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the cap is empty. -/
theorem cutSigOut_cap (o : Bool) : cutSigOut T R (.cap o) = [] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

end Cap

/-- A map from two letters to none conjugated by split inclusions keeps a balance of actions on its two inputs. -/
theorem conj20_M {C : Type u} [Category.{v} C] [MonoidalCategory C] {a b A B : C} (i₁ : a ⟶ A) (o₁ : A ⟶ a)
    (i₂ : b ⟶ B) (o₂ : B ⟶ b) (hoi₁ : o₁ ≫ i₁ = 𝟙 A) (hoi₂ : o₂ ≫ i₂ = 𝟙 B) (g : A ⊗ B ⟶ 𝟙_ C) (u₁ : A ⟶ A)
    (u₂ : B ⟶ B) (h : (u₁ ▷ B) ≫ g = (A ◁ u₂) ≫ g) :
    ((i₁ ≫ u₁ ≫ o₁) ⊗ₘ 𝟙 b) ≫ ((i₁ ⊗ₘ i₂) ≫ g) = (𝟙 a ⊗ₘ (i₂ ≫ u₂ ≫ o₂)) ≫ ((i₁ ⊗ₘ i₂) ≫ g) := by
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, hoi₁, hoi₂, Category.comp_id, Category.id_comp]
  have hl : (i₁ ≫ u₁) ⊗ₘ i₂ = (i₁ ⊗ₘ i₂) ≫ (u₁ ▷ B) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have hr : i₁ ⊗ₘ (i₂ ≫ u₂) = (i₁ ⊗ₘ i₂) ≫ (A ◁ u₂) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [hl, hr, Category.assoc, Category.assoc, h]

/-- **The cap at the cut balances the right units of its first input with the left units of its second.** -/
theorem cut_capM_at (hf : StateMatrixUnits _ _ Rd f) (o : Bool) (cX : CompiledLetter Lf.period) (hX : cX = .odd o)
    (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) (i : Blk) (p q : Fin B) :
    (cutLetterUnitR pd Rd f (some cX) i p q ⊗ₘ 𝟙 _) ≫ conjAt20 pd Rd cX _ hX cY _ hY (Palette.capReadX _ _ Rd o) =
      (𝟙 _ ⊗ₘ cutLetterUnitL pd Rd f (some cY) i p q) ≫ conjAt20 pd Rd cX _ hX cY _ hY (Palette.capReadX _ _ Rd o) := by
  subst hX hY
  exact conj20_M _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _ _ (Palette.cap_middle_units _ _ hf o i p q)

/-- **The cap at the cut balances the left units of its first input with the right units of its second.** -/
theorem cut_capO_at (hf : StateMatrixUnits _ _ Rd f) (o : Bool) (cX : CompiledLetter Lf.period) (hX : cX = .odd o)
    (cY : CompiledLetter Lf.period) (hY : cY = .odd (!o)) (i : Blk) (p q : Fin B) :
    (cutLetterUnitL pd Rd f (some cX) i p q ⊗ₘ 𝟙 _) ≫ conjAt20 pd Rd cX _ hX cY _ hY (Palette.capReadX _ _ Rd o) =
      (𝟙 _ ⊗ₘ cutLetterUnitR pd Rd f (some cY) i p q) ≫ conjAt20 pd Rd cX _ hX cY _ hY (Palette.capReadX _ _ Rd o) := by
  subst hX hY
  exact conj20_M _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _ _ (Palette.cap_outer_units _ _ hf o i p q)

section CapRead

variable (pd Rd)
variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- At the cut, the cap coupon satisfies its unit law. -/
theorem cutCap_form_list (o : Bool) (w₁ w₂ : List (Fin (physTables T R).letters)) (hw₁ : w₁ =
    [((physRoles T R).letter (.odd o)), ((physRoles T R).letter (.odd (!o)))])
    (hw₂ : w₂ = []) (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : k = .cap o) (hpar : RoleParity k)
    (e1 : Rd.w ((Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale
        frt hr₀ hrh₀ hW₀) pd.Z).realize (ofList (someL (physLetterT T R)) w₁)) = Rd.w (Palette.roleWord k.input))
    (e2 : Rd.w (Palette.roleWord (k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))) =
      Rd.w ((Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
          hr₀ hrh₀ hW₀) pd.Z).realize (ofList (someL (physLetterT T R)) w₂))) :
    Rd.rangeIncl (Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
        scale frt hr₀ hrh₀ hW₀) pd.Z) (Palette.stateZRealization_expands pd.Z) (ofList (someL (physLetterT T R)) w₁) ≫
        eqToHom e1 ≫
        Rd.G (stateGenH (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
            (statePaletteGen (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀
            hW₀) (PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
              scale frt hr₀ hrh₀ hW₀) pd.Z) (Palette.stateZRealization_expands pd.Z) (ofList (someL (physLetterT T R))
              w₂) =
      (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) w₁ _ _ hw₁).hom ≫
          conjAt20 pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R
          ((physRoles T R).letter (.odd (!o)))) _ (cutL_eq (.odd (!o))) (Palette.capReadX _ _ Rd o) ≫
          (wordZero (cutReadingB pd Rd) (someL (physLetterT T R)) w₂ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact cut_form_20 pd Rd _ _ (cutL_eq _) _ _ (cutL_eq _) (Palette.capGenS _ _ o) _ rfl e1 e2

/-- **The cap at the cut reads as a multiple of the cap of the odd letter** conjugated in the ranges of its letters,
between the readings of its words of two letters and of the empty word. -/
theorem cutReadingB_G_cap (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap o)))) :
    ∃ s : ℂ, (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cap o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      s • ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigIn_cap T R o)).hom ≫
          conjAt20 pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R
          ((physRoles T R).letter (.odd (!o)))) _ (cutL_eq (.odd (!o))) (Palette.capReadX _ _ Rd o) ≫
        (wordZero (cutReadingB pd Rd) (someL (physLetterT T R)) _ (cutSigOut_cap T R o)).inv) := by
  obtain ⟨s, hs⟩ := cutReadingB_G_gRZ pd Rd T R _ h
  exact ⟨s, hs.trans (congrArg (s • ·) (cutCap_form_list pd Rd T R o _ _ (cutSigIn_cap T R o)
    (cutSigOut_cap T R o) _ (physRoles_roleOf_coupon T R (.cap o)) h _ _))⟩

end CapRead

section CapField

variable (pd Rd) {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- **The unit law of the cap at the cut** Section 17: the field `hmCap` of the inputs of the
records assembly at the cut, for matrix units of the neutral algebra. -/
theorem cutUnits_cap (hf : StateMatrixUnits _ _ Rd f) :
    UnitLawCap T (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) := by
  intro extra R o h i p q a c
  obtain ⟨s, hs⟩ := cutReadingB_G_cap pd Rd T R o h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) (.cap o) h a c =
      s • (cutReadingB pd Rd).fibreMor Pl ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigIn_cap
      T R o)).hom ≫
      conjAt20 pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R
          ((physRoles T R).letter (.odd (!o)))) _ (cutL_eq (.odd (!o))) (Palette.capReadX _ _ Rd o) ≫
          (wordZero (cutReadingB pd Rd) (someL (physLetterT T R)) _ (cutSigOut_cap T R o)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hL1 := shapeAt_wordTwo_fst (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigIn_cap T R o) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q)
        (fun _ _ => rfl) a c
  have hR1 := shapeAt_wordTwo_fst (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigIn_cap T R o) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q)
        (fun _ _ => rfl) a c
  have hL2 := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigIn_cap T R o) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd (!o)))) i p
        q) (fun _ _ => rfl) a c
  have hR2 := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigIn_cap T R o) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd (!o)))) i p
        q) (fun _ _ => rfl) a c
  have kM := cut_capM_at (pd := pd) (Rd := Rd) hf o _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))) i p q
  have kO := cut_capO_at (pd := pd) (Rd := Rd) hf o _ (cutL_eq (.odd o)) _ (cutL_eq (.odd (!o))) i p q
  refine ⟨?_, ?_⟩
  · change _ * shapeAt _ _ _ _ 0 a c = _ * shapeAt _ _ _ _ 1 a c
    rw [hR1, hF, hL2]
    exact fibreMor_eq_before (cutReadingB pd Rd) Pl _ s _ _ (conj_word_before _ _ _ _ _ kM) a c
  · change _ * shapeAt _ _ _ _ 0 a c = _ * shapeAt _ _ _ _ 1 a c
    rw [hL1, hF, hR2]
    exact fibreMor_eq_before (cutReadingB pd Rd) Pl _ s _ _ (conj_word_before _ _ _ _ _ kO) a c

end CapField

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
