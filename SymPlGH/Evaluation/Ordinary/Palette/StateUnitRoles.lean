module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXSplit

/-!
# The copy, the counit and the root of the strand as its product and unit

Theorem 17.23 (the cup of `A` is the coproduct of the unit; every COPY is split into its plane binary tree,
using a product of a unit and a coproduct for a cup, and the adjoint for a cap), Lemma 17.7.

In the palette with field lines on states the copy of the strand expands to COPY on the class strand, the counit to
the adjoint of the unit vector and the root to the unit vector. So between right-nested words, regrouped by the
unitors, the copy is the adjoint of the product of the strand (`copy_route`), the counit the adjoint of its unit
(`counit_route`) and the root its unit (`root_route`), each checked in host coordinates. At every reading the copy,
counit and root generators therefore read as the adjoint product, the adjoint unit and the unit of the strand
(`copyRead_eq`, `counitRead_eq`, `rootRead_eq`).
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

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The copy of the strand** as a generator between its right-nested words. -/
def copyGenS : (statePalette P words).Gen (.tensor αA .empty) (.tensor αA (.tensor αA .empty)) :=
  statePaletteGen P words (PalGen.role .copy trivial)

/-- **The counit of the strand** as a generator from its right-nested word. -/
def counitGenS : (statePalette P words).Gen (.tensor αA .empty) .empty :=
  statePaletteGen P words (PalGen.role .counit trivial)

/-- **The root of the strand** as a generator to its right-nested word. -/
def rootGenS : (statePalette P words).Gen .empty (.tensor αA .empty) :=
  statePaletteGen P words (PalGen.role .root trivial)

/-- The copy generator of the strand is the class copy. -/
theorem copyGenS_val :
    (copyGenS P words).1 =
      (classCopy (n := L.order)).submatrix (pu (Fin L.order) (Fin L.order)) (Equiv.prodUnique (Fin L.order) Unit) := by
  change expandGen P words (PalGen.role .copy trivial) = _
  rw [expandGen_eq]
  refine (sandwich_one' _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  rw [read_copy P words trivial]
  change ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
      (copyMatrix (Fin L.order)).submatrix (pu (Fin L.order) (Fin L.order)) (Equiv.prodUnique (Fin L.order) Unit) *
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ =
    (copyMatrix (Fin L.order)).submatrix (pu (Fin L.order) (Fin L.order)) (Equiv.prodUnique (Fin L.order) Unit)
  simp only [one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The counit generator of the strand is the adjoint unit. -/
theorem counitGenS_val :
    (counitGenS P words).1 = (unitMatrix (n := L.order))ᴴ.submatrix id (Equiv.prodUnique (Fin L.order) Unit) := by
  change expandGen P words (PalGen.role .counit trivial) = _
  rw [expandGen_eq]
  refine (sandwich_one' _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  rw [read_counit P words trivial]
  change (1 : Matrix Unit Unit ℂ) * (unitMatrix (n := L.order))ᴴ.submatrix id (Equiv.prodUnique (Fin L.order) Unit) *
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ =
    (unitMatrix (n := L.order))ᴴ.submatrix id (Equiv.prodUnique (Fin L.order) Unit)
  simp only [one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The root generator of the strand is the unit. -/
theorem rootGenS_val :
    (rootGenS P words).1 = (unitMatrix (n := L.order)).submatrix (Equiv.prodUnique (Fin L.order) Unit) id := by
  change expandGen P words (PalGen.role .root trivial) = _
  rw [expandGen_eq]
  refine (sandwich_one' _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  rw [read_root P words trivial]
  change ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      (unitMatrix (n := L.order)).submatrix (Equiv.prodUnique (Fin L.order) Unit) id * (1 : Matrix Unit Unit ℂ)ᴴ =
    (unitMatrix (n := L.order)).submatrix (Equiv.prodUnique (Fin L.order) Unit) id
  simp only [one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **The copy of the strand** as a diagram from the strand to two strands. -/
def copyDiagS : Diagram (statePalette P words).Gen αA (.tensor αA αA) :=
  .comp (.adjoint (.unitR _)) (.comp (.gen (copyGenS P words)) (.tensor (.id _) (.unitR αA)))

/-- **The counit of the strand** as a diagram from the strand. -/
def counitDiagS : Diagram (statePalette P words).Gen αA .empty :=
  .comp (.adjoint (.unitR _)) (.gen (counitGenS P words))

/-- **The root of the strand** as a diagram to the strand. -/
def rootDiagS : Diagram (statePalette P words).Gen .empty αA :=
  .comp (.gen (rootGenS P words)) (.unitR _)

/-- **The copy regrouped by the unitors is the adjoint of COPY's product**, in host coordinates. -/
theorem copy_reshape {n : ℕ} :
    ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodUnique (Fin n) Unit) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)))) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
          (classCopy (n :=
              n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
              (1 : Matrix Unit Unit ℂ))) *
      (ofEquiv (Equiv.prodUnique (Fin n) Unit) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ =
    ((1 : Matrix (Fin n) (Fin n) ℂ) * (classCopy (n :=
        n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ := by
  simp only [one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  ext ⟨a, b⟩ C
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, kroneckerMap_apply, classCopy,
    Matrix.conjTranspose_apply, ite_and]
  by_cases h1 : C = a <;> by_cases h2 : b = a <;> simp_all [eq_comm]

/-- **The counit regrouped by the unitor is the adjoint unit vector**, in host coordinates. -/
theorem counit_reshape {n : ℕ} :
    (1 : Matrix Unit Unit ℂ) * (unitMatrix (n :=
        n))ᴴ.submatrix id (Equiv.prodUnique (Fin n) Unit) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit
        ℂ)) *
        (ofEquiv (Equiv.prodUnique (Fin n) Unit) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ =
      ((1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ))ᴴ := by
  simp only [one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  ext u C
  simp [Matrix.mul_apply, Fintype.sum_prod_type, unitMatrix, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single C (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

/-- **The root regrouped by the unitor is the unit vector**, in host coordinates. -/
theorem root_reshape {n : ℕ} :
    ofEquiv (Equiv.prodUnique (Fin n) Unit) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (unitMatrix (n :=
            n)).submatrix (Equiv.prodUnique (Fin n) Unit) id * (1 : Matrix Unit Unit ℂ)) =
      (1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ) := by
  simp only [one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  ext C u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, unitMatrix]
  rw [Finset.sum_eq_single C (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

/-- The copy diagram reads as the adjoint multiplication. -/
theorem copy_route :
    (statePalette P words).read' (copyDiagS P words) =
      (statePalette P words).read' (.adjoint (.gen (mulAGen P words))) := by
  apply stateExp_injective
  simp only [copyDiagS, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_unitR, stateExp_read'_gen, stateRange_tensor, stateRange_even, stateRange_empty, copyGenS_val,
    mulAGen_val]
  exact copy_reshape

/-- The counit diagram reads as the adjoint unit. -/
theorem counit_route :
    (statePalette P words).read' (counitDiagS P words) =
      (statePalette P words).read' (.adjoint (.gen (unitAGen P words))) := by
  apply stateExp_injective
  simp only [counitDiagS, stateExp_read'_comp, stateExp_read'_adjoint, stateExp_read'_unitR, stateExp_read'_gen,
    stateRange_tensor, stateRange_even, stateRange_empty, counitGenS_val, unitAGen_val]
  exact counit_reshape

/-- The root diagram reads as the unit generator. -/
theorem root_route :
    (statePalette P words).read' (rootDiagS P words) = (statePalette P words).read' (.gen (unitAGen P words)) := by
  apply stateExp_injective
  simp only [rootDiagS, stateExp_read'_comp, stateExp_read'_unitR, stateExp_read'_gen, stateRange_tensor,
    stateRange_even, stateRange_empty, rootGenS_val, unitAGen_val]
  exact root_reshape

/-! ## The copy, the counit and the root at a reading -/

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- The reading of the right-nested word of the strand is the reading of the strand. -/
abbrev strandOneIso : R.w (.tensor αA .empty) ≅ R.w αA :=
  R.e αA .empty ≪≫ whiskerLeftIso (R.w αA) R.e₀ ≪≫ ρ_ (R.w αA)

/-- The adjoint of the one-letter strand isomorphism is its inverse. -/
theorem adjoint_strandOneIso_hom : d.adjoint (strandOneIso P words R).hom = (strandOneIso P words R).inv := by
  simp only [strandOneIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, d.adjoint_comp,
    R.e_unitary, d.adjoint_whiskerLeft, R.e₀_unitary, d.adjoint_rightUnitor, Category.assoc]

/-- **The copy of the strand reads as the adjoint of its product**, between the readings of the right-nested words. -/
theorem copyRead_eq :
    R.G (stateGenH P words (copyGenS P words)) =
      (strandOneIso P words R).hom ≫ d.adjoint (mulReadA P words R) ≫
        (R.w αA ◁ (strandOneIso P words R).inv) ≫ (R.e αA (.tensor αA .empty)).inv := by
  have h := diag_eq_of_read' P words R (copy_route P words)
  simp only [copyDiagS, GeneratedReading.diag] at h
  change d.adjoint (strandOneIso P words R).hom ≫ R.G (stateGenH P words (copyGenS P words)) ≫
      (R.e αA (.tensor αA .empty)).hom ≫ (𝟙 (R.w αA) ⊗ₘ (strandOneIso P words R).hom) ≫ (R.e αA αA).inv =
    d.adjoint (R.G (stateGenH P words (mulAGen P words))) at h
  rw [adjoint_strandOneIso_hom] at h
  have hm : R.G (stateGenH P words (mulAGen P words)) = (R.e αA αA).hom ≫ mulReadA P words R := by
    rw [mulReadA, stateMulA_eq, Iso.hom_inv_id_assoc]
  calc R.G (stateGenH P words (copyGenS P words))
      = (strandOneIso P words R).hom ≫ ((strandOneIso P words R).inv ≫ R.G (stateGenH P words (copyGenS P words)) ≫
          (R.e αA (.tensor αA .empty)).hom ≫ (𝟙 (R.w αA) ⊗ₘ (strandOneIso P words R).hom) ≫ (R.e αA αA).inv) ≫
            (R.e αA αA).hom ≫ (𝟙 (R.w αA) ⊗ₘ (strandOneIso P words R).inv) ≫
              (R.e αA (.tensor αA .empty)).inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
          Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.hom_inv_id_assoc]
    _ = _ := by
        rw [h, hm, d.adjoint_comp, R.e_unitary, Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom]

/-- **The counit of the strand reads as the adjoint of its unit**, from the reading of the right-nested word. -/
theorem counitRead_eq :
    R.G (stateGenH P words (counitGenS P words)) =
      (strandOneIso P words R).hom ≫ d.adjoint (unitReadA P words R) ≫ R.e₀.inv := by
  have h := diag_eq_of_read' P words R (counit_route P words)
  simp only [counitDiagS, GeneratedReading.diag] at h
  change d.adjoint (strandOneIso P words R).hom ≫ R.G (stateGenH P words (counitGenS P words)) =
    d.adjoint (R.G (stateGenH P words (unitAGen P words))) at h
  rw [adjoint_strandOneIso_hom] at h
  have hu : R.G (stateGenH P words (unitAGen P words)) = R.e₀.hom ≫ unitReadA P words R := by
    rw [unitReadA, stateUnitA_eq, Iso.hom_inv_id_assoc]
  calc R.G (stateGenH P words (counitGenS P words))
      = (strandOneIso P words R).hom ≫ ((strandOneIso P words R).inv ≫
          R.G (stateGenH P words (counitGenS P words))) := by rw [Iso.hom_inv_id_assoc]
    _ = _ := by rw [h, hu, d.adjoint_comp, R.e₀_unitary]

/-- **The root of the strand reads as its unit**, to the reading of the right-nested word. -/
theorem rootRead_eq :
    R.G (stateGenH P words (rootGenS P words)) = R.e₀.hom ≫ unitReadA P words R ≫ (strandOneIso P words R).inv := by
  have h := diag_eq_of_read' P words R (root_route P words)
  simp only [rootDiagS, GeneratedReading.diag] at h
  change R.G (stateGenH P words (rootGenS P words)) ≫ (strandOneIso P words R).hom =
    R.G (stateGenH P words (unitAGen P words)) at h
  have hu : R.G (stateGenH P words (unitAGen P words)) = R.e₀.hom ≫ unitReadA P words R := by
    rw [unitReadA, stateUnitA_eq, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← hu, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
