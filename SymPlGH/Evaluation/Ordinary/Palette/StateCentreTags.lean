module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutTags
public import SymPlGH.Evaluation.Ordinary.Palette.GradeFactors

/-!
# The product of the strand and the multiplications by its states

Lemmas 17.8 and 17.19, Lemma 17.16 (the restricted COPY product).
In the palette with field lines on states the strand `A` carries the coordinate COPY of its realized word: its adjoint
is the product of the strand (`stateMulA`) and the vector of ones its unit (`stateUnitA`); through the chart of the
strand they are the product and unit of a copyable basis (`stateMulA_val`, `stateUnitA_val`), so the laws of a special
dagger Frobenius algebra hold between them as matrices (`stateMulA_assoc_val`, `stateMulA_unitL_val`,
`stateMulA_unitR_val`, `stateMulA_frobenius_val`).

Every reading of the palette carries these laws to the read product `mulReadA` and unit `unitReadA` (`mulReadA_assoc`,
`unitReadA_mul`, `mulReadA_unit`, `mulReadA_frobenius`, `mulReadA_frobenius'`). For the multiplications by states of
the strand (`lmulA`, `rmulA`) this gives: they compose as the products of the states (`lmulA_comp`, `rmulA_comp`), left
and right multiplications commute (`lmulA_comm_rmulA`), the unit multiplies as the identity (`lmulA_unit`,
`rmulA_unit`, `unitReadA_lmulA`, `unitReadA_rmulA`), and they are linear in the state. The adjoint of a left
multiplication is the left multiplication by the involution of the state through the left leg of the cup
(`starState`, `lmulA_adjoint`), the adjoint of a right multiplication the right multiplication by the involution
through the right leg (`starStateR`, `rmulA_adjoint`). The two involutions agree when the counit is tracial on states,
which need not hold in a reading: on `M₂(ℂ)` with the form `tr (h aᴴ b)`, `h = diag (4/3, 4)`, the right
multiplication by a projection not commuting with `h` is not self-adjoint (the example after `rmulA_adjoint`).

In a pointed category with finite-dimensional morphism spaces a morphism between read words is determined by its
fibres (`fibreMor_faithful`, `eq_of_fibreMor`). When grade factors of `A` grade the read product (`GradedMulR`) with a
neutral index, the multiplications by neutral states commute with every grade factor (`GradeTagsA.comm_neutral`;
Lemma 17.19: the grade projections commute with the neutral actions).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The product of the strand** in the palette with field lines on states: the adjoint of the coordinate COPY of
its realized word. -/
def stateMulA : (statePalette P words).homSpan (.tensor αA αA) αA :=
  ⟨(statePalette P words).read
      ⟨((copyMatrix (Fin L.order))ᴴ : Mat (lineExtAlph P words).dim (.tensor (.letter ()) (.letter ())) (.letter ())),
        (lineExtAlph P words).adjoint_mem (copy_mem_ext P words)⟩,
    (statePalette P words).gen_mem _⟩

/-- **The unit of the strand** in the palette with field lines on states: the vector of ones of its realized word. -/
def stateUnitA : (statePalette P words).homSpan .empty αA :=
  ⟨(statePalette P words).read
      ⟨(unitMatrix : Mat (lineExtAlph P words).dim .empty (.letter ())), structural_mem_ext P words (unit_mem_s P.tri)⟩,
    (statePalette P words).gen_mem _⟩

/-- The number of coordinates of the strand. -/
abbrev dA : ℕ := stateDim P (some CompiledLetter.even)

/-- The chart of the strand, as a coordinate isometry of its realized word. -/
abbrev chartA : Matrix (Fin (stateDim P (some CompiledLetter.even))) (Index (lineExtAlph P words).dim (.letter ())) ℂ :=
  (stateIota P words (some CompiledLetter.even))ᴴ

omit [Field K] in
/-- If `U * Uᴴ = 1`, then `Uᴴᴴ * Uᴴ = 1`. -/
theorem conjTranspose_conjTranspose_mul_self {m n : Type} [Fintype n] [Fintype m] [DecidableEq m]
    (U : Matrix m n ℂ) (h : U * Uᴴ = 1) : Uᴴᴴ * Uᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact h

omit [Field K] in
/-- If `Uᴴ * U = 1`, then `Uᴴ * Uᴴᴴ = 1`. -/
theorem mul_conjTranspose_conjTranspose {m n : Type} [Fintype n] [Fintype m] [DecidableEq n]
    (U : Matrix m n ℂ) (h : Uᴴ * U = 1) : Uᴴ * Uᴴᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact h

/-- The chart of the strand is an isometry. -/
theorem chartA_iso : (chartA P words)ᴴ * chartA P words = 1 :=
  conjTranspose_conjTranspose_mul_self _ (ofEquiv_mul_adj_self _)

/-- The chart of the strand is a coisometry. -/
theorem chartA_proj : chartA P words * (chartA P words)ᴴ = 1 :=
  mul_conjTranspose_conjTranspose _ (stateIota_iso P words (some CompiledLetter.even))

/-- The strand multiplication is the basis multiplication of its chart. -/
theorem stateMulA_val : (stateMulA P words).1 = basisMul (chartA P words) := by
  have h : (chartA P words)ᴴ = stateIota P words (some CompiledLetter.even) := Matrix.conjTranspose_conjTranspose _
  unfold basisMul
  rw [h]
  rfl

/-- The strand unit is the basis unit of its chart. -/
theorem stateUnitA_val : (stateUnitA P words).1 = basisUnit (chartA P words) := by
  unfold basisUnit
  exact Matrix.mul_one _

omit [Field K] in
/-- The matrix of `e.symm` times the matrix of `e` is the identity. -/
theorem ofEquiv_symm_mul_self {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    ofEquiv e.symm * ofEquiv e = 1 := by
  rw [← ofEquiv_adj]
  exact ofEquiv_adj_mul_self e

/-- **The product of the strand is associative** in the palette. -/
theorem stateMulA_assoc_val :
    (stateMulA P words).1 * ((stateMulA P words).1 ⊗ₖ (1 : Mat (statePalette P words).dim αA αA)) =
      (stateMulA P words).1 * ((1 : Mat (statePalette P words).dim αA αA) ⊗ₖ (stateMulA P words).1) *
        ofEquiv (Equiv.prodAssoc (Index (statePalette P words).dim αA) (Index (statePalette P words).dim αA)
          (Index (statePalette P words).dim αA)) := by
  have h := basisMul_assoc (chartA_iso P words)
  rw [chartA_proj] at h
  rw [stateMulA_val]
  exact h

/-- **The unit of the strand is a left unit of its product** in the palette. -/
theorem stateMulA_unitL_val :
    (stateMulA P words).1 * ((stateUnitA P words).1 ⊗ₖ (1 : Mat (statePalette P words).dim αA αA)) =
      ofEquiv (Equiv.uniqueProd (Index (statePalette P words).dim αA) Unit) := by
  have h := basisMul_unit_left (chartA_iso P words)
  rw [chartA_proj] at h
  rw [stateMulA_val, stateUnitA_val]
  calc _ = basisMul (chartA P words) * (basisUnit (chartA P words) ⊗ₖ (1 : Matrix (Fin (dA P)) (Fin (dA P)) ℂ)) *
          (ofEquiv (Equiv.uniqueProd (Fin (dA P)) Unit).symm * ofEquiv (Equiv.uniqueProd (Fin (dA P)) Unit)) := by
        rw [ofEquiv_symm_mul_self, Matrix.mul_one]; rfl
    _ = _ := by rw [← Matrix.mul_assoc]; exact (congrArg (· * _) h).trans (Matrix.one_mul _)

/-- **The unit of the strand is a right unit of its product** in the palette. -/
theorem stateMulA_unitR_val :
    (stateMulA P words).1 * ((1 : Mat (statePalette P words).dim αA αA) ⊗ₖ (stateUnitA P words).1) =
      ofEquiv (Equiv.prodUnique (Index (statePalette P words).dim αA) Unit) := by
  have h := basisMul_unit_right (chartA_iso P words)
  rw [chartA_proj] at h
  rw [stateMulA_val, stateUnitA_val]
  calc _ = basisMul (chartA P words) * ((1 : Matrix (Fin (dA P)) (Fin (dA P)) ℂ) ⊗ₖ basisUnit (chartA P words)) *
          (ofEquiv (Equiv.prodUnique (Fin (dA P)) Unit).symm * ofEquiv (Equiv.prodUnique (Fin (dA P)) Unit)) := by
        rw [ofEquiv_symm_mul_self, Matrix.mul_one]; rfl
    _ = _ := by rw [← Matrix.mul_assoc]; exact (congrArg (· * _) h).trans (Matrix.one_mul _)

/-- **The Frobenius law of the product of the strand** in the palette. -/
theorem stateMulA_frobenius_val :
    ((stateMulA P words).1 ⊗ₖ (1 : Mat (statePalette P words).dim αA αA)) *
        ofEquiv (Equiv.prodAssoc (Index (statePalette P words).dim αA) (Index (statePalette P words).dim αA)
          (Index (statePalette P words).dim αA)).symm *
        ((1 : Mat (statePalette P words).dim αA αA) ⊗ₖ ((stateMulA P words).1)ᴴ) =
      ((stateMulA P words).1)ᴴ * (stateMulA P words).1 := by
  have h := basisMul_frobenius (chartA_iso P words)
  rw [chartA_proj] at h
  rw [stateMulA_val]
  exact h

/-! ## Maps of the palette from composites, tensors and structural maps -/

section Maps

variable {X Y Z X' Y' : Word (PLetter L.period)}

/-- The composite of two maps of the palette. -/
abbrev hcomp (f : (statePalette P words).homSpan X Y) (g : (statePalette P words).homSpan Y Z) :
    (statePalette P words).homSpan X Z :=
  ⟨g.1 * f.1, (statePalette P words).comp_mem f.2 g.2⟩

/-- The tensor product of two maps of the palette. -/
abbrev htens (f : (statePalette P words).homSpan X X') (g : (statePalette P words).homSpan Y Y') :
    (statePalette P words).homSpan (.tensor X Y) (.tensor X' Y') :=
  ⟨f.1 ⊗ₖ g.1, (statePalette P words).tensor_mem f.2 g.2⟩

/-- The identity map of the palette. -/
abbrev hid (X : Word (PLetter L.period)) : (statePalette P words).homSpan X X :=
  ⟨1, (statePalette P words).one_mem X⟩

/-- The associator of the palette. -/
abbrev hassoc (X Y Z : Word (PLetter L.period)) :
    (statePalette P words).homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) :=
  ⟨ofEquiv (Equiv.prodAssoc (Index (statePalette P words).dim X) (Index (statePalette P words).dim Y)
    (Index (statePalette P words).dim Z)), (statePalette P words).read_mem (.assoc X Y Z)⟩

/-- The left unitor of the palette. -/
abbrev hunitL (X : Word (PLetter L.period)) : (statePalette P words).homSpan (.tensor .empty X) X :=
  ⟨ofEquiv (Equiv.uniqueProd (Index (statePalette P words).dim X) Unit), (statePalette P words).read_mem (.unitL X)⟩

/-- The right unitor of the palette. -/
abbrev hunitR (X : Word (PLetter L.period)) : (statePalette P words).homSpan (.tensor X .empty) X :=
  ⟨ofEquiv (Equiv.prodUnique (Index (statePalette P words).dim X) Unit), (statePalette P words).read_mem (.unitR X)⟩

/-- The adjoint of a map of the palette. -/
abbrev hadjoint {X Y : Word (PLetter L.period)} (f : (statePalette P words).homSpan X Y) :
    (statePalette P words).homSpan Y X :=
  ⟨f.1ᴴ, (statePalette P words).adjoint_mem f.2⟩

end Maps

/-! ## The product of the strand in a reading -/

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The product of the strand, read.** -/
def mulReadA : R.w αA ⊗ R.w αA ⟶ R.w αA := (R.e αA αA).inv ≫ R.G (stateMulA P words)

/-- **The unit of the strand, read.** -/
def unitReadA : 𝟙_ Q ⟶ R.w αA := R.e₀.inv ≫ R.G (stateUnitA P words)

/-- **The read product of the strand is associative.** -/
theorem mulReadA_assoc :
    (mulReadA P words R ▷ R.w αA) ≫ mulReadA P words R =
      (α_ _ _ _).hom ≫ (R.w αA ◁ mulReadA P words R) ≫ mulReadA P words R := by
  have h := congrArg R.G (Subtype.ext (stateMulA_assoc_val P words) :
    hcomp P words (htens P words (stateMulA P words) (hid P words αA)) (stateMulA P words) =
      hcomp P words (hassoc P words αA αA αA)
        (hcomp P words (htens P words (hid P words αA) (stateMulA P words)) (stateMulA P words)))
  rw [R.G_comp, R.G_comp, R.G_comp, R.G_tensor, R.G_tensor, R.G_one, R.G_assoc] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  have h' := (cancel_epi (R.e (.tensor αA αA) αA).hom).1 h
  unfold mulReadA
  rw [comp_whiskerRight, Category.assoc, ← tensorHom_id (R.G (stateMulA P words)), h', ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, id_tensorHom, whiskerLeft_comp, Category.assoc]

/-- **The read unit of the strand is a left unit of the read product.** -/
theorem unitReadA_mul : (unitReadA P words R ▷ R.w αA) ≫ mulReadA P words R = (λ_ _).hom := by
  have h := congrArg R.G (Subtype.ext (stateMulA_unitL_val P words) :
    hcomp P words (htens P words (stateUnitA P words) (hid P words αA)) (stateMulA P words) = hunitL P words αA)
  rw [R.G_comp, R.G_tensor, R.G_one, R.G_unitL] at h
  simp only [Category.assoc] at h
  have h' := (cancel_epi (R.e .empty αA).hom).1 h
  unfold mulReadA unitReadA
  rw [comp_whiskerRight, Category.assoc, ← tensorHom_id (R.G (stateUnitA P words)), h', ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- **The read unit of the strand is a right unit of the read product.** -/
theorem mulReadA_unit : (R.w αA ◁ unitReadA P words R) ≫ mulReadA P words R = (ρ_ _).hom := by
  have h := congrArg R.G (Subtype.ext (stateMulA_unitR_val P words) :
    hcomp P words (htens P words (hid P words αA) (stateUnitA P words)) (stateMulA P words) = hunitR P words αA)
  rw [R.G_comp, R.G_tensor, R.G_one, R.G_unitR] at h
  simp only [Category.assoc] at h
  have h' := (cancel_epi (R.e αA .empty).hom).1 h
  unfold mulReadA unitReadA
  rw [whiskerLeft_comp, Category.assoc, ← id_tensorHom _ (R.G (stateUnitA P words)), h', ← whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- The adjoint of the inverse tensor comparison of a reading is the comparison. -/
theorem adjoint_e_inv (X Y : Word (PLetter L.period)) : d.adjoint (R.e X Y).inv = (R.e X Y).hom := by
  rw [← R.e_unitary, d.adjoint_adjoint]

/-- **The Frobenius law of the read product of the strand.** -/
theorem mulReadA_frobenius :
    (R.w αA ◁ d.adjoint (mulReadA P words R)) ≫ (α_ _ _ _).inv ≫ (mulReadA P words R ▷ R.w αA) =
      mulReadA P words R ≫ d.adjoint (mulReadA P words R) := by
  have hv : ((stateMulA P words).1 ⊗ₖ (1 : Mat (statePalette P words).dim αA αA)) *
      ((ofEquiv (Equiv.prodAssoc (Index (statePalette P words).dim αA) (Index (statePalette P words).dim αA)
        (Index (statePalette P words).dim αA)))ᴴ *
        ((1 : Mat (statePalette P words).dim αA αA) ⊗ₖ ((stateMulA P words).1)ᴴ)) =
      ((stateMulA P words).1)ᴴ * (stateMulA P words).1 := by
    rw [ofEquiv_adj, ← Matrix.mul_assoc]
    exact stateMulA_frobenius_val P words
  have h := congrArg R.G (Subtype.ext hv :
    hcomp P words (hcomp P words (htens P words (hid P words αA) (hadjoint P words (stateMulA P words)))
        (hadjoint P words (hassoc P words αA αA αA))) (htens P words (stateMulA P words) (hid P words αA)) =
      hcomp P words (stateMulA P words) (hadjoint P words (stateMulA P words)))
  rw [R.G_comp, R.G_comp, R.G_comp, R.G_tensor, R.G_tensor, R.G_one, R.G_adjoint, R.G_adjoint, R.G_assoc] at h
  simp only [d.adjoint_comp, adjoint_e_inv, R.e_unitary, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom, tensorHom_id] at h
  unfold mulReadA
  rw [d.adjoint_comp, adjoint_e_inv]
  calc _ = (R.e αA αA).inv ≫ ((R.e αA αA).hom ≫ (R.w αA ◁ d.adjoint (R.G (stateMulA P words))) ≫
        (R.w αA ◁ (R.e αA αA).hom) ≫ (α_ _ _ _).inv ≫ ((R.e αA αA).inv ▷ R.w αA) ≫
        (R.G (stateMulA P words) ▷ R.w αA) ≫ (R.e αA αA).inv) ≫ (R.e αA αA).hom := by
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id]
    _ = _ := by rw [h]; simp only [Category.assoc]

/-! ## Multiplications by states of the strand -/

/-- **Left multiplication by a state of the strand.** -/
def lmulA (z : 𝟙_ Q ⟶ R.w αA) : R.w αA ⟶ R.w αA := (λ_ _).inv ≫ (z ▷ R.w αA) ≫ mulReadA P words R

/-- **Right multiplication by a state of the strand.** -/
def rmulA (z : 𝟙_ Q ⟶ R.w αA) : R.w αA ⟶ R.w αA := (ρ_ _).inv ≫ (R.w αA ◁ z) ≫ mulReadA P words R

/-- **The product of two states of the strand.** -/
def prodStates (z z' : 𝟙_ Q ⟶ R.w αA) : 𝟙_ Q ⟶ R.w αA := (λ_ (𝟙_ Q)).inv ≫ (z ⊗ₘ z') ≫ mulReadA P words R

/-- The multiplication read on the strand is associative. -/
theorem mulReadA_assoc' :
    (R.w αA ◁ mulReadA P words R) ≫ mulReadA P words R =
      (α_ _ _ _).inv ≫ (mulReadA P words R ▷ R.w αA) ≫ mulReadA P words R := by
  rw [mulReadA_assoc, Iso.inv_hom_id_assoc]

/-- **Left multiplications compose as the reversed product of the states.** -/
theorem lmulA_comp (z z' : 𝟙_ Q ⟶ R.w αA) :
    lmulA P words R z ≫ lmulA P words R z' = lmulA P words R (prodStates P words R z' z) := by
  unfold lmulA prodStates
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, mulReadA_assoc', tensorHom_def']
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- **Right multiplications compose as the product of the states.** -/
theorem rmulA_comp (z z' : 𝟙_ Q ⟶ R.w αA) :
    rmulA P words R z ≫ rmulA P words R z' = rmulA P words R (prodStates P words R z z') := by
  unfold rmulA prodStates
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, mulReadA_assoc, MonoidalCategory.tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- **Left and right multiplications commute.** -/
theorem lmulA_comm_rmulA (z z' : 𝟙_ Q ⟶ R.w αA) :
    lmulA P words R z ≫ rmulA P words R z' = rmulA P words R z' ≫ lmulA P words R z := by
  unfold lmulA rmulA
  simp only [Category.assoc]
  conv_lhs => rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc]
  conv_rhs => rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, mulReadA_assoc']
  monoidal

/-- **The read unit multiplies as the identity on the left.** -/
theorem lmulA_unit : lmulA P words R (unitReadA P words R) = 𝟙 _ := by
  unfold lmulA
  rw [unitReadA_mul, Iso.inv_hom_id]

/-- **The read unit multiplies as the identity on the right.** -/
theorem rmulA_unit : rmulA P words R (unitReadA P words R) = 𝟙 _ := by
  unfold rmulA
  rw [mulReadA_unit, Iso.inv_hom_id]

/-- **A state is the unit multiplied on the left by it.** -/
theorem unitReadA_lmulA (z : 𝟙_ Q ⟶ R.w αA) : unitReadA P words R ≫ lmulA P words R z = z := by
  unfold lmulA
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, mulReadA_unit]
  monoidal

/-- **A state is the unit multiplied on the right by it.** -/
theorem unitReadA_rmulA (z : 𝟙_ Q ⟶ R.w αA) : unitReadA P words R ≫ rmulA P words R z = z := by
  unfold rmulA
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, unitReadA_mul]
  monoidal

/-- **The mirrored Frobenius law of the read product**, the adjoint of `mulReadA_frobenius`. -/
theorem mulReadA_frobenius' :
    (d.adjoint (mulReadA P words R) ▷ R.w αA) ≫ (α_ _ _ _).hom ≫ (R.w αA ◁ mulReadA P words R) =
      mulReadA P words R ≫ d.adjoint (mulReadA P words R) := by
  have h := congrArg (fun f => d.adjoint f) (mulReadA_frobenius P words R)
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint] at h
  rw [← h, ← d.adjoint_associator, d.adjoint_adjoint, Category.assoc]

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- The adjoint of the inverse left unitor is the left unitor. -/
theorem adjoint_leftUnitor_inv' (X : Q) : d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- The adjoint of the inverse right unitor is the right unitor. -/
theorem adjoint_rightUnitor_inv' (X : Q) : d.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]

/-- **The involution of a state of the strand** through the left of the cup. -/
def starState (z : 𝟙_ Q ⟶ R.w αA) : 𝟙_ Q ⟶ R.w αA :=
  unitReadA P words R ≫ d.adjoint (mulReadA P words R) ≫ (d.adjoint z ▷ R.w αA) ≫ (λ_ _).hom

/-- **The involution of a state of the strand** through the right of the cup. -/
def starStateR (z : 𝟙_ Q ⟶ R.w αA) : 𝟙_ Q ⟶ R.w αA :=
  unitReadA P words R ≫ d.adjoint (mulReadA P words R) ≫ (R.w αA ◁ d.adjoint z) ≫ (ρ_ _).hom

/-- **The adjoint of a left multiplication is the left multiplication by the involution.** -/
theorem lmulA_adjoint (z : 𝟙_ Q ⟶ R.w αA) :
    d.adjoint (lmulA P words R z) = lmulA P words R (starState P words R z) := by
  have T : ((d.adjoint z ▷ R.w αA) ▷ R.w αA) ≫ ((λ_ (R.w αA)).hom ▷ R.w αA) ≫ mulReadA P words R =
      (α_ _ _ _).hom ≫ (R.w αA ◁ mulReadA P words R) ≫ (d.adjoint z ▷ R.w αA) ≫ (λ_ _).hom := by
    rw [whisker_exchange_assoc, leftUnitor_naturality]
    monoidal
  unfold lmulA starState
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, adjoint_leftUnitor_inv']
  simp only [comp_whiskerRight, Category.assoc]
  rw [T, reassoc_of% (mulReadA_frobenius' P words R), reassoc_of% (unitReadA_mul P words R),
    Iso.inv_hom_id_assoc]

/-- **The adjoint of a right multiplication is the right multiplication by the involution.** -/
theorem rmulA_adjoint (z : 𝟙_ Q ⟶ R.w αA) :
    d.adjoint (rmulA P words R z) = rmulA P words R (starStateR P words R z) := by
  have T : (R.w αA ◁ (R.w αA ◁ d.adjoint z)) ≫ (R.w αA ◁ (ρ_ (R.w αA)).hom) ≫ mulReadA P words R =
      (α_ _ _ _).inv ≫ (mulReadA P words R ▷ R.w αA) ≫ (R.w αA ◁ d.adjoint z) ≫ (ρ_ _).hom := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
    monoidal
  unfold rmulA starStateR
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, adjoint_rightUnitor_inv']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [T, reassoc_of% (mulReadA_frobenius P words R), reassoc_of% (mulReadA_unit P words R),
    Iso.inv_hom_id_assoc]

/-- **A special dagger Frobenius algebra whose two involutions differ**: matrix multiplication on `M₂(ℂ)` with the
inner product `⟨a, b⟩ = tr (h aᴴ b)`, `h = diag (4/3, 4)`. The weights satisfy `Σ_j 1/h_j = 1`, which makes the
algebra special, the left multiplications have adjoints `L_aᴴ = L_{aᴴ}`, and the right multiplications
`R_aᴴ = R_{h aᴴ h⁻¹}`. The projection `P = ½ [[1, 1], [1, 1]]` (`P = Pᴴ = P²`) does not commute with `h`, so its
right multiplication is not self-adjoint: the involutions through the two legs of the cup differ. -/
example :
    let h : Matrix (Fin 2) (Fin 2) ℂ := !![4 / 3, 0; 0, 4]
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
    (1 / h 0 0 + 1 / h 1 1 = 1) ∧ Pᴴ = P ∧ P * P = P ∧ h * P ≠ P * h := by
  intro h P
  refine ⟨?_, ?_, ?_, fun hc => ?_⟩
  · simp only [h, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · have h01 := congrFun (congrFun hc 0) 1
    simp [h, P, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01

/-- Left multiplication is additive in the state. -/
theorem lmulA_add (z z' : 𝟙_ Q ⟶ R.w αA) :
    lmulA P words R (z + z') = lmulA P words R z + lmulA P words R z' := by
  unfold lmulA
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

/-- Left multiplication is homogeneous in the state. -/
theorem lmulA_smul (c : ℂ) (z : 𝟙_ Q ⟶ R.w αA) : lmulA P words R (c • z) = c • lmulA P words R z := by
  unfold lmulA
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- Right multiplication is additive in the state. -/
theorem rmulA_add (z z' : 𝟙_ Q ⟶ R.w αA) :
    rmulA P words R (z + z') = rmulA P words R z + rmulA P words R z' := by
  unfold rmulA
  rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]

/-- Right multiplication is homogeneous in the state. -/
theorem rmulA_smul (c : ℂ) (z : 𝟙_ Q ⟶ R.w αA) : rmulA P words R (c • z) = c • rmulA P words R z := by
  unfold rmulA
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-! ## Fibres, the graded product and the neutral states -/

/-- **The product of the strand is graded by a family of endomorphisms**: the product of the ranges of the members of
indices `h` and `k` lies in the range of the member of index `mulIdx h k`. -/
def GradedMulR {D : ℕ} (gr : Fin D → (R.w αA ⟶ R.w αA)) (mulIdx : Fin D → Fin D → Fin D) : Prop :=
  ∀ h k, (gr h ⊗ₘ gr k) ≫ mulReadA P words R ≫ gr (mulIdx h k) = (gr h ⊗ₘ gr k) ≫ mulReadA P words R

section Fibres

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab)

/-- **Multiplications by neutral states commute with the grade factors** (Lemma 17.19: the grade projections commute
with the neutral actions): for grade factors grading the product with a neutral index `t₀`, a state in the range of
the factor of `t₀` multiplies every range of a grade factor into itself. -/
theorem GradeFactorsA.comm_neutral {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)}
    (HG : GradeFactorsA P words R gr) {mulIdx : Fin D → Fin D → Fin D}
    (hmul : GradedMulR P words R gr mulIdx) {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    {z : 𝟙_ Q ⟶ R.w αA} (hz : z ≫ gr t₀ = z) (t : Fin D) :
    gr t ≫ lmulA P words R z = lmulA P words R z ≫ gr t ∧
      gr t ≫ rmulA P words R z = rmulA P words R z ≫ gr t := by
  have gl : ∀ k, (gr t₀ ⊗ₘ gr k) ≫ mulReadA P words R ≫ gr t =
      if k = t then (gr t₀ ⊗ₘ gr k) ≫ mulReadA P words R else 0 := by
    intro k
    have h := hmul t₀ k
    rw [hl k] at h
    split_ifs with hk
    · subst hk
      exact h
    · rw [← Category.assoc, ← h, Category.assoc, Category.assoc, HG.orth k t hk, Limits.comp_zero,
        Limits.comp_zero]
  have gr' : ∀ k, (gr k ⊗ₘ gr t₀) ≫ mulReadA P words R ≫ gr t =
      if k = t then (gr k ⊗ₘ gr t₀) ≫ mulReadA P words R else 0 := by
    intro k
    have h := hmul k t₀
    rw [hr k] at h
    split_ifs with hk
    · subst hk
      exact h
    · rw [← Category.assoc, ← h, Category.assoc, Category.assoc, HG.orth k t hk, Limits.comp_zero,
        Limits.comp_zero]
  have tot : ∑ k, gr k = 𝟙 (R.w αA) := HG.total
  constructor
  · have e1 : lmulA P words R z ≫ gr t =
        ∑ k, (λ_ _).inv ≫ (z ▷ R.w αA) ≫ (gr t₀ ⊗ₘ gr k) ≫ mulReadA P words R ≫ gr t := by
      unfold lmulA
      conv_lhs => rw [← hz, ← Category.id_comp (mulReadA P words R), ← MonoidalCategory.whiskerLeft_id, ← tot,
        whiskerLeft_sum]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, comp_whiskerRight, Category.assoc,
        MonoidalCategory.tensorHom_def]
    have e2 : gr t ≫ lmulA P words R z =
        (λ_ _).inv ≫ (z ▷ R.w αA) ≫ (gr t₀ ⊗ₘ gr t) ≫ mulReadA P words R := by
      unfold lmulA
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
      conv_lhs => rw [← hz]
      simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.tensorHom_def]
    rw [e1, e2, Finset.sum_eq_single t (fun k _ hk => by rw [gl k]; simp [hk])
      (fun h => absurd (Finset.mem_univ t) h), gl t]
    simp
  · have e1 : rmulA P words R z ≫ gr t =
        ∑ k, (ρ_ _).inv ≫ (R.w αA ◁ z) ≫ (gr k ⊗ₘ gr t₀) ≫ mulReadA P words R ≫ gr t := by
      unfold rmulA
      conv_lhs => rw [← hz, ← Category.id_comp (mulReadA P words R), ← id_whiskerRight, ← tot, sum_whiskerRight]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        MonoidalCategory.tensorHom_def']
    have e2 : gr t ≫ rmulA P words R z =
        (ρ_ _).inv ≫ (R.w αA ◁ z) ≫ (gr t ⊗ₘ gr t₀) ≫ mulReadA P words R := by
      unfold rmulA
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
      conv_lhs => rw [← hz]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.tensorHom_def']
    rw [e1, e2, Finset.sum_eq_single t (fun k _ hk => by rw [gr' k]; simp [hk])
      (fun h => absurd (Finset.mem_univ t) h), gr' t]
    simp

/-- The same with grade factors carrying label supports. -/
theorem GradeTagsA.comm_neutral {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} {shift : Fin D → Lab → Lab}
    (HG : GradeTagsA P words R Pl gr shift) {mulIdx : Fin D → Fin D → Fin D}
    (hmul : GradedMulR P words R gr mulIdx) {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
    {z : 𝟙_ Q ⟶ R.w αA} (hz : z ≫ gr t₀ = z) (t : Fin D) :
    gr t ≫ lmulA P words R z = lmulA P words R z ≫ gr t ∧
      gr t ≫ rmulA P words R z = rmulA P words R z ≫ gr t :=
  GradeFactorsA.comm_neutral (HG := HG.factors) (D := D) (gr := gr) (mulIdx := mulIdx) (hmul := hmul) (t₀ := t₀)
      (hl := hl) (hr := hr) (z := z) (hz := hz) (t := t) (P := P) (R := R) (words := words)

end Fibres

end SymPlGH.Evaluation.Ordinary.Palette
