module

public import SymPlGH.Evaluation.Ordinary.Palette.StateProductCode
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeCut
public import SymPlGH.Evaluation.Symmetric.ReadingTensorPoints

/-!
# The product points of the record code letter

See Lemma 17.19. The record code is `𝒞 = K ⊗ Z ⊗ Z`. The points
`p_g ⊗ z_i ⊗ z_j` with unit constraints are orthonormal and complete by tensoring the two orthogonal sum
decompositions of the unit copies. The hexagon moves the three factors past a letter in succession; on a point each
move is literal, so the composite is literal, and the same argument with the other code as letter gives the
self-exchange. To copy, apply the three coproducts and use these passages to group the first and second copies in
order; the tensor of the three counits reads each point as `1`.

* The crossing of the code letter past a letter is the passage of the code past the letter (`stateLetterCross_code`):
  the cabled crossing of the pair absorbs the code projection on the chart of the code letter. So opened points of the
  code letter passing the passages of the code pass the crossings of the code letter (`code_pointPasses`).
* The reading of the cabled crossing of a tensor past a word is the cabled passage of the crossings of the two factors
  (`crossRead_tensor_left`), and that of a letter past a tensor the cabled passage past the two factors
  (`crossRead_tensor_right`). Hence a tensor point passes the crossing of a tensor when each factor passes its crossing,
  a point of a letter passes the crossing past a tensor when it passes the crossing past each factor
  (`crossRead_passes_tensor_left`, `crossRead_passes_tensor_right`), and the exchange of the middle factors of two
  tensors exchanges the middle points of a tensor of tensor points (`tensorPoint_midSwap`). The copy and the counit of
  the record code letter act on tensor points through the copies and counits of the factors
  (`tensorPoint_copyDiag`, `tensorPoint_counitDiag`).
* The expanded code maps of the record are the readings of the enlarged diagrams between the range projections
  (`expandKY_eq`, `expandKK_eq`, `expandCopy_eq`, `expandCounit_eq`, by `compress_sandwich`), the range projection at
  the code letter being the reading of `1 ⊗ Π ⊗ Π` (`projK_eq`).
* The product points (`productPoints`): for complete orthonormal opened points `p_g` of the code letter and
  orthonormal points `z_i` of the strand in the range of `Π` summing to `Π`, the tensor points `p_g ⊗ (z_i ⊗ z_j)` lie
  in the range of the record chart, are orthonormal and sum to its range projection (`productPoints_projK`,
  `productPoints_orth`, `productPoints_sumK`). When the `p_g` pass the passages of the code, are copied by its coproduct
  and read one by its counit, and the `z_i` pass the crossing of the strand past every letter, are copied by the
  coproduct of the centre code up to one scalar and read by the adjoint unit of the strand up to one scalar, the code
  maps of the record normalized by the inverse squares of the two scalars are literal at the points of the record code
  letter given by the product points (`recordZ_opsLiteral_of_points`).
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
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal CodeOps OpsLiteral)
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

/-! ## The crossing of the code letter -/

variable (P words) in
/-- **The crossing of the code letter past a letter is the passage of the code past the letter**: the cabled crossing
of the pair absorbs the code projection on the chart of the code letter. -/
theorem stateLetterCross_code (b : PLetter L.period) :
    stateLetterCross P words none b = stateCodePassage P words (.letter b) := by
  apply Subtype.ext
  let CX : Matrix (Index (lineExtAlph P words).dim (rL P words (.tensor κ (.letter b))))
      (Index (stateDim P) (.tensor κ (.letter b))) ℂ := stateChartL P words (.tensor κ (.letter b))
  let CY : Matrix (Index (lineExtAlph P words).dim (rL P words (.tensor (.letter b) κ)))
      (Index (stateDim P) (.tensor (.letter b) κ)) ℂ := stateChartL P words (.tensor (.letter b) κ)
  let Kc : Matrix (Index (lineExtAlph P words).dim (rL P words (.tensor κ (.letter b))))
      (Index (lineExtAlph P words).dim (rL P words (.tensor κ (.letter b)))) ℂ :=
    (liftCodeOpeningInput L P.hdiag P.scale P.frt).code ⊗ₖ
      (1 : Matrix (Index (lineExtAlph P words).dim (rL P words (.letter b)))
        (Index (lineExtAlph P words).dim (rL P words (.letter b))) ℂ)
  let C : Matrix (Index (lineExtAlph P words).dim (rL P words (.tensor (.letter b) κ)))
      (Index (lineExtAlph P words).dim (rL P words (.tensor κ (.letter b)))) ℂ :=
    (liftTypedFamily L P.hdiag P.scale P.frt).passage.c Structural.pair (rL P words (.letter b))
  let S : Matrix (Index (lineExtAlph P words).dim (rL P words (.tensor (.letter b) κ)))
      (Index (lineExtAlph P words).dim (rL P words (.tensor κ (.letter b)))) ℂ := stateCodePassMat P words (.letter b)
  have e : S = C * Kc :=
    codePassK_eq (liftTypedFamily L P.hdiag P.scale P.frt) (liftCodeOpeningInput L P.hdiag P.scale P.frt)
      (rL P words (.letter b))
  have hc0 : codePK P.atoms * codeIso P.atoms = codeIso P.atoms := by
    rw [codePK, Matrix.mul_assoc, codeIso_isometry, Matrix.mul_one]
  have hc : Kc * CX = CX := by
    change (codePK P.atoms ⊗ₖ (1 : Matrix (Index (lineExtAlph P words).dim (letterWordL P b))
        (Index (lineExtAlph P words).dim (letterWordL P b)) ℂ)) * (codeIso P.atoms ⊗ₖ stateIota P words b) =
      codeIso P.atoms ⊗ₖ stateIota P words b
    rw [← Matrix.mul_kronecker_mul, hc0, Matrix.one_mul]
  show CYᴴ * C * CX = CYᴴ * S * CX
  rw [e, Matrix.mul_assoc CYᴴ (C * Kc) CX, Matrix.mul_assoc C Kc CX, hc, ← Matrix.mul_assoc]

/-! ## Crossings on tensor points -/

section Crossings

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))
  (Pz : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even : PLetter L.period))
    (Word.letter (some CompiledLetter.even : PLetter L.period)))

/-- **The reading of the cabled crossing of two words.** -/
abbrev crossRead (X Y : Word (PLetter L.period)) : R.w (.tensor X Y) ⟶ R.w (.tensor Y X) :=
  R.diag (recordGenMapX P words Pz) (crossDiag X Y)

/-- The reading of the cabled crossing of two words, between the tensors of their readings. -/
abbrev crossOf (X Y : Word (PLetter L.period)) : R.w X ⊗ R.w Y ⟶ R.w Y ⊗ R.w X :=
  (R.e X Y).inv ≫ crossRead R Pz X Y ≫ (R.e Y X).hom

/-- **The range projection of the record chart at the code letter**, as a diagram: `1 ⊗ Π ⊗ Π`. -/
def projDiag : Diagram (RecordGenX L.period words) κAA κAA :=
  .tensor (.id κ) (.tensor (.gen .proj) (.gen .proj))

/-- **The crossing of a tensor past a word reads as the cabled passage of the crossings of its factors.** -/
theorem crossRead_tensor_left (X₁ X₂ Y : Word (PLetter L.period)) :
    (R.e (.tensor X₁ X₂) Y).inv ≫ crossRead R Pz (.tensor X₁ X₂) Y ≫ (R.e Y (.tensor X₁ X₂)).hom =
      ((R.e X₁ X₂).hom ▷ R.w Y) ≫ cabledPassage (crossOf R Pz X₁ Y) (crossOf R Pz X₂ Y) ≫
        (R.w Y ◁ (R.e X₁ X₂).inv) := by
  simp only [crossRead, crossOf, crossDiag, cabledPassage, GeneratedReading.diag, d.adjoint_comp,
    d.adjoint_whiskerLeft, d.adjoint_whiskerRight, R.e_unitary, R.adjoint_e_inv, d.adjoint_associator,
    id_tensorHom, tensorHom_id, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The crossing of a letter past a tensor reads as the cabled passage past the factors.** -/
theorem crossRead_tensor_right (a : PLetter L.period) (Y₁ Y₂ : Word (PLetter L.period)) :
    (R.e (.letter a) (.tensor Y₁ Y₂)).inv ≫ crossRead R Pz (.letter a) (.tensor Y₁ Y₂) ≫
        (R.e (.tensor Y₁ Y₂) (.letter a)).hom =
      (R.w (.letter a) ◁ (R.e Y₁ Y₂).hom) ≫
        cabledPassage₂ (crossOf R Pz (.letter a) Y₁) (crossOf R Pz (.letter a) Y₂) ≫
          ((R.e Y₁ Y₂).inv ▷ R.w (.letter a)) := by
  simp only [crossRead, crossOf, crossDiag, crossDiagL, cabledPassage₂, GeneratedReading.diag, d.adjoint_comp,
    d.adjoint_whiskerLeft, d.adjoint_whiskerRight, R.e_unitary, R.adjoint_e_inv, d.adjoint_associator,
    id_tensorHom, tensorHom_id, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

variable {R Pz}

/-- **A tensor point passes the crossing of a tensor past a word** when each factor passes the crossing of its word. -/
theorem crossRead_passes_tensor_left {X₁ X₂ Y : Word (PLetter L.period)} {p : 𝟙_ Q ⟶ R.w X₁}
    {q : 𝟙_ Q ⟶ R.w X₂} (hp : R.PointPasses p (crossRead R Pz X₁ Y))
    (hq : R.PointPasses q (crossRead R Pz X₂ Y)) :
    R.PointPasses (R.tensorPoint p q) (crossRead R Pz (.tensor X₁ X₂) Y) := by
  have hp' : (p ▷ R.w Y) ≫ crossOf R Pz X₁ Y = (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y ◁ p) := hp
  have hq' : (q ▷ R.w Y) ≫ crossOf R Pz X₂ Y = (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y ◁ q) := hq
  show (R.tensorPoint p q ▷ R.w Y) ≫ ((R.e (.tensor X₁ X₂) Y).inv ≫ crossRead R Pz (.tensor X₁ X₂) Y ≫
      (R.e Y (.tensor X₁ X₂)).hom) = (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y ◁ R.tensorPoint p q)
  rw [crossRead_tensor_left, ← comp_whiskerRight_assoc, GeneratedReading.tensorPoint_e_hom,
    reassoc_of% (tensorPt_cabled _ _ p q hp' hq'), GeneratedReading.tensorPoint, MonoidalCategory.whiskerLeft_comp]

/-- **A point of a letter passes the crossing past a tensor** when it passes the crossing past each factor. -/
theorem crossRead_passes_tensor_right {a : PLetter L.period} {Y₁ Y₂ : Word (PLetter L.period)}
    {x : 𝟙_ Q ⟶ R.w (.letter a)} (h₁ : R.PointPasses x (crossRead R Pz (.letter a) Y₁))
    (h₂ : R.PointPasses x (crossRead R Pz (.letter a) Y₂)) :
    R.PointPasses x (crossRead R Pz (.letter a) (.tensor Y₁ Y₂)) := by
  have h₁' : (x ▷ R.w Y₁) ≫ crossOf R Pz (.letter a) Y₁ = (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y₁ ◁ x) := h₁
  have h₂' : (x ▷ R.w Y₂) ≫ crossOf R Pz (.letter a) Y₂ = (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y₂ ◁ x) := h₂
  show (x ▷ R.w (.tensor Y₁ Y₂)) ≫ ((R.e (.letter a) (.tensor Y₁ Y₂)).inv ≫
      crossRead R Pz (.letter a) (.tensor Y₁ Y₂) ≫ (R.e (.tensor Y₁ Y₂) (.letter a)).hom) =
    (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w (.tensor Y₁ Y₂) ◁ x)
  rw [crossRead_tensor_right, ← whisker_exchange_assoc, reassoc_of% (point_cabled₂ _ _ x h₁' h₂'),
    leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

variable (R Pz)

/-- **The exchange of the middle factors of two tensors exchanges the middle points**, when the second point passes the
crossing of its word past the word of the third. -/
theorem tensorPoint_midSwap {X₁ X₂ Y₁ Y₂ : Word (PLetter L.period)} (a : 𝟙_ Q ⟶ R.w X₁) (b : 𝟙_ Q ⟶ R.w X₂)
    (c : 𝟙_ Q ⟶ R.w Y₁) (e : 𝟙_ Q ⟶ R.w Y₂) (hb : R.PointPasses b (crossRead R Pz X₂ Y₁)) :
    R.tensorPoint (R.tensorPoint a b) (R.tensorPoint c e) ≫
        R.diag (recordGenMapX P words Pz) (midSwap X₁ X₂ Y₁ Y₂) =
      R.tensorPoint (R.tensorPoint a c) (R.tensorPoint b e) := by
  simp only [midSwap, GeneratedReading.diag_comp, ← Category.assoc]
  simp only [R.tensorPoint_diag_assoc, R.tensorPoint_diag_tensor, R.tensorPoint_diag_assoc_adjoint,
    GeneratedReading.tensorPoint_pass hb, GeneratedReading.diag_id, Category.comp_id]

/-- **The copy of the record code letter on tensor points**: the coproducts of the three factors, regrouped by the
passages of the second and first factors. -/
theorem tensorPoint_copyDiag {cZ : ℂ} {p : 𝟙_ Q ⟶ R.w (Word.letter (none : PLetter L.period))}
    {zi zj : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    (hp : p ≫ R.G (stateCodeCopy P words) =
      (λ_ (𝟙_ Q)).inv ≫ (p ⊗ₘ p) ≫ (R.e (.letter none) (.letter none)).inv)
    (hzi : zi ≫ d.adjoint (R.G (stateMulA P words)) ≫ (R.e αA αA).hom ≫ (R.G Pz ⊗ₘ R.G Pz) ≫ (R.e αA αA).inv =
      cZ • R.tensorPoint zi zi)
    (hzj : zj ≫ d.adjoint (R.G (stateMulA P words)) ≫ (R.e αA αA).hom ≫ (R.G Pz ⊗ₘ R.G Pz) ≫ (R.e αA αA).inv =
      cZ • R.tensorPoint zj zj)
    (hpA : R.PointPasses p (crossRead R Pz κ (.tensor αA αA))) (hzA : R.PointPasses zi (crossRead R Pz αA αA)) :
    R.tensorPoint p (R.tensorPoint zi zj) ≫ R.diag (recordGenMapX P words Pz) copyDiag =
      (cZ * cZ) • R.tensorPoint (R.tensorPoint p (R.tensorPoint zi zj)) (R.tensorPoint p (R.tensorPoint zi zj)) := by
  have hc : p ≫ R.diag (recordGenMapX P words Pz) (.gen (.old .copy)) = R.tensorPoint p p :=
    hp.trans (Category.assoc _ _ _).symm
  have hzi' : zi ≫ R.diag (recordGenMapX P words Pz) centreCopyDiag = cZ • R.tensorPoint zi zi := hzi
  have hzj' : zj ≫ R.diag (recordGenMapX P words Pz) centreCopyDiag = cZ • R.tensorPoint zj zj := hzj
  simp only [copyDiag, GeneratedReading.diag_comp, ← Category.assoc]
  simp only [R.tensorPoint_diag_tensor, hc, hzi', hzj']
  simp only [R.tensorPoint_smul_left, R.tensorPoint_smul_right, smul_smul, Linear.smul_comp,
    GeneratedReading.diag_id, Category.comp_id]
  rw [tensorPoint_midSwap R Pz zi zi zj zj hzA,
    tensorPoint_midSwap R Pz p p (R.tensorPoint zi zj) (R.tensorPoint zi zj) hpA]

/-- **The counit of the record code letter reads a tensor point** as the product of the readings of its factors. -/
theorem tensorPoint_counitDiag {cU : ℂ} {p : 𝟙_ Q ⟶ R.w (Word.letter (none : PLetter L.period))}
    {zi zj : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    (hp : p ≫ R.G (stateCodeCounit P words) = R.e₀.inv)
    (hzi : zi ≫ d.adjoint (R.G (stateUnitA P words)) = cU • R.e₀.inv)
    (hzj : zj ≫ d.adjoint (R.G (stateUnitA P words)) = cU • R.e₀.inv) :
    R.tensorPoint p (R.tensorPoint zi zj) ≫ R.diag (recordGenMapX P words Pz) counitDiag = (cU * cU) • R.e₀.inv := by
  have hc : p ≫ R.diag (recordGenMapX P words Pz) (.gen (.old .counit)) = R.e₀.inv := hp
  have hzi' : zi ≫ R.diag (recordGenMapX P words Pz) (.adjoint (.gen .unitA)) = cU • R.e₀.inv := hzi
  have hzj' : zj ≫ R.diag (recordGenMapX P words Pz) (.adjoint (.gen .unitA)) = cU • R.e₀.inv := hzj
  simp only [counitDiag, GeneratedReading.diag_comp, ← Category.assoc]
  simp only [R.tensorPoint_diag_tensor, hc, hzi', hzj']
  simp only [R.tensorPoint_smul_left, R.tensorPoint_smul_right, smul_smul, Linear.smul_comp,
    GeneratedReading.diag_id, Category.comp_id]
  rw [R.tensorPoint_diag_unitL, R.tensorPoint_diag_unitL]

end Crossings

/-! ## Compressions expanded again -/

/-- **The compression of a matrix by two charts, expanded again, is the matrix between the two range projections.** -/
theorem compress_sandwich {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    (CY : Matrix a b ℂ) (CX : Matrix c e ℂ) (M : Matrix a c ℂ) (PY : Matrix a a ℂ) (PX : Matrix c c ℂ)
    (hY : CY * CYᴴ = PY) (hX : CX * CXᴴ = PX) :
    CY * (CYᴴ * M * CX) * CXᴴ = PY * M * PX := by
  rw [← hY, ← hX]
  simp only [Matrix.mul_assoc]

/-- Compressing a scalar multiple of a map sandwiched between the range projections of two charts
    gives the scalar multiple of its compression. -/
theorem compress_sandwich_smul {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    (CY : Matrix a b ℂ) (CX : Matrix c e ℂ) (M : Matrix a c ℂ) (s : ℂ) (PY : Matrix a a ℂ) (PX : Matrix c c ℂ)
    (hY : CY * CYᴴ = PY) (hX : CX * CXᴴ = PX) :
    CY * (s • (CYᴴ * M * CX)) * CXᴴ = s • (PY * M * PX) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, compress_sandwich CY CX M PY PX hY hX]

/-! ## The product points -/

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

/-- **The pairs of centre points** `z_i ⊗ z_j`, numbered by `finProdFinEquiv`. -/
def centrePairs (j : Fin (m * m)) : 𝟙_ _ ⟶ R.w (.tensor αA αA) :=
  R.tensorPoint (z (finProdFinEquiv.symm j).1) (z (finProdFinEquiv.symm j).2)

/-- **The product points** `p_g ⊗ (z_i ⊗ z_j)` of the realized word of the record code letter, numbered by
`finProdFinEquiv`. -/
def productPoints (k : Fin (D * (m * m))) : 𝟙_ _ ⟶ R.w κAA :=
  R.tensorPoint (O.pt (finProdFinEquiv.symm k).1) (centrePairs R z (finProdFinEquiv.symm k).2)

/-! ### The maps of the record on the realized words -/

/-- The range projection of the record chart at the code letter, on its realized word. -/
def projK : R.w κAA ⟶ R.w κAA :=
  R.readProj (stateZRealization P words Z) (Word.letter none)

/-- The range projection of the record chart at a compiled letter. -/
def projL (y : CompiledLetter L.period) : R.w (Word.letter (some y)) ⟶ R.w (Word.letter (some y)) :=
  R.readProj (stateZRealization P words Z) (Word.letter (some y))

/-- The expanded passage of the record code letter past a compiled letter. -/
def expandKY (cCopy cCounit : ℂ) (y : CompiledLetter L.period) :
    R.w (.tensor κAA (Word.letter (some y))) ⟶ R.w (.tensor (Word.letter (some y)) κAA) :=
  R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
    (zSub Z ((recordZCodeOps P words Z cCopy cCounit).crossKYH y))

/-- The expanded passage of the record code letter past itself. -/
def expandKK (cCopy cCounit : ℂ) : R.w (.tensor κAA κAA) ⟶ R.w (.tensor κAA κAA) :=
  R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
    (zSub Z (recordZCodeOps P words Z cCopy cCounit).crossKKH)

/-- The expanded copy of the record code letter. -/
def expandCopy (cCopy cCounit : ℂ) : R.w κAA ⟶ R.w (.tensor κAA κAA) :=
  R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
    (zSub Z (recordZCodeOps P words Z cCopy cCounit).copyH)

/-- The expanded counit of the record code letter. -/
def expandCounit (cCopy cCounit : ℂ) : R.w κAA ⟶ R.w .empty :=
  R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
    (zSub Z (recordZCodeOps P words Z cCopy cCounit).counitH)

/-- The code projection of the record code letter is the diagonal map of the generated projection. -/
theorem projK_eq : projK Z R = R.diag (recordGenMapX P words Z.proj) projDiag := by
  unfold projK
  exact (R.G_congr (f := ⟨(stateZRealization P words Z).rangeProj (Word.letter none),
      (stateZRealization P words Z).rangeProj_mem (Word.letter none)⟩)
    (g := ⟨(recordPaletteX P words Z.proj).read' projDiag,
      subPalette_homSpan_le _ _ _ _ _ ((recordPaletteX P words Z.proj).read_mem projDiag)⟩)
    (zRangeDiag_read Z (Word.letter none))).trans (R.G_read' _ _)

/-- The record code projection is idempotent. -/
theorem projK_idem : projK Z R ≫ projK Z R = projK Z R :=
  R.readProj_idem (stateZRealization P words Z) (Word.letter none)

/-- The reading of the projection diagram is idempotent. -/
theorem projDiag_idem :
    R.diag (recordGenMapX P words Z.proj) projDiag ≫ R.diag (recordGenMapX P words Z.proj) projDiag =
      R.diag (recordGenMapX P words Z.proj) projDiag := by
  rw [← projK_eq]
  exact projK_idem Z R

/-- The projection of a compiled letter is the identity. -/
theorem projL_eq (y : CompiledLetter L.period) : projL Z R y = 𝟙 _ := by
  unfold projL
  refine (R.G_congr ?_).trans (R.G_one _)
  change (1 : Matrix (Fin (stateDim P (some y))) (Fin (stateDim P (some y))) ℂ) *
    (1 : Matrix (Fin (stateDim P (some y))) (Fin (stateDim P (some y))) ℂ)ᴴ = 1
  rw [conjTranspose_one, Matrix.one_mul]

/-- The expanded code passage past a letter. -/
theorem expandKY_eq (cCopy cCounit : ℂ) (y : CompiledLetter L.period) :
    expandKY Z R cCopy cCounit y =
      ((R.e κAA (Word.letter (some y))).hom ≫
          (R.diag (recordGenMapX P words Z.proj) projDiag ⊗ₘ 𝟙 _) ≫ (R.e κAA (Word.letter (some y))).inv) ≫
        crossRead R Z.proj κAA (Word.letter (some y)) ≫
          ((R.e (Word.letter (some y)) κAA).hom ≫ (𝟙 _ ⊗ₘ R.diag (recordGenMapX P words Z.proj) projDiag) ≫
            (R.e (Word.letter (some y)) κAA).inv) := by
  unfold expandKY
  have hm : (stateZRealization P words Z).chartExpand
      (zSub Z ((recordZCodeOps P words Z cCopy cCounit).crossKYH y)).1 =
      (recordPaletteX P words Z.proj).read' (.comp (.tensor projDiag (.id (Word.letter (some y))))
        (.comp (crossDiag κAA (Word.letter (some y))) (.tensor (.id (Word.letter (some y))) projDiag))) :=
    compress_sandwich (zChartX Z (.tensor (Word.letter (some y)) κ)) (zChartX Z (.tensor κ (Word.letter (some y))))
      ((recordPaletteX P words Z.proj).read' (crossDiag κAA (Word.letter (some y)))) _ _
      (zRangeDiag_read Z _) (zRangeDiag_read Z _)
  exact (R.G_congr (f := ⟨_, stateZRealization_expands Z
      (zSub Z ((recordZCodeOps P words Z cCopy cCounit).crossKYH y)).2⟩)
    (g := (⟨_, subPalette_homSpan_le _ _ _ _ _ ((recordPaletteX P words Z.proj).read_mem
      (.comp (.tensor projDiag (.id (Word.letter (some y))))
        (.comp (crossDiag κAA (Word.letter (some y)))
          (.tensor (.id (Word.letter (some y))) projDiag))))⟩ :
      (statePalette P words).homSpan (.tensor κAA (Word.letter (some y))) (.tensor (Word.letter (some y)) κAA)))
    hm).trans (R.G_read' _ _)

/-- The expanded code passage past the code. -/
theorem expandKK_eq (cCopy cCounit : ℂ) :
    expandKK Z R cCopy cCounit =
      ((R.e κAA κAA).hom ≫ (R.diag (recordGenMapX P words Z.proj) projDiag ⊗ₘ
          R.diag (recordGenMapX P words Z.proj) projDiag) ≫ (R.e κAA κAA).inv) ≫
        crossRead R Z.proj κAA κAA ≫
          ((R.e κAA κAA).hom ≫ (R.diag (recordGenMapX P words Z.proj) projDiag ⊗ₘ
            R.diag (recordGenMapX P words Z.proj) projDiag) ≫ (R.e κAA κAA).inv) := by
  unfold expandKK
  have hm : (stateZRealization P words Z).chartExpand (zSub Z (recordZCodeOps P words Z cCopy cCounit).crossKKH).1 =
      (recordPaletteX P words Z.proj).read' (.comp (.tensor projDiag projDiag)
        (.comp (crossDiag κAA κAA) (.tensor projDiag projDiag))) :=
    compress_sandwich (zChartX Z (.tensor κ κ)) (zChartX Z (.tensor κ κ))
      ((recordPaletteX P words Z.proj).read' (crossDiag κAA κAA)) _ _ (zRangeDiag_read Z _) (zRangeDiag_read Z _)
  exact (R.G_congr (f := ⟨_, stateZRealization_expands Z (zSub Z (recordZCodeOps P words Z cCopy cCounit).crossKKH).2⟩)
    (g := (⟨_, subPalette_homSpan_le _ _ _ _ _ ((recordPaletteX P words Z.proj).read_mem
      (.comp (.tensor projDiag projDiag)
        (.comp (crossDiag κAA κAA) (.tensor projDiag projDiag))))⟩ :
      (statePalette P words).homSpan (.tensor κAA κAA) (.tensor κAA κAA))) hm).trans (R.G_read' _ _)

/-- The expanded code copy is a scalar multiple of the reading of the copy diagram. -/
theorem expandCopy_eq (cCopy cCounit : ℂ) :
    expandCopy Z R cCopy cCounit = cCopy • (R.diag (recordGenMapX P words Z.proj) projDiag ≫
      R.diag (recordGenMapX P words Z.proj) copyDiag ≫
        R.diag (recordGenMapX P words Z.proj) (.tensor projDiag projDiag)) := by
  unfold expandCopy
  have hm : (stateZRealization P words Z).chartExpand (zSub Z (recordZCodeOps P words Z cCopy cCounit).copyH).1 =
      cCopy • (recordPaletteX P words Z.proj).read' (.comp projDiag
        (.comp copyDiag (.tensor projDiag projDiag))) :=
    compress_sandwich_smul (zChartX Z (.tensor κ κ)) (zChartX Z κ)
      ((recordPaletteX P words Z.proj).read' copyDiag) cCopy _ _ (zRangeDiag_read Z _) (zRangeDiag_read Z _)
  have hg := R.G_read' (recordGenMapX P words Z.proj)
    (.comp projDiag (.comp copyDiag (.tensor projDiag projDiag)))
  exact ((R.G_congr (f := ⟨_, stateZRealization_expands Z (zSub Z (recordZCodeOps P words Z cCopy cCounit).copyH).2⟩)
    (g := cCopy • (⟨_, subPalette_homSpan_le _ _ _ _ _ ((recordPaletteX P words Z.proj).read_mem
      (.comp projDiag (.comp copyDiag (.tensor projDiag projDiag))))⟩ :
      (statePalette P words).homSpan κAA (.tensor κAA κAA))) hm).trans (R.G_smul _ _)).trans
    (congrArg (fun t => cCopy • t) hg)

/-- The expanded code counit is a scalar multiple of the reading of the counit diagram. -/
theorem expandCounit_eq (cCopy cCounit : ℂ) :
    expandCounit Z R cCopy cCounit = cCounit • (R.diag (recordGenMapX P words Z.proj) projDiag ≫
      R.diag (recordGenMapX P words Z.proj) counitDiag ≫ 𝟙 _) := by
  unfold expandCounit
  have hm : (stateZRealization P words Z).chartExpand (zSub Z (recordZCodeOps P words Z cCopy cCounit).counitH).1 =
      cCounit • (recordPaletteX P words Z.proj).read' (.comp projDiag
        (.comp counitDiag (.id .empty))) :=
    compress_sandwich_smul (zChartX Z .empty) (zChartX Z κ)
      ((recordPaletteX P words Z.proj).read' counitDiag) cCounit _ _ (zRangeDiag_read Z _)
      (zRangeDiag_read Z _)
  have hg := R.G_read' (recordGenMapX P words Z.proj) (.comp projDiag (.comp counitDiag (.id .empty)))
  exact ((R.G_congr (f := ⟨_, stateZRealization_expands Z (zSub Z (recordZCodeOps P words Z cCopy cCounit).counitH).2⟩)
    (g := cCounit • (⟨_, subPalette_homSpan_le _ _ _ _ _ ((recordPaletteX P words Z.proj).read_mem
      (.comp projDiag (.comp counitDiag (.id .empty))))⟩ :
      (statePalette P words).homSpan κAA .empty)) hm).trans (R.G_smul _ _)).trans
    (congrArg (fun t => cCounit • t) hg)

/-! ### The product points in the range, orthonormal and complete -/

/-- **The product points lie in the range of the record chart.** -/
theorem productPoints_projD (zr : ∀ i, z i ≫ R.G Z.proj = z i) (k : Fin (D * (m * m))) :
    productPoints R O z k ≫ R.diag (recordGenMapX P words Z.proj) projDiag = productPoints R O z k := by
  unfold productPoints centrePairs projDiag
  rw [R.tensorPoint_diag_tensor, R.tensorPoint_diag_tensor]
  exact congrArg₂ R.tensorPoint (Category.comp_id _) (congrArg₂ R.tensorPoint (zr _) (zr _))

/-- Product points fixed by the code projection on each factor are fixed by the record code
    projection. -/
theorem productPoints_projK (zr : ∀ i, z i ≫ R.G Z.proj = z i) (k : Fin (D * (m * m))) :
    productPoints R O z k ≫ projK Z R = productPoints R O z k := by
  rw [projK_eq]
  exact productPoints_projD Z R O z zr k

/-- **The product points are orthonormal.** -/
theorem productPoints_orth
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (i j : Fin (D * (m * m))) :
    productPoints R O z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (productPoints R O z i) =
      if i = j then 𝟙 _ else 0 :=
  R.tensorPoint_family_orth O.pt (centrePairs R z) O.orth (R.tensorPoint_family_orth z z zo zo) i j

/-- **The product points sum to the range projection of the record chart.** -/
theorem productPoints_sumK (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj) :
    ∑ k, (DaggerKaroubi.monoidalDagger d).adjoint (productPoints R O z k) ≫ productPoints R O z k = projK Z R := by
  rw [projK_eq]
  unfold productPoints
  rw [R.tensorPoint_family_sum O.pt (centrePairs R z), O.complete]
  unfold centrePairs
  rw [R.tensorPoint_family_sum z z, zs]
  rfl

/-! ### Passages, copy and counit at the product points -/

/-- **Opened points of the code letter passing the passages of the code pass the crossings of the code letter.** -/
theorem code_pointPasses
    (Pz : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even : PLetter L.period))
      (Word.letter (some CompiledLetter.even : PLetter L.period)))
    (hKK : CodePassLiteral P words R O)
    (hlet : ∀ y, PassLiteral P words R O (.letter (some y)) (stateCodePassage P words (.letter (some y))))
    (b : PLetter L.period) (g : Fin D) : R.PointPasses (O.pt g) (crossRead R Pz κ (.letter b)) := by
  have hc : crossRead R Pz κ (.letter b) = R.G (stateCodePassage P words (.letter b)) :=
    congrArg R.G (stateLetterCross_code P words b)
  unfold GeneratedReading.PointPasses
  rw [hc]
  cases b with
  | none =>
    rw [stateCodePassage_code]
    exact hKK g
  | some y => exact hlet y g

/-- **The product points pass the crossing of the record code letter past every compiled letter.** -/
theorem productPoints_passes_letter (hKK : CodePassLiteral P words R O)
    (hlet : ∀ y, PassLiteral P words R O (.letter (some y)) (stateCodePassage P words (.letter (some y))))
    (zp : ∀ b i, R.PointPasses (z i) (R.G (stateLetterCross P words (some .even) b)))
    (y : CompiledLetter L.period) (k : Fin (D * (m * m))) :
    R.PointPasses (productPoints R O z k) (crossRead R Z.proj κAA (Word.letter (some y))) :=
  crossRead_passes_tensor_left (code_pointPasses R O Z.proj hKK hlet (some y) _)
    (crossRead_passes_tensor_left (zp (some y) _) (zp (some y) _))

/-- **The product points pass the crossing of the record code letter past itself.** -/
theorem productPoints_passes_code (hKK : CodePassLiteral P words R O)
    (hlet : ∀ y, PassLiteral P words R O (.letter (some y)) (stateCodePassage P words (.letter (some y))))
    (zp : ∀ b i, R.PointPasses (z i) (R.G (stateLetterCross P words (some .even) b)))
    (k : Fin (D * (m * m))) :
    R.PointPasses (productPoints R O z k) (crossRead R Z.proj κAA κAA) := by
  have hpA : ∀ g, R.PointPasses (O.pt g) (crossRead R Z.proj κ (.tensor αA αA)) := fun g =>
    crossRead_passes_tensor_right (code_pointPasses R O Z.proj hKK hlet (some .even) g)
      (code_pointPasses R O Z.proj hKK hlet (some .even) g)
  have hpK : ∀ g, R.PointPasses (O.pt g) (crossRead R Z.proj κ κAA) := fun g =>
    crossRead_passes_tensor_right (code_pointPasses R O Z.proj hKK hlet none g) (hpA g)
  have hzA : ∀ i, R.PointPasses (z i) (crossRead R Z.proj αA (.tensor αA αA)) := fun i =>
    crossRead_passes_tensor_right (zp (some .even) i) (zp (some .even) i)
  have hzK : ∀ i, R.PointPasses (z i) (crossRead R Z.proj αA κAA) := fun i =>
    crossRead_passes_tensor_right (zp none i) (hzA i)
  exact crossRead_passes_tensor_left (hpK _) (crossRead_passes_tensor_left (hzK _) (hzK _))

/-- **The product points pass the expanded passage of the record code letter past a compiled letter**, up to the
range projection of the letter. -/
theorem productPoints_hKY (cCopy cCounit : ℂ) (zr : ∀ i, z i ≫ R.G Z.proj = z i) (hKK : CodePassLiteral P words R O)
    (hlet : ∀ y, PassLiteral P words R O (.letter (some y)) (stateCodePassage P words (.letter (some y))))
    (zp : ∀ b i, R.PointPasses (z i) (R.G (stateLetterCross P words (some .even) b)))
    (y : CompiledLetter L.period) (k : Fin (D * (m * m))) :
    (productPoints R O z k ▷ R.w (Word.letter (some y))) ≫ (R.e κAA (Word.letter (some y))).inv ≫
        expandKY Z R cCopy cCounit y ≫ (R.e (Word.letter (some y)) κAA).hom =
      (λ_ _).hom ≫ projL Z R y ≫ (ρ_ _).inv ≫ (R.w (Word.letter (some y)) ◁ productPoints R O z k) := by
  rw [expandKY_eq, projL_eq]
  have h := (productPoints_passes_letter Z R O z hKK hlet zp y k).proj
    (R.diag (recordGenMapX P words Z.proj) projDiag) (𝟙 _) (productPoints_projD Z R O z zr k)
    (Category.comp_id _)
  simpa only [Category.assoc] using h

/-- **The product points pass the expanded passage of the record code letter past itself**, up to its range
projection. -/
theorem productPoints_hKK (cCopy cCounit : ℂ) (zr : ∀ i, z i ≫ R.G Z.proj = z i) (hKK : CodePassLiteral P words R O)
    (hlet : ∀ y, PassLiteral P words R O (.letter (some y)) (stateCodePassage P words (.letter (some y))))
    (zp : ∀ b i, R.PointPasses (z i) (R.G (stateLetterCross P words (some .even) b)))
    (k : Fin (D * (m * m))) :
    (productPoints R O z k ▷ R.w κAA) ≫ (R.e κAA κAA).inv ≫ expandKK Z R cCopy cCounit ≫ (R.e κAA κAA).hom =
      (λ_ _).hom ≫ projK Z R ≫ (ρ_ _).inv ≫ (R.w κAA ◁ productPoints R O z k) := by
  rw [expandKK_eq, projK_eq]
  have h := (productPoints_passes_code Z R O z hKK hlet zp k).proj
    (R.diag (recordGenMapX P words Z.proj) projDiag) (R.diag (recordGenMapX P words Z.proj) projDiag)
    (productPoints_projD Z R O z zr k) (projDiag_idem Z R)
  simpa only [Category.assoc] using h

/-- **The product points are copied by the expanded copy of the record code letter.** -/
theorem productPoints_hcopy {cCopy cZ : ℂ} (cCounit : ℂ) (hcc : cCopy * (cZ * cZ) = 1)
    (zr : ∀ i, z i ≫ R.G Z.proj = z i) (hKK : CodePassLiteral P words R O)
    (hlet : ∀ y, PassLiteral P words R O (.letter (some y)) (stateCodePassage P words (.letter (some y))))
    (hcopy : CopyPassLiteral P words R O)
    (zp : ∀ b i, R.PointPasses (z i) (R.G (stateLetterCross P words (some .even) b)))
    (zc : ∀ i, z i ≫ (DaggerKaroubi.monoidalDagger d).adjoint (R.G (stateMulA P words)) ≫ (R.e αA αA).hom ≫
      (R.G Z.proj ⊗ₘ R.G Z.proj) ≫ (R.e αA αA).inv = cZ • R.tensorPoint (z i) (z i))
    (k : Fin (D * (m * m))) :
    productPoints R O z k ≫ expandCopy Z R cCopy cCounit =
      (λ_ _).inv ≫ (productPoints R O z k ⊗ₘ productPoints R O z k) ≫ (R.e κAA κAA).inv := by
  have hc : productPoints R O z k ≫ R.diag (recordGenMapX P words Z.proj) copyDiag =
      (cZ * cZ) • R.tensorPoint (productPoints R O z k) (productPoints R O z k) := by
    unfold productPoints centrePairs
    exact tensorPoint_copyDiag R Z.proj (hcopy _) (zc _) (zc _)
      (crossRead_passes_tensor_right (code_pointPasses R O Z.proj hKK hlet (some .even) _)
        (code_pointPasses R O Z.proj hKK hlet (some .even) _)) (zp (some .even) _)
  rw [expandCopy_eq, Linear.comp_smul, reassoc_of% (productPoints_projD Z R O z zr k), reassoc_of% hc,
    Linear.smul_comp, R.tensorPoint_diag_tensor, productPoints_projD Z R O z zr k, smul_smul, hcc, one_smul,
    GeneratedReading.tensorPoint, OpenedPoints.tensorPt, Category.assoc]

/-- **The expanded counit of the record code letter reads each product point as one.** -/
theorem productPoints_hcounit {cCounit cU : ℂ} (cCopy : ℂ) (hcu : cCounit * (cU * cU) = 1)
    (zr : ∀ i, z i ≫ R.G Z.proj = z i) (hcounit : CounitPassLiteral P words R O)
    (zu : ∀ i, z i ≫ (DaggerKaroubi.monoidalDagger d).adjoint (R.G (stateUnitA P words)) = cU • R.e₀.inv)
    (k : Fin (D * (m * m))) :
    productPoints R O z k ≫ expandCounit Z R cCopy cCounit = R.e₀.inv := by
  have hc : productPoints R O z k ≫ R.diag (recordGenMapX P words Z.proj) counitDiag = (cU * cU) • R.e₀.inv := by
    unfold productPoints centrePairs
    exact tensorPoint_counitDiag R Z.proj (hcounit _) (zu _) (zu _)
  rw [expandCounit_eq, Linear.comp_smul, reassoc_of% (productPoints_projD Z R O z zr k), Category.comp_id, hc,
    smul_smul, hcu, one_smul]

/-- **The code maps of the record are literal at the product points** Section 13, Lemma 17.15 and Theorem 17.23:
for complete orthonormal opened points of the code letter passing the passages of the code, copied by its coproduct
and read one by its counit, and orthonormal points of the strand in the range of `Π`, summing to `Π`, passing the
crossing of the strand past every letter, copied up to `cZ` by the coproduct of the centre code and read up to `cU` by
the adjoint unit of the strand, the code maps of the record normalized by `cCopy * cZ ^ 2 = 1` and
`cCounit * cU ^ 2 = 1` are literal at the points of the record code letter given by the product points. -/
theorem recordZ_opsLiteral_of_points {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab) {line neutral evenSort : PLetter L.period → Prop}
    {reader : ∀ W : Word (PLetter L.period), Set (Mat (recordZPalette P words Z).dim W W)}
    (PP : PlainPalette ((recordZReading Z R).regularFibre Pl) line neutral evenSort reader)
    {cCopy cCounit cZ cU : ℂ} (hcc : cCopy * (cZ * cZ) = 1) (hcu : cCounit * (cU * cU) = 1)
    (hKK : CodePassLiteral P words R O)
    (hlet : ∀ y, PassLiteral P words R O (.letter (some y)) (stateCodePassage P words (.letter (some y))))
    (hcopy : CopyPassLiteral P words R O) (hcounit : CounitPassLiteral P words R O)
    (zr : ∀ i, z i ≫ R.G Z.proj = z i)
    (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
    (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G Z.proj)
    (zp : ∀ b i, R.PointPasses (z i) (R.G (stateLetterCross P words (some .even) b)))
    (zc : ∀ i, z i ≫ (DaggerKaroubi.monoidalDagger d).adjoint (R.G (stateMulA P words)) ≫ (R.e αA αA).hom ≫
      (R.G Z.proj ⊗ₘ R.G Z.proj) ≫ (R.e αA αA).inv = cZ • R.tensorPoint (z i) (z i))
    (zu : ∀ i, z i ≫ (DaggerKaroubi.monoidalDagger d).adjoint (R.G (stateUnitA P words)) = cU • R.e₀.inv) :
    OpsLiteral ((recordZReading Z R).openedCodeFibre Pl
        (recordZPoints Z R (productPoints R O z) (productPoints_projK Z R O z zr) (productPoints_orth R O z zo)
          (productPoints_sumK Z R O z zs)) PP)
      (recordZCodeOps P words Z cCopy cCounit) :=
  recordZ_opsLiteral Pl Z R PP cCopy cCounit (productPoints R O z) (productPoints_projK Z R O z zr)
    (productPoints_orth R O z zo) (productPoints_sumK Z R O z zs)
    (fun y k => productPoints_hKY Z R O z cCopy cCounit zr hKK hlet zp y k)
    (fun k => productPoints_hKK Z R O z cCopy cCounit zr hKK hlet zp k)
    (fun k => productPoints_hcopy Z R O z cCounit hcc zr hKK hlet hcopy zp zc k)
    (fun k => productPoints_hcounit Z R O z cCopy hcu zr hcounit zu k)

end Product

end SymPlGH.Evaluation.Ordinary.Palette
