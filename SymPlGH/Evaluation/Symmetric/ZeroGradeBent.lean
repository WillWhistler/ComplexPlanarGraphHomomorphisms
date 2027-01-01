module

public import SymPlGH.Evaluation.Symmetric.ZeroGradeLetter

/-!
# A bent extra with a passage read through the code shifts along the grades

See Section 17. Let an extra `g : X → Y` be a
state `s` of a word `Z` followed by a generated map `κ : Z X → Y` of `F₁` (the bend that makes the two `V` ports
of `W` adjacent), and let the passage of the strand past `s` read
through the code: `c (1 ⊗ s) = (1 ⊗ ρ) α (s' ⊗ 1)` for a generated state `s'` of `Z` and the pair,
with `ρ` the reader. Then the extra has a bent presentation with its letter shift
(`bentShift_of_reading`): the crossing of words is natural for `κ` since it is the reading of the
braiding of the unit component, and the letter shift is `letterShift_of_reading` for the state
`s' (1 ⊗ π_K)`, where `π_K` is the projection of the pair onto the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.Evaluation.Ordinary.ZeroGrade
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable (χ : K.ComponentDatum)

section Flip

/-- A composite of six arrows may be rebracketed: `(a ≫ b ≫ c ≫ d ≫ e) ≫ f = a ≫ b ≫ c ≫ d ≫ e ≫
    f`. -/
theorem comp5_assoc {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅) (f : X₅ ⟶ X₆) :
    (a ≫ b ≫ c ≫ d ≫ e) ≫ f = a ≫ b ≫ c ≫ d ≫ e ≫ f := by
  simp only [Category.assoc]

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- A unit that crosses by the unitors flips past every state. -/
theorem unit_flip_of_cross {V Y : C} (η : 𝟙_ C ⟶ V) (c : V ⊗ Y ⟶ Y ⊗ V)
    (h : (η ▷ Y) ≫ c = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ η)) (t : 𝟙_ C ⟶ Y) :
    η ≫ stR t V ≫ c = η ≫ stL t V := by
  rw [← Category.assoc, stR_natural, Category.assoc, h, stL_natural]
  have e := empty_cross_state (𝟙 (𝟙_ C)) (𝟙 _) (Category.id_comp _) t
  rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id] at e
  rw [← e]
  simp only [Category.assoc]

end Flip

section Strand

variable (G : K.OpenedGrades χ)

/-- The grade projections on the extended strand are orthogonal idempotents. -/
theorem strand_hmul₂ (a b : G.Γ) :
    gradeP₂ χ G a ≫ gradeP₂ χ G b = if a = b then gradeP₂ χ G a else 0 := by
  have h := congrArg (toExtComponent χ).map (gradeC_mul χ G a b)
  rw [Functor.map_comp] at h
  refine h.trans ?_
  split_ifs
  · rfl
  · exact toExtComponent_map_zero χ _ _

/-- The grade projections on the extended strand sum to the identity. -/
theorem strand_resol₂ : ∑ a, gradeP₂ χ G a = 𝟙 _ := by
  have h := congrArg (toExtComponent χ).map (gradeC_sum χ G)
  rw [toExtComponent_map_sum, CategoryTheory.Functor.map_id] at h
  exact h

set_option maxHeartbeats 500000 in
/-- The tensor of the grade projections on the extended strand composes with the product according
    to the grade product. -/
theorem strand_fusion₂ (a b d : G.Γ) :
    (gradeP₂ χ G a ⊗ₘ gradeP₂ χ G b) ≫ (toExtComponent χ).map (prodC χ G) ≫ gradeP₂ χ G d =
      if d = a * b then (gradeP₂ χ G a ⊗ₘ gradeP₂ χ G b) ≫ (toExtComponent χ).map (prodC χ G)
      else 0 := by
  have h := congrArg (toExtComponent χ).map (gradeC_fusion χ G a b d)
  rw [Functor.map_comp, Functor.map_comp, toExtComponent_map_tensorHom] at h
  refine h.trans ?_
  split_ifs
  · have h2 := (toExtComponent χ).map_comp (gradeC χ G a ⊗ₘ gradeC χ G b) (prodC χ G)
    rw [toExtComponent_map_tensorHom] at h2
    exact h2
  · exact toExtComponent_map_zero χ _ _

/-- The grade element on the extended strand followed by the grade projection of the same grade is
    the grade element. -/
theorem strand_eg₁ (g : G.Γ) : (toExtComponent χ).map (egC χ G g) ≫
    (gradeP₂ χ G g ▷ wQ₂ χ (.letter ())) = (toExtComponent χ).map (egC χ G g) := by
  have h := congrArg (toExtComponent χ).map (egC_grade χ G g)
  rw [Functor.map_comp, toExtComponent_whiskerRight] at h
  exact h

/-- The grade element on the extended strand followed by the product is the unit. -/
theorem strand_eg₂ (g : G.Γ) : (toExtComponent χ).map (egC χ G g) ≫
    (toExtComponent χ).map (prodC χ G) = (toExtComponent χ).map (unitC χ G) := by
  have h := congrArg (toExtComponent χ).map (egC_prod χ G g)
  rw [Functor.map_comp] at h
  exact h

/-- The unit on the extended strand followed by the scaled counit is the identity of the unit. -/
theorem strand_costate₂ : (toExtComponent χ).map (unitC χ G) ≫
    (toExtComponent χ).map ((F₁.dim () : ℂ)⁻¹ • (K.componentDagger χ).adjoint (unitC χ G)) =
    𝟙 _ := by
  have h := congrArg (toExtComponent χ).map (unitC_costate χ G)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
  exact h

/-- The unit on the extended strand has trivial grade. -/
theorem strand_unitGrade₂ (a : G.Γ) : (toExtComponent χ).map (unitC χ G) ≫ gradeP₂ χ G a =
    if a = 1 then (toExtComponent χ).map (unitC χ G) else 0 := by
  have h := congrArg (toExtComponent χ).map (unitC_gradeC χ G a)
  rw [Functor.map_comp] at h
  refine h.trans ?_
  split_ifs
  · rfl
  · exact toExtComponent_map_zero χ _ _

/-- **The crossing of the strand is natural for its product** (the COPY naturality of the neutral passage of a
state), on the reading of the braiding. -/
theorem strand_copyNat₂ (Z : Word Unit) :
    ((toExtComponent χ).map (prodC χ G) ▷ (toExtComponent χ).obj (wQ K χ Z)) ≫
        (toExtComponent χ).map (β_ (K.strandC χ) (wQ K χ Z)).hom =
      (α_ ((toExtComponent χ).obj (K.strandC χ)) ((toExtComponent χ).obj (K.strandC χ))
          ((toExtComponent χ).obj (wQ K χ Z))).hom ≫ ((toExtComponent χ).obj (K.strandC χ) ◁
          (toExtComponent χ).map (β_ (K.strandC χ) (wQ K χ Z)).hom) ≫
        (α_ ((toExtComponent χ).obj (K.strandC χ)) ((toExtComponent χ).obj (wQ K χ Z))
          ((toExtComponent χ).obj (K.strandC χ))).inv ≫
        ((toExtComponent χ).map (β_ (K.strandC χ) (wQ K χ Z)).hom ▷
          (toExtComponent χ).obj (K.strandC χ)) ≫
        (α_ ((toExtComponent χ).obj (wQ K χ Z)) ((toExtComponent χ).obj (K.strandC χ))
          ((toExtComponent χ).obj (K.strandC χ))).hom ≫
          ((toExtComponent χ).obj (wQ K χ Z) ◁ (toExtComponent χ).map (prodC χ G)) := by
  have h := congrArg (toExtComponent χ).map
    (BraidedCategory.braiding_naturality_left (prodC χ G) (wQ K χ Z))
  rw [Functor.map_comp, Functor.map_comp, toExtComponent_whiskerRight, toExtComponent_whiskerLeft,
    toExtComponent_braiding_tensor_left] at h
  exact h.trans (comp5_assoc _ _ _ _ _ _)

/-- The unit of the strand crosses by the unitors, on the reading of the braiding. -/
theorem strand_unitCross₂ (Z : Word Unit) :
    ((toExtComponent χ).map (unitC χ G) ▷ (toExtComponent χ).obj (wQ K χ Z)) ≫
        (toExtComponent χ).map (β_ (K.strandC χ) (wQ K χ Z)).hom =
      (λ_ ((toExtComponent χ).obj (wQ K χ Z))).hom ≫ (ρ_ ((toExtComponent χ).obj (wQ K χ Z))).inv ≫
        ((toExtComponent χ).obj (wQ K χ Z) ◁ (toExtComponent χ).map (unitC χ G)) := by
  have h := congrArg (toExtComponent χ).map
    (BraidedCategory.braiding_naturality_left (unitC χ G) (wQ K χ Z))
  rw [Functor.map_comp, Functor.map_comp, toExtComponent_whiskerRight, toExtComponent_whiskerLeft,
    toExtComponent_braiding_unit] at h
  exact h.trans (Category.assoc _ _ _)

/-- **The unit of the strand flips past every state** (`c(η ⊗ y) = y ⊗ η`). -/
theorem strand_unitFlip₂ {Z : Word Unit} (t : 𝟙_ (Component₂ χ) ⟶ wQ₂ χ Z) :
    (toExtComponent χ).map (unitC χ G) ≫ stR t (wQ₂ χ (.letter ())) ≫ crossQ₂ χ (.letter ()) Z =
      (toExtComponent χ).map (unitC χ G) ≫ stL t (wQ₂ χ (.letter ())) := by
  rw [crossQ₂_eq]
  exact unit_flip_of_cross _ _ (strand_unitCross₂ χ G Z) t

end Strand

section Shift

variable (G : K.OpenedGrades χ)

/-- **The letter shift of a state on the component with the extras**: if the passage of the
strand past a state `t` of a word `Z` reads through the code,
`R_t c = λ⁻¹ (σ ⊗ 1) α (1 ⊗ ρ)`, then there are states `τ_g` of `Z` with `τ_1 = t` which the
strand shifts by its grade: `P̂_a R_(τ_k) c = P̂_a L_(τ_(a k))`. -/
theorem letterShift_of_reading (hk : ReaderActionKin (Kin := Kin) G.d) {Z : Word Unit}
    (t : 𝟙_ (Component₂ χ) ⟶ wQ₂ χ Z) (σ : 𝟙_ (Component₂ χ) ⟶ wQ₂ χ Z ⊗ codeC₂ χ)
    (hpass : stR t (wQ₂ χ (.letter ())) ≫ crossQ₂ χ (.letter ()) Z =
      (λ_ (wQ₂ χ (.letter ()))).inv ≫ (σ ▷ wQ₂ χ (.letter ())) ≫
        (α_ (wQ₂ χ Z) (codeC₂ χ) (wQ₂ χ (.letter ()))).hom ≫ (wQ₂ χ Z ◁ readerC₂ χ)) :
    ∃ τ : G.Γ → (𝟙_ (Component₂ χ) ⟶ wQ₂ χ Z), τ 1 = t ∧
      Shifts (crossQ₂ χ) Z τ (.letter ()) (gradeP₂ χ G) := by
  have hs : ((Real.sqrt G.d : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt G.d := Real.sqrt_pos.mpr (by exact_mod_cast G.d_pos)
    exact_mod_cast this.ne'
  have hRf : readProj (readerC₂ χ) (pointC₂ χ G) ((Real.sqrt G.d : ℝ) : ℂ) = gradeP₂ χ G :=
    funext (readProj_eq χ G)
  have hc : crossQ₂ χ (.letter ()) Z = (toExtComponent χ).map (β_ (K.strandC χ) (wQ K χ Z)).hom :=
    crossQ₂_eq χ _ _
  obtain ⟨τ, h1, h2⟩ := letter_shift_of_reader (Γ := G.Γ) (V := wQ₂ χ (.letter ()))
    (Y := wQ₂ χ Z) (K := codeC₂ χ) (crossQ₂ χ (.letter ()) Z)
    ((toExtComponent χ).map (prodC χ G)) ((toExtComponent χ).map (unitC χ G))
    ((toExtComponent χ).map ((F₁.dim () : ℂ)⁻¹ • (K.componentDagger χ).adjoint (unitC χ G)))
    (readerC₂ χ) (codeMulC₂ χ) (codeComulC₂ χ) (codeCounitC₂ χ) (pointC₂ χ G) _ hs
    (code_frob₂ χ) (code_counit₂ χ) (code_copy₂ χ G) (code_action₂ χ G hk)
    (by rw [hRf]; exact strand_hmul₂ χ G) (by rw [hRf]; exact strand_resol₂ χ G)
    (by rw [hc]; exact strand_copyNat₂ χ G Z) (by rw [hRf]; exact strand_fusion₂ χ G)
    (strand_unitR₂ χ G) (strand_assoc₂ χ G)
    (fun g => (toExtComponent χ).map (egC χ G g)) (by rw [hRf]; exact strand_eg₁ χ G)
    (strand_eg₂ χ G) (strand_costate₂ χ G) (by rw [hRf]; exact strand_unitGrade₂ χ G)
    (strand_unitFlip₂ χ G t) σ hpass
  refine ⟨τ, h1, fun a k => ?_⟩
  have h := h2 a k
  rwa [hRf] at h

end Shift

section Gen

variable {χ}

/-- The adjoint of a permutation matrix of a bijection times the matrix is the identity. -/
theorem ofEquiv_adj_mul' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : (ofEquiv e)ᴴ * ofEquiv e = 1 := by
  rw [ofEquiv_adj, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]

/-- The generator arrow on the extended component preserves composites. -/
theorem genQ₂_comp' {A B D : Word Unit} {g : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B}
    {h : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim B D}
    (hg : g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B)
    (hh : h ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan B D) :
    genQ₂ χ g hg ≫ genQ₂ χ h hh =
      genQ₂ χ (h * g) ((extendAlphabet F₁ χ.ext.E χ.ext.t).comp_mem hg hh) :=
  (genQ₂_comp hg hh _).symm

/-- The generated map depends only on the matrix. -/
theorem genQ₂_congr {A B : Word Unit} {g h : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B}
    (hg : g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B)
    (hh : h ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B) (e : g = h) :
    genQ₂ χ g hg = genQ₂ χ h hh := by
  subst e; rfl

/-- The generated map of a left whiskering. -/
theorem genQ₂_whiskerLeft (A : Word Unit) {B D : Word Unit}
    {g : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim B D}
    (hg : g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan B D) :
    wQ₂ χ A ◁ genQ₂ χ g hg = genQ₂ χ (A := .tensor A B) (B := .tensor A D)
      ((1 : Matrix (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A)
        (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A) ℂ) ⊗ₖ g)
      ((extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem
        ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem A) hg) := by
  rw [genQ₂_tensor ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem A) hg, genQ₂_one]
  simp only [eQ₂, Iso.refl_hom, Iso.refl_inv]
  erw [Category.id_comp, Category.comp_id]
  exact (id_tensorHom _ _).symm

/-- The generated map of a right whiskering. -/
theorem genQ₂_whiskerRight {B D : Word Unit}
    {g : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim B D}
    (hg : g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan B D) (A : Word Unit) :
    genQ₂ χ g hg ▷ wQ₂ χ A = genQ₂ χ (A := .tensor B A) (B := .tensor D A)
      (g ⊗ₖ (1 : Matrix (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A)
        (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A) ℂ))
      ((extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem hg
        ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem A)) := by
  rw [genQ₂_tensor hg ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem A), genQ₂_one]
  simp only [eQ₂, Iso.refl_hom, Iso.refl_inv]
  erw [Category.id_comp, Category.comp_id]
  exact (tensorHom_id _ _).symm

/-- The inverse left unitor is a generated map. -/
theorem genQ₂_leftUnitor_inv (A : Word Unit) :
    (λ_ (wQ₂ χ A)).inv = genQ₂ χ (A := A) (B := .tensor .empty A)
      ((extendAlphabet F₁ χ.ext.E χ.ext.t).read' (.adjoint (.unitL A)))
      ((extendAlphabet F₁ χ.ext.E χ.ext.t).read_mem (.adjoint (.unitL A))) := by
  refine Iso.inv_ext ?_
  rw [← genQ₂_leftUnitor χ A]
  exact (genQ₂_comp' _ _).trans ((genQ₂_congr _ ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem _)
    (ofEquiv_adj_mul' _)).trans (genQ₂_one _))

/-- The inverse right unitor is a generated map. -/
theorem genQ₂_rightUnitor_inv (A : Word Unit) :
    (ρ_ (wQ₂ χ A)).inv = genQ₂ χ (A := A) (B := .tensor A .empty)
      ((extendAlphabet F₁ χ.ext.E χ.ext.t).read' (.adjoint (.unitR A)))
      ((extendAlphabet F₁ χ.ext.E χ.ext.t).read_mem (.adjoint (.unitR A))) := by
  refine Iso.inv_ext ?_
  rw [← genQ₂_rightUnitor χ A]
  exact (genQ₂_comp' _ _).trans ((genQ₂_congr _ ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem _)
    (ofEquiv_adj_mul' _)).trans (genQ₂_one _))

/-- The associator is a generated map. -/
theorem genQ₂_associator_hom (A B D : Word Unit) :
    (α_ (wQ₂ χ A) (wQ₂ χ B) (wQ₂ χ D)).hom = genQ₂ χ (A := .tensor (.tensor A B) D)
      (B := .tensor A (.tensor B D))
      ((extendAlphabet F₁ χ.ext.E χ.ext.t).read' (.assoc A B D))
      ((extendAlphabet F₁ χ.ext.E χ.ext.t).read_mem (.assoc A B D)) :=
  (genQ₂_associator χ A B D).symm

variable (χ) in
/-- The passage of two words as a matrix with the extras. -/
def crossMat₂ (W Y : Word Unit) :
    Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim (.tensor W Y) (.tensor Y W) :=
  Φ.passage.c W Y

/-- The crossing matrix lies in the span. -/
theorem crossMat₂_mem (W Y : Word Unit) :
    crossMat₂ χ W Y ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan (.tensor W Y) (.tensor Y W) :=
  homSpan_le_extend _ _ (Φ.passage.mem W Y)

variable (χ) in
/-- The reader of the code as a matrix with the extras. -/
def readerMat₂ :
    Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim (.tensor Structural.pair Structural.strand)
      Structural.strand :=
  Kin.reader

/-- The reader matrix lies in the span. -/
theorem readerMat₂_mem : readerMat₂ (Kin := Kin) χ ∈
    (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan (.tensor Structural.pair Structural.strand)
      Structural.strand :=
  homSpan_le_extend _ _ Kin.reader_mem

end Gen

section Bent

/-- The reader through the projection onto the code is the reader matrix. -/
theorem fromWord_reader :
    (fromWord Φ (codeRange Φ Kin) ▷ Φ.strandRange) ≫ readerRange Φ Kin =
      genMap (Φ := Φ) (A := .tensor Structural.pair Structural.strand) (B := Structural.strand)
        (Obj.ofMem Kin.reader Kin.reader_mem) := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_whiskerRight]
  change Kin.reader * (Kin.code ⊗ₖ Obj.read (wordP (F₁ := F₁) Structural.strand)) = Kin.reader
  rw [wordP_eq]
  exact Kin.reader_support

/-- The projection of the pair onto the code on the component with the extras. -/
abbrev codeProjC₂ : wQ₂ χ Structural.pair ⟶ codeC₂ χ :=
  (toExtComponent χ).map (K.inComponent χ (fromWord Φ (codeRange Φ Kin)))

/-- The code projection followed by the reader on the extended component is the generated map of
    the code reader. -/
theorem codeProj_reader₂ :
    (codeProjC₂ χ ▷ wQ₂ χ Structural.strand) ≫ readerC₂ χ =
      genQ₂ χ (A := .tensor Structural.pair Structural.strand) (B := Structural.strand) Kin.reader
        (homSpan_le_extend _ _ Kin.reader_mem) := by
  have h := congrArg (fun f => (toExtComponent χ).map (K.inComponent χ f)) (fromWord_reader (Kin := Kin))
  rw [inComponent_map_comp, inComponent_whiskerRight, Functor.map_comp,
    toExtComponent_whiskerRight] at h
  rw [toExtComponent_genQ]
  exact h

/-- The crossing of strand words is the generated map of the passage. -/
theorem crossQ₂_eq_genQ₂ (W Y : Word Unit) :
    crossQ₂ χ W Y = genQ₂ χ (Φ.passage.c W Y) (homSpan_le_extend _ _ (Φ.passage.mem W Y)) := by
  unfold crossQ₂
  erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]


/-- The code projection followed by the reader on the extended component is the generator arrow of
    the reader matrix. -/
theorem codeProj_reader₂' :
    (codeProjC₂ χ ▷ wQ₂ χ Structural.strand) ≫ readerC₂ χ =
      genQ₂ χ (readerMat₂ (Kin := Kin) χ) readerMat₂_mem :=
  codeProj_reader₂ χ

/-- The crossing on the extended component is the generator arrow of the crossing matrix. -/
theorem crossQ₂_eq_genQ₂' (W Y : Word Unit) :
    crossQ₂ χ W Y = genQ₂ χ (crossMat₂ χ W Y) (crossMat₂_mem W Y) :=
  crossQ₂_eq_genQ₂ χ W Y

/-- Reassociating the reading of a bent state through a projection. -/
theorem bent_reader_assoc {C : Type*} [Category C] [MonoidalCategory C] {V Z P Q : C}
    (f : 𝟙_ C ⟶ Z ⊗ P) (π : P ⟶ Q) (ρ : Q ⊗ V ⟶ V) :
    (λ_ V).inv ≫ ((f ≫ (Z ◁ π)) ▷ V) ≫ (α_ Z Q V).hom ≫ (Z ◁ ρ) =
      (λ_ V).inv ≫ (f ▷ V) ≫ (α_ Z P V).hom ≫ (Z ◁ ((π ▷ V) ≫ ρ)) := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    MonoidalCategory.whiskerLeft_comp]

end Bent

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
