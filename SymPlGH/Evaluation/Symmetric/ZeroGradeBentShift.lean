module

public import SymPlGH.Evaluation.Symmetric.ZeroGradeBent

/-!
# A bent extra whose passage reads through the code has a letter shift

See Section 17. Let an extra `g : X → Y` be
the generated state `s` of a word `Z` followed by a generated map `κ : Z X → Y` of `F₁`,
`t_g = κ (s ⊗ 1) λ⁻¹`, and let the passage of the strand past `s` read through the code,
`c (1 ⊗ s) ρ⁻¹ = (1 ⊗ ρ_K) α (s' ⊗ 1) λ⁻¹` for a generated state `s'` of `Z` and the pair, with
`ρ_K` the reader (the bend that makes the two `V` ports of `W` adjacent). Then
the extra carries a bent presentation with its letter shift (`bentShift_of_reading`): the crossing
of every word is natural for `κ` (it is the reading of the braiding of the unit component,
`crossQ₂_natural_right`), and the shift is `letterShift_of_reading` for the reading state
`s' (1 ⊗ π_K)` of `Z` and the code.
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

/-- **The crossing of a word is natural for every generated map of `F₁`** in its second
variable: it is the reading of the braiding of the unit component. -/
theorem crossQ₂_natural_right (W : Word Unit) {A B : Word Unit} {m : Word.Mat F₁.dim A B}
    (hm : m ∈ F₁.homSpan A B) :
    (wQ₂ χ W ◁ genQ₂ χ m (homSpan_le_extend _ _ hm)) ≫ crossQ₂ χ W B =
      crossQ₂ χ W A ≫ (genQ₂ χ m (homSpan_le_extend _ _ hm) ▷ wQ₂ χ W) := by
  have h := congrArg (toExtComponent χ).map (BraidedCategory.braiding_naturality_right (wQ K χ W)
    (genQ K χ (Obj.ofMem (X := ⟨A⟩) (Y := ⟨B⟩) m hm)))
  rw [Functor.map_comp, Functor.map_comp, toExtComponent_whiskerLeft,
    toExtComponent_whiskerRight] at h
  rw [crossQ₂_eq, crossQ₂_eq, toExtComponent_genQ]
  exact h

/-- **The bend of an extra** read on the component with the extras: a matrix identity
`t = κ (s ⊗ 1) λ⁻¹` gives `t = L_s ≫ κ`. -/
theorem genQ₂_bend {X Y Z : Word Unit} {t : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim X Y}
    (ht : t ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan X Y)
    {s : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim .empty Z}
    (hs : s ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan .empty Z)
    {κ : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim (.tensor Z X) Y}
    (hκ : κ ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan (.tensor Z X) Y)
    (bend : t = κ * ((s ⊗ₖ (1 : Matrix (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim X)
      (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim X) ℂ)) *
      (ofEquiv (Equiv.uniqueProd (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim X) Unit))ᴴ)) :
    genQ₂ χ t ht = stL (genQ₂ χ s hs) (wQ₂ χ X) ≫ (eQ₂ χ Z X).inv ≫ genQ₂ χ κ hκ := by
  have e1 := genQ₂_leftUnitor_inv (χ := χ) X
  have e2 := genQ₂_whiskerRight hs X
  have e3 : genQ₂ χ _ ((extendAlphabet F₁ χ.ext.E χ.ext.t).read_mem (.adjoint (.unitL X))) ≫
      genQ₂ χ (A := .tensor .empty X) (B := .tensor Z X) _
        ((extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem hs
          ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem X)) ≫ genQ₂ χ κ hκ = genQ₂ χ t ht := by
    rw [← Category.assoc, genQ₂_comp', genQ₂_comp']
    exact (genQ₂_congr _ _ bend).symm
  exact e3.symm.trans ((congrArg₂ (· ≫ ·) e1.symm (congrArg₂ (· ≫ ·) e2.symm
    (Category.id_comp _).symm)).trans (Category.assoc _ _ _).symm)

/-- **The reading of the passage through the code**, from its matrix form
`c (1 ⊗ s) ρ⁻¹ = (1 ⊗ ρ_K) α (s' ⊗ 1) λ⁻¹`. -/
theorem genQ₂_passage_reads {Z : Word Unit}
    {s : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim .empty Z}
    (hs : s ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan .empty Z)
    {s' : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim .empty (.tensor Z Structural.pair)}
    (hs' : s' ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan .empty (.tensor Z Structural.pair))
    (read : crossMat₂ χ Structural.strand Z *
        (((1 : Matrix (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand)
          (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand) ℂ) ⊗ₖ s) *
          (ofEquiv (Equiv.prodUnique
            (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand) Unit))ᴴ) =
      ((1 : Matrix (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Z)
          (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Z) ℂ) ⊗ₖ
          readerMat₂ (Kin := Kin) χ) *
        (ofEquiv (Equiv.prodAssoc (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Z)
          (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.pair)
          (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand)) *
        ((s' ⊗ₖ (1 : Matrix (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand)
          (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand) ℂ)) *
          (ofEquiv (Equiv.uniqueProd
            (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand) Unit))ᴴ))) :
    stR (genQ₂ χ s hs) (wQ₂ χ Structural.strand) ≫ crossQ₂ χ Structural.strand Z =
      (λ_ (wQ₂ χ Structural.strand)).inv ≫
        ((genQ₂ χ s' hs' ≫ (wQ₂ χ Z ◁ codeProjC₂ χ)) ▷ wQ₂ χ Structural.strand) ≫
        (α_ (wQ₂ χ Z) (codeC₂ χ) (wQ₂ χ Structural.strand)).hom ≫ (wQ₂ χ Z ◁ readerC₂ χ) := by
  refine Eq.trans ?_ (bent_reader_assoc (Z := wQ₂ χ Z) (P := wQ₂ χ Structural.pair)
    (Q := codeC₂ χ) (V := wQ₂ χ Structural.strand) (genQ₂ χ s' hs') (codeProjC₂ χ)
    (readerC₂ χ)).symm
  rw [codeProj_reader₂' χ]
  have eρ := genQ₂_rightUnitor_inv (χ := χ) Structural.strand
  have ew := genQ₂_whiskerLeft Structural.strand hs
  have ec := crossQ₂_eq_genQ₂' χ Structural.strand Z
  have eU := genQ₂_leftUnitor_inv (χ := χ) Structural.strand
  have ew' := genQ₂_whiskerRight hs' Structural.strand
  have eα := genQ₂_associator_hom (χ := χ) Z Structural.pair Structural.strand
  have ew'' := genQ₂_whiskerLeft Z (readerMat₂_mem (Kin := Kin) (χ := χ))
  have eL : genQ₂ χ _ ((extendAlphabet F₁ χ.ext.E χ.ext.t).read_mem (.adjoint (.unitR Structural.strand))) ≫
      genQ₂ χ (A := .tensor Structural.strand .empty) (B := .tensor Structural.strand Z) _
        ((extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem
          ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem Structural.strand) hs) ≫
      genQ₂ χ (crossMat₂ χ Structural.strand Z) (crossMat₂_mem _ _) =
      genQ₂ χ _ ((extendAlphabet F₁ χ.ext.E χ.ext.t).comp_mem
        ((extendAlphabet F₁ χ.ext.E χ.ext.t).comp_mem
          ((extendAlphabet F₁ χ.ext.E χ.ext.t).read_mem (.adjoint (.unitR Structural.strand)))
          ((extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem
            ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem Structural.strand) hs))
        (crossMat₂_mem Structural.strand Z)) := by
    rw [← Category.assoc, genQ₂_comp', genQ₂_comp']
  have eR : genQ₂ χ _ ((extendAlphabet F₁ χ.ext.E χ.ext.t).read_mem (.adjoint (.unitL Structural.strand))) ≫
      genQ₂ χ (A := .tensor .empty Structural.strand)
        (B := .tensor (.tensor Z Structural.pair) Structural.strand) _
        ((extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem hs'
          ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem Structural.strand)) ≫
      genQ₂ χ _ ((extendAlphabet F₁ χ.ext.E χ.ext.t).read_mem (.assoc Z Structural.pair Structural.strand)) ≫
      genQ₂ χ (A := .tensor Z (.tensor Structural.pair Structural.strand))
        (B := .tensor Z Structural.strand) _
        ((extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem
          ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem Z)
          (readerMat₂_mem (Kin := Kin) (χ := χ))) =
      genQ₂ χ _ ((extendAlphabet F₁ χ.ext.E χ.ext.t).comp_mem
        ((extendAlphabet F₁ χ.ext.E χ.ext.t).comp_mem
          ((extendAlphabet F₁ χ.ext.E χ.ext.t).comp_mem
            ((extendAlphabet F₁ χ.ext.E χ.ext.t).read_mem (.adjoint (.unitL Structural.strand)))
            ((extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem hs'
              ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem Structural.strand)))
          ((extendAlphabet F₁ χ.ext.E χ.ext.t).read_mem (.assoc Z Structural.pair Structural.strand)))
        ((extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem
          ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem Z)
          (readerMat₂_mem (Kin := Kin) (χ := χ)))) := by
    rw [← Category.assoc, ← Category.assoc, genQ₂_comp', genQ₂_comp', genQ₂_comp']
  exact (Category.assoc _ _ _).trans ((congrArg₂ (· ≫ ·) eρ (congrArg₂ (· ≫ ·) ew ec)).trans
    (eL.trans ((genQ₂_congr _ _ (by simpa only [Matrix.mul_assoc, Alphabet.read'] using read)).trans
      (eR.symm.trans (congrArg₂ (· ≫ ·) eU.symm (congrArg₂ (· ≫ ·) ew'.symm
      (congrArg₂ (· ≫ ·) eα.symm ew''.symm)))))))

section Rank

attribute [local instance] to_extended_additive to_extended_linear

variable (G : K.OpenedGrades χ)

/-- **The rank of the opened grades is the rank of the reader action**: if the reader is an action
of the code up to `√d`, the opened projectors normalised by `√d` are idempotent, and so are the
grade projectors normalised by `√(G.d)`; both are multiples of one nonzero arrow, so `G.d = d`. -/
theorem grades_d_eq {d : ℕ} (hd : 0 < d) (hk : ReaderActionKin (Kin := Kin) d) : G.d = d := by
  set R := (λ_ (K.strandC χ)).inv ≫ (K.codePointC χ (G.label 1) ▷ K.strandC χ) ≫
    K.inComponent χ (readerRange Φ Kin) with hRdef
  have hP : K.projC χ G.d (G.label 1) = ((Real.sqrt G.d : ℝ) : ℂ) • R := K.projC_eq χ _ _
  have hQ : K.projC χ d (G.label 1) = ((Real.sqrt d : ℝ) : ℂ) • R := K.projC_eq χ _ _
  have iP : K.projC χ G.d (G.label 1) ≫ K.projC χ G.d (G.label 1) = K.projC χ G.d (G.label 1) := by
    have h := G.grades.idempotent (K.strandC χ) 1
    rwa [G.strand 1] at h
  have iQ := K.projC_mul χ d hd (K.readerAction_of d hd hk) (G.label 1) (G.label 1)
  rw [ite_eq_left rfl] at iQ
  have hR : R ≠ 0 := by
    intro h0
    apply G.P_ne_zero 1
    change (G.grades.projection 1).app (K.strandC χ) = 0
    rw [G.strand 1]
    change K.projC χ G.d (G.label 1) = 0
    rw [hP, h0, smul_zero]
  have hx : ((Real.sqrt G.d : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt G.d := Real.sqrt_pos.mpr (by exact_mod_cast G.d_pos)
    exact_mod_cast this.ne'
  have hy : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    exact_mod_cast this.ne'
  set x : ℂ := ((Real.sqrt G.d : ℝ) : ℂ)
  set y : ℂ := ((Real.sqrt d : ℝ) : ℂ)
  rw [hP, Linear.smul_comp, Linear.comp_smul, smul_smul] at iP
  rw [hQ, Linear.smul_comp, Linear.comp_smul, smul_smul] at iQ
  -- `R ≫ R = y⁻¹ R`
  have RR : R ≫ R = y⁻¹ • R := by
    have := congrArg (fun f => (y * y)⁻¹ • f) iQ
    simp only [smul_smul] at this
    rw [inv_mul_cancel₀ (mul_ne_zero hy hy), one_smul] at this
    rw [this]
    congr 1
    field_simp
  rw [RR, smul_smul] at iP
  have hxy : x * x * y⁻¹ - x = 0 := by
    by_contra hne
    apply hR
    have : (x * x * y⁻¹ - x) • R = 0 := by rw [sub_smul, iP, sub_self]
    exact (smul_eq_zero.mp this).resolve_left hne
  have hxy' : x = y := by
    have h2 : x * (x * y⁻¹ - 1) = 0 := by rw [← hxy]; ring
    have h3 := (mul_eq_zero.mp h2).resolve_left hx
    have h4 : x * y⁻¹ = 1 := sub_eq_zero.mp h3
    field_simp at h4
    exact h4
  have hreal : Real.sqrt G.d = Real.sqrt d := Complex.ofReal_injective hxy'
  have hsq := congrArg (fun r => r ^ 2) hreal
  simp only [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact_mod_cast hsq

end Rank

section Presentation

variable (G : K.OpenedGrades χ)

/-- **A bent extra whose passage reads through the code has a letter shift** (Section 17 for one
extra): from `t_g = κ (s ⊗ 1) λ⁻¹` with `s` a generated state of `Z` and `κ` a generated map of
`F₁`, and `c (1 ⊗ s) ρ⁻¹ = (1 ⊗ ρ_K) α (s' ⊗ 1) λ⁻¹` for a generated state `s'` of `Z` and the pair,
the extra has a bent presentation with its letter shift. -/
def bentShift_of_reading (hk : ReaderActionKin (Kin := Kin) G.d) {X Y : Word Unit}
    (g : χ.ext.E X Y) {Z : Word Unit}
    (s : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim .empty Z)
    (hs : s ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan .empty Z)
    (κ : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim (.tensor Z X) Y)
    (hκ : κ ∈ F₁.homSpan (.tensor Z X) Y)
    (bend : χ.ext.t g = κ * ((s ⊗ₖ (1 : Matrix (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim X)
      (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim X) ℂ)) *
        (ofEquiv (Equiv.uniqueProd (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim X) Unit))ᴴ))
    (s' : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim .empty (.tensor Z Structural.pair))
    (hs' : s' ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan .empty (.tensor Z Structural.pair))
    (read : crossMat₂ χ Structural.strand Z *
        (((1 : Matrix (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand)
          (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand) ℂ) ⊗ₖ s) *
          (ofEquiv (Equiv.prodUnique
            (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand) Unit))ᴴ) =
      ((1 : Matrix (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Z)
          (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Z) ℂ) ⊗ₖ
          readerMat₂ (Kin := Kin) χ) *
        (ofEquiv (Equiv.prodAssoc (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Z)
          (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.pair)
          (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand)) *
        ((s' ⊗ₖ (1 : Matrix (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand)
          (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand) ℂ)) *
          (ofEquiv (Equiv.uniqueProd
            (Word.Index (extendAlphabet F₁ χ.ext.E χ.ext.t).dim Structural.strand) Unit))ᴴ))) :
    BentShift χ G g where
  Z := Z
  σ := genQ₂ χ s hs
  κ := genQ₂ χ κ (homSpan_le_extend _ _ hκ)
  natural W := crossQ₂_natural_right χ W hκ
  bend := genQ₂_bend χ (extra_mem g) hs (homSpan_le_extend _ _ hκ) bend
  τ := (letterShift_of_reading χ G hk (genQ₂ χ s hs) _ (genQ₂_passage_reads χ hs hs' read)).choose
  τ_one :=
    (letterShift_of_reading χ G hk (genQ₂ χ s hs) _ (genQ₂_passage_reads χ hs hs' read)).choose_spec.1
  shift :=
    (letterShift_of_reading χ G hk (genQ₂ χ s hs) _ (genQ₂_passage_reads χ hs hs' read)).choose_spec.2

/-- `bentShift_of_reading` with the data read in the matrices of `F₁`. -/
def bentShiftOfReading₁ (hk : ReaderActionKin (Kin := Kin) G.d) {X Y : Word Unit}
    (g : χ.ext.E X Y) {Z : Word Unit} (s : Word.Mat F₁.dim .empty Z)
    (hs : s ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan .empty Z)
    (κ : Word.Mat F₁.dim (.tensor Z X) Y) (hκ : κ ∈ F₁.homSpan (.tensor Z X) Y)
    (bend : χ.ext.t g = κ * ((s ⊗ₖ (1 : Matrix (Word.Index F₁.dim X) (Word.Index F₁.dim X) ℂ)) *
      (ofEquiv (Equiv.uniqueProd (Word.Index F₁.dim X) Unit))ᴴ))
    (s' : Word.Mat F₁.dim .empty (.tensor Z Structural.pair))
    (hs' : s' ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan .empty (.tensor Z Structural.pair))
    (read : Φ.passage.c Structural.strand Z *
        (((1 : Matrix (Word.Index F₁.dim Structural.strand) (Word.Index F₁.dim Structural.strand) ℂ)
          ⊗ₖ s) * (ofEquiv (Equiv.prodUnique (Word.Index F₁.dim Structural.strand) Unit))ᴴ) =
      ((1 : Matrix (Word.Index F₁.dim Z) (Word.Index F₁.dim Z) ℂ) ⊗ₖ Kin.reader) *
        (ofEquiv (Equiv.prodAssoc (Word.Index F₁.dim Z) (Word.Index F₁.dim Structural.pair)
          (Word.Index F₁.dim Structural.strand)) *
        ((s' ⊗ₖ (1 : Matrix (Word.Index F₁.dim Structural.strand)
          (Word.Index F₁.dim Structural.strand) ℂ)) *
          (ofEquiv (Equiv.uniqueProd (Word.Index F₁.dim Structural.strand) Unit))ᴴ))) :
    BentShift χ G g :=
  bentShift_of_reading χ G hk g s hs κ hκ bend s' hs' read

end Presentation

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
