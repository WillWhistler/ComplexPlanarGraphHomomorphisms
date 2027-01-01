module

public import SymPlGH.Evaluation.Symmetric.ZeroGradeReading

/-!
# The letter shift on the component with the extras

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

attribute [local instance] to_extended_additive to_extended_linear

variable (χ : K.ComponentDatum)

section Letter

variable (G : K.OpenedGrades χ)

/-- The code on the component with the extras. -/
abbrev codeC₂ : Component₂ χ := (toExtComponent χ).obj (K.rc χ (codeRange Φ Kin))

/-- The reader of the strand on the component with the extras. -/
abbrev readerC₂ : codeC₂ χ ⊗ wQ₂ χ (.letter ()) ⟶ wQ₂ χ (.letter ()) :=
  (toExtComponent χ).map (K.inComponent χ (readerRange Φ Kin))

/-- The opened point of the grade `a` on the component with the extras. -/
abbrev pointC₂ (a : G.Γ) : 𝟙_ (Component₂ χ) ⟶ codeC₂ χ :=
  (toExtComponent χ).map (K.codePointC χ (G.label a))

/-- The grade projection on the extended strand is the image of the grade projection of the
    component. -/
theorem gradeP₂_eq (a : G.Γ) : gradeP₂ χ G a = (toExtComponent χ).map (gradeC χ G a) := rfl

/-- The opened projector read through the point is the grade projector:
`√d λ⁻¹ (p_a ⊗ 1) ρ = P̂_a` Theorem 13.16. -/
theorem readProj_eq (a : G.Γ) :
    readProj (readerC₂ χ) (pointC₂ χ G) ((Real.sqrt G.d : ℝ) : ℂ) a = gradeP₂ χ G a := by
  have hs : gradeC χ G a = K.projC χ G.d (G.label a) := G.strand a
  have e : (toExtComponent χ).map (K.projC χ G.d (G.label a)) =
      ((Real.sqrt G.d : ℝ) : ℂ) • ((λ_ (wQ₂ χ (.letter ()))).inv ≫
        (pointC₂ χ G a ▷ wQ₂ χ (.letter ())) ≫ readerC₂ χ) := by
    rw [K.projC_eq χ, toExtComponent_map_smul]
    congr 1
    erw [Functor.map_comp, Functor.map_comp, toExtComponent_leftUnitor_inv,
      toExtComponent_whiskerRight]
    rfl
  rw [gradeP₂_eq, hs, e]
  rfl

section Shapes

variable {χ}

/-- The functor to the extended component carries the Frobenius law to the Frobenius law. -/
theorem toExtComponent_frob {A : K.Component χ} (μ : A ⊗ A ⟶ A) (Δ : A ⟶ A ⊗ A)
    (h : μ ≫ Δ = (Δ ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ μ)) :
    (toExtComponent χ).map μ ≫ (toExtComponent χ).map Δ =
      ((toExtComponent χ).map Δ ▷ (toExtComponent χ).obj A) ≫
        (α_ ((toExtComponent χ).obj A) ((toExtComponent χ).obj A) ((toExtComponent χ).obj A)).hom ≫
        ((toExtComponent χ).obj A ◁ (toExtComponent χ).map μ) := by
  have h' := congrArg (toExtComponent χ).map h
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, toExtComponent_whiskerRight,
    toExtComponent_whiskerLeft, toExtComponent_associator_hom] at h'
  exact h'

/-- The functor to the extended component carries the counit law to the counit law. -/
theorem toExtComponent_counit {A : K.Component χ} (Δ : A ⟶ A ⊗ A) (ε : A ⟶ 𝟙_ _)
    (h : Δ ≫ (A ◁ ε) ≫ (ρ_ A).hom = 𝟙 A) :
    (toExtComponent χ).map Δ ≫ ((toExtComponent χ).obj A ◁ (toExtComponent χ).map ε) ≫
      (ρ_ ((toExtComponent χ).obj A)).hom = 𝟙 _ := by
  have h' := congrArg (toExtComponent χ).map h
  rw [Functor.map_comp, Functor.map_comp, toExtComponent_whiskerLeft,
    toExtComponent_rightUnitor_hom, CategoryTheory.Functor.map_id] at h'
  exact h'

/-- The functor to the extended component carries the copy law of a point to the copy law. -/
theorem toExtComponent_copy {A : K.Component χ} (p : 𝟙_ (K.Component χ) ⟶ A) (Δ : A ⟶ A ⊗ A)
    (h : p ≫ Δ = (λ_ (𝟙_ _)).inv ≫ (p ⊗ₘ p)) :
    (toExtComponent χ).map p ≫ (toExtComponent χ).map Δ =
      (λ_ ((toExtComponent χ).obj (𝟙_ (K.Component χ)))).inv ≫
        ((toExtComponent χ).map p ⊗ₘ (toExtComponent χ).map p :
          (toExtComponent χ).obj (𝟙_ _) ⊗ (toExtComponent χ).obj (𝟙_ _) ⟶
            (toExtComponent χ).obj A ⊗ (toExtComponent χ).obj A) := by
  have h' := congrArg (toExtComponent χ).map h
  rw [Functor.map_comp, Functor.map_comp, toExtComponent_map_tensorHom,
    toExtComponent_leftUnitor_inv] at h'
  exact h'

/-- The functor to the extended component carries an action law to an action law. -/
theorem toExtComponent_action {A V : K.Component χ} (μ : A ⊗ A ⟶ A) (ρ : A ⊗ V ⟶ V) (c : ℂ)
    (h : (μ ▷ V) ≫ ρ = c • ((α_ A A V).hom ≫ (A ◁ ρ) ≫ ρ)) :
    ((toExtComponent χ).map μ ▷ (toExtComponent χ).obj V) ≫ (toExtComponent χ).map ρ =
      c • ((α_ ((toExtComponent χ).obj A) ((toExtComponent χ).obj A) ((toExtComponent χ).obj V)).hom ≫
        ((toExtComponent χ).obj A ◁ (toExtComponent χ).map ρ) ≫ (toExtComponent χ).map ρ) := by
  have h' := congrArg (toExtComponent χ).map h
  rw [Functor.map_comp, toExtComponent_map_smul, Functor.map_comp, Functor.map_comp,
    toExtComponent_whiskerRight, toExtComponent_whiskerLeft, toExtComponent_associator_hom] at h'
  exact h'

/-- The functor to the extended component carries the right unit law to the right unit law. -/
theorem toExtComponent_unitR {V : K.Component χ} (η : 𝟙_ (K.Component χ) ⟶ V) (m : V ⊗ V ⟶ V)
    (h : (ρ_ V).inv ≫ (V ◁ η) ≫ m = 𝟙 V) :
    (ρ_ ((toExtComponent χ).obj V)).inv ≫ ((toExtComponent χ).obj V ◁ (toExtComponent χ).map η) ≫
      (toExtComponent χ).map m = 𝟙 _ := by
  have h' := congrArg (toExtComponent χ).map h
  rw [Functor.map_comp, Functor.map_comp, toExtComponent_rightUnitor_inv,
    toExtComponent_whiskerLeft, CategoryTheory.Functor.map_id] at h'
  exact h'

/-- The functor to the extended component carries the associativity law to the associativity law. -/
theorem toExtComponent_assoc {V : K.Component χ} (m : V ⊗ V ⟶ V)
    (h : (α_ V V V).inv ≫ (m ▷ V) ≫ m = (V ◁ m) ≫ m) :
    (α_ ((toExtComponent χ).obj V) ((toExtComponent χ).obj V) ((toExtComponent χ).obj V)).inv ≫
        ((toExtComponent χ).map m ▷ (toExtComponent χ).obj V) ≫ (toExtComponent χ).map m =
      ((toExtComponent χ).obj V ◁ (toExtComponent χ).map m) ≫ (toExtComponent χ).map m := by
  have h' := congrArg (toExtComponent χ).map h
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, toExtComponent_associator_inv,
    toExtComponent_whiskerRight, toExtComponent_whiskerLeft] at h'
  exact h'

end Shapes

/-- The product of the code on the component with the extras. -/
abbrev codeMulC₂ : codeC₂ χ ⊗ codeC₂ χ ⟶ codeC₂ χ :=
  (toExtComponent χ).map (K.inC χ (mulRange Φ Kin))

/-- The coproduct of the code on the component with the extras. -/
abbrev codeComulC₂ : codeC₂ χ ⟶ codeC₂ χ ⊗ codeC₂ χ :=
  (toExtComponent χ).map (K.inC χ (Φ.rangeDagger.adjoint (mulRange Φ Kin)))

/-- The counit of the code on the component with the extras. -/
abbrev codeCounitC₂ : codeC₂ χ ⟶ 𝟙_ (Component₂ χ) :=
  (toExtComponent χ).map (K.inC χ (Φ.rangeDagger.adjoint (unitRange Φ Kin)))

set_option maxHeartbeats 300000 in
/-- The code multiplication satisfies the Frobenius relation. -/
theorem code_frob₂ : codeMulC₂ χ ≫ codeComulC₂ χ =
    (codeComulC₂ χ ▷ codeC₂ χ) ≫ (α_ _ _ _).hom ≫ (codeC₂ χ ◁ codeMulC₂ χ) :=
  (toExtComponent_frob (A := K.rc χ (codeRange Φ Kin)) _ _ (K.code_frobenius_c χ) :)

/-- The code comultiplication is counital. -/
theorem code_counit₂ : codeComulC₂ χ ≫ (codeC₂ χ ◁ codeCounitC₂ χ) ≫ (ρ_ _).hom = 𝟙 _ :=
  (toExtComponent_counit (A := K.rc χ (codeRange Φ Kin)) _ _ (K.code_counit_c χ) :)

/-- The code comultiplication copies the grade points. -/
theorem code_copy₂ (a : G.Γ) : pointC₂ χ G a ≫ codeComulC₂ χ =
    (λ_ (𝟙_ (Component₂ χ))).inv ≫ (pointC₂ χ G a ⊗ₘ pointC₂ χ G a) :=
  toExtComponent_copy _ _ (K.pointCopy χ (G.label a))

set_option maxHeartbeats 1300000 in
/-- The reader is an action of the code. -/
theorem code_action₂ (hk : ReaderActionKin (Kin := Kin) G.d) :
    (codeMulC₂ χ ▷ wQ₂ χ (.letter ())) ≫ readerC₂ χ =
      ((Real.sqrt G.d : ℝ) : ℂ) • ((α_ _ _ _).hom ≫ (codeC₂ χ ◁ readerC₂ χ) ≫ readerC₂ χ) :=
  (toExtComponent_action (A := K.rc χ (codeRange Φ Kin)) (V := K.strandC χ) _ _ _
    (K.reader_action_c χ G.d hk) :)

/-- The right unit law of the strand. -/
theorem strand_unitR₂ : (ρ_ (wQ₂ χ (.letter ()))).inv ≫
    (wQ₂ χ (.letter ()) ◁ (toExtComponent χ).map (unitC χ G)) ≫
    (toExtComponent χ).map (prodC χ G) = 𝟙 _ :=
  toExtComponent_unitR (V := K.strandC χ) _ _ (K.product_unit_c χ G.copy_mem G.unit_mem)

/-- The associativity of the strand. -/
theorem strand_assoc₂ :
    (α_ (wQ₂ χ (.letter ())) (wQ₂ χ (.letter ())) (wQ₂ χ (.letter ()))).inv ≫
      ((toExtComponent χ).map (prodC χ G) ▷ wQ₂ χ (.letter ())) ≫
      (toExtComponent χ).map (prodC χ G) =
    (wQ₂ χ (.letter ()) ◁ (toExtComponent χ).map (prodC χ G)) ≫ (toExtComponent χ).map (prodC χ G) :=
  toExtComponent_assoc (V := K.strandC χ) _ (K.product_assoc_c χ G.copy_mem)

end Letter

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
