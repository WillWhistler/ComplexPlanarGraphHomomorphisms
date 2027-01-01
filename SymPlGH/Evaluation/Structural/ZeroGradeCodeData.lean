module

public import SymPlGH.Evaluation.Structural.CodeRangeLaws
public import SymPlGH.Evaluation.Structural.OpenedPointCopy
public import SymPlGH.Evaluation.Structural.OpenedCodeNeutral
public import SymPlGH.Evaluation.Structural.OpenedSelfDual
public import SymPlGH.Evaluation.Structural.OpenedComponentLaws
public import SymPlGH.Evaluation.Structural.OpenedVacuum
public import SymPlGH.Evaluation.Symmetric.CodeMonodromy

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code data of the grade shift on a unit component

See Section 17. On a
unit component of the first opening, the code range `K` with its product `μ`, coproduct `Δ = μ†`
and counit `ε = η†` satisfies the Frobenius law (`code_frobenius_c`) and the counit law
(`code_counit_c`), the opened points are copied by `Δ` (`pointCopy`), and the reader is an action of
the code up to `√d` (`reader_action_c`). These are the code inputs of
`ZeroGrade.letter_shift_of_reader`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance zcInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance zcInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance zcInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance zcInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

/-- **The Frobenius law of the code on the component.** -/
theorem code_frobenius_c :
    K.inC χ (mulRange Φ Kin) ≫ K.inC χ (Φ.rangeDagger.adjoint (mulRange Φ Kin)) =
      (K.inC χ (Φ.rangeDagger.adjoint (mulRange Φ Kin)) ▷ K.rc χ (codeRange Φ Kin)) ≫
        (α_ (K.rc χ (codeRange Φ Kin)) (K.rc χ (codeRange Φ Kin)) (K.rc χ (codeRange Φ Kin))).hom ≫
          (K.rc χ (codeRange Φ Kin) ◁ K.inC χ (mulRange Φ Kin)) := by
  have h := congrArg (K.inC χ) (mulRange_frobenius Kin)
  rw [inC_comp, inC_comp, inC_comp, inC_whiskerRight, inC_whiskerLeft] at h
  exact h

/-- **The counit law of the code on the component.** -/
theorem code_counit_c :
    K.inC χ (Φ.rangeDagger.adjoint (mulRange Φ Kin)) ≫
        (K.rc χ (codeRange Φ Kin) ◁ K.inC χ (Φ.rangeDagger.adjoint (unitRange Φ Kin))) ≫
          (ρ_ (K.rc χ (codeRange Φ Kin))).hom = 𝟙 _ := by
  have h := congrArg (K.inC χ) (mulRange_counit Kin)
  rw [inC_comp, inC_comp, inC_whiskerLeft] at h
  refine h.trans ?_
  unfold inC
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

set_option maxHeartbeats 520000 in
/-- **The reader is an action of the code on the component**, up to `√d`. -/
theorem reader_action_c (d : ℕ) (hk : ReaderActionKin (Kin := Kin) d) :
    (K.inComponent χ (mulRange Φ Kin) ▷ K.strandC χ) ≫ K.inComponent χ (readerRange Φ Kin) =
      ((Real.sqrt d : ℝ) : ℂ) • ((α_ _ _ _).hom ≫
        ((toComponent χ).obj (codeRange Φ Kin) ◁ K.inComponent χ (readerRange Φ Kin)) ≫
          K.inComponent χ (readerRange Φ Kin)) := by
  have h1 := congrArg (K.inComponent χ) hk
  rw [inComponent_map_comp, inComponent_smul, inComponent_map_comp, inComponent_map_comp,
    inComponent_whiskerRight, inComponent_whiskerLeft, inComponent_associator] at h1
  exact h1

/-- **The unit of the product of the strand on the component.** -/
theorem product_unit_c (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))
    (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F₁.homSpan .empty (.letter ())) :
    (ρ_ (K.strandC χ)).inv ≫ (K.strandC χ ◁ K.inComponent χ (strandUnit Φ unit_mem)) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem) = 𝟙 _ := by
  have h := congrArg (K.inComponent χ) (strandProduct_unit (Φ := Φ) copy_mem unit_mem)
  rw [inComponent_map_comp, inComponent_map_comp, inComponent_whiskerLeft, OpenedGrades.inComponent_id] at h
  rw [inComponent_adjoint]
  exact h

/-- **The product of the strand is associative on the component.** -/
theorem product_assoc_c (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) :
    (α_ (K.strandC χ) (K.strandC χ) (K.strandC χ)).inv ≫
        ((K.componentDagger χ).adjoint (K.copyC χ copy_mem) ▷ K.strandC χ) ≫
          (K.componentDagger χ).adjoint (K.copyC χ copy_mem) =
      (K.strandC χ ◁ (K.componentDagger χ).adjoint (K.copyC χ copy_mem)) ≫
        (K.componentDagger χ).adjoint (K.copyC χ copy_mem) := by
  have h := congrArg (K.inComponent χ) (strandProduct_assoc (Φ := Φ) copy_mem)
  rw [inComponent_map_comp, inComponent_map_comp, inComponent_map_comp, inComponent_whiskerRight,
    inComponent_whiskerLeft] at h
  rw [inComponent_adjoint]
  exact h

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
