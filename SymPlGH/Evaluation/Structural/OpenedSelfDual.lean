module

public import SymPlGH.Evaluation.Structural.OpenedComponentLaws
public import SymPlGH.Evaluation.Structural.OpenedCopy
public import SymPlGH.Evaluation.Symmetric.CodeDual

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened projectors are self-adjoint

See Theorem 17.5. The coend adjoint of `P̂_a = √d [K, ρ, p_a]` is
`√d [Kᘁ, cap(ρ†), p̄_a]`. The self-duality of the code carries `p_a` to its conjugate `p̄_a`, and
the reader bent by the Frobenius form `η_K† μ_K` of the code is the reader, so `P̂_a† = P̂_a`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- **The reader is the bend of its adjoint** by the Frobenius form of the code, on the code range. -/
def CapReading : Prop :=
  codeRange Φ Kin ◁ Φ.rangeDagger.adjoint (readerRange Φ Kin) ≫
      (α_ (codeRange Φ Kin) (codeRange Φ Kin) Φ.strandRange).inv ≫
        (mulRange Φ Kin ≫ Φ.rangeDagger.adjoint (unitRange Φ Kin)) ▷ Φ.strandRange ≫
          (λ_ Φ.strandRange).hom =
    readerRange Φ Kin

variable {K}

/-- Under the cap reading, the reader is the bend of its adjoint. -/
theorem reader_bend (hc : CapReading (Φ := Φ) (Kin := Kin)) :
    ((centralImage K.J).map K.codeDual ▷ Φ.strandRange) ≫
        capCoefficient (I := centralImage K.J) (ε_ K.code K.codeᘁ)
          (Φ.rangeDagger.adjoint K.reader) = K.reader := by
  have hg : Φ.rangeDagger.adjoint K.reader =
      Φ.rangeDagger.adjoint (readerRange Φ Kin) ≫ K.codeIso.inv ▷ Φ.strandRange := by
    rw [K.reader_real, Φ.rangeDagger.adjoint_comp, Φ.rangeDagger.adjoint_whiskerRight,
      K.codeIso_unitary]
  unfold capCoefficient
  rw [hg, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, K.codeDual_cap, K.reader_real]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, MonoidalCategory.tensorHom_def]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    id_whiskerRight, Category.id_comp]
  unfold CapReading at hc
  simp only [comp_whiskerRight, Category.assoc] at hc
  rw [hc]

/-- The monoidal structure on `K.Opened₁`. -/
local instance sdInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal

/-- **The opened projectors are self-adjoint** (Theorem 13.16). -/
theorem openedProjector_adjoint (hc : CapReading (Φ := Φ) (Kin := Kin))
    (d : ℕ) (a : K.Point) :
    K.openedDagger.adjoint (K.openedProjector d a) = K.openedProjector d a := by
  have e : K.openedDagger.adjoint (of (I := centralImage K.J) (F := K.fib) K.code K.reader (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib Φ.strandRange Φ.strandRange) =
      of (I := centralImage K.J) (F := K.fib) K.codeᘁ
        (capCoefficient (I := centralImage K.J) (ε_ K.code K.codeᘁ) (Φ.rangeDagger.adjoint K.reader))
        (K.daggerFibre.vectors.conjugate K.code (K.point a)) :=
    openedAdjoint_of Φ.rangeDagger K.daggerFibre.vectors K.daggerFibre.preserves _ _ _
  rw [openedProjector_of, map_smulₛₗ, Complex.conj_ofReal]
  erw [e]
  rw [← K.codeDual_point, ← of_balance, reader_bend hc]

/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance sdInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance sdInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

/-- **The projectors on the component are self-adjoint.** -/
theorem projC_adjoint (hc : CapReading (Φ := Φ) (Kin := Kin)) (d : ℕ)
    (a : K.Point) : (K.componentDagger χ).adjoint (K.projC χ d a) = K.projC χ d a :=
  congrArg (toComponent χ).map (openedProjector_adjoint hc d a)

/-- **The row identity from the exposed row** (for Lemma 17.16): for self-adjoint orthogonal projectors
resolving the strand, `Σ_b S_ab S_ab† = Δ (P̂_a ⊗ 1) Δ†`. -/
theorem row_of_exposed (hc : CapReading (Φ := Φ) (Kin := Kin))
    (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) (d : ℕ) (hd : 0 < d)
    (hm : K.ReaderAction d) (hu : K.UnitReading d) (s : ℂ)
    (exposed : ∀ a, K.copyC χ copy_mem ≫ (K.projC χ d a ▷ K.strandC χ) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem) = s • 𝟙 _) (a : K.Point) :
    (∑ b, (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b))) =
    s • 𝟙 _ := by
  have adj : ∀ b, (K.componentDagger χ).adjoint (K.projC χ d a ⊗ₘ K.projC χ d b) =
      K.projC χ d a ⊗ₘ K.projC χ d b := by
    intro b
    rw [MonoidalCategory.tensorHom_def, (K.componentDagger χ).adjoint_comp,
      (K.componentDagger χ).adjoint_whiskerLeft, (K.componentDagger χ).adjoint_whiskerRight,
      projC_adjoint χ hc, projC_adjoint χ hc, ← whisker_exchange]
  have idem : ∀ b, (K.projC χ d a ⊗ₘ K.projC χ d b) ≫ (K.projC χ d a ⊗ₘ K.projC χ d b) =
      K.projC χ d a ⊗ₘ K.projC χ d b := by
    intro b
    rw [tensorHom_comp_tensorHom]
    simp only [projC_mul K χ d hd hm, ↓reduceIte]
  have term : ∀ b, (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) =
      K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b) ≫
        (K.componentDagger χ).adjoint (K.copyC χ copy_mem) := by
    intro b
    rw [(K.componentDagger χ).adjoint_comp, adj, Category.assoc, ← Category.assoc _ _
      ((K.componentDagger χ).adjoint _), idem]
  simp_rw [term, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← tensor_sum, projC_sum K χ d hd hu,
    MonoidalCategory.tensorHom_id]
  exact exposed a

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
