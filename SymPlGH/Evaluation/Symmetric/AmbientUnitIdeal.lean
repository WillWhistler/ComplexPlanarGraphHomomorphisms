module

public import SymPlGH.Evaluation.Symmetric.AmbientTrace
public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal

/-!
# Every nonzero arrow of the ranges generates the unit

See Lemma 17.16 and Section 17 (the faithful expectation). In the
ranges of an alphabet with letter duals, a nonzero arrow `u : X ⟶ Y` generates the unit as a two-sided
tensor ideal (`extRange_unitInIdeal`): between the trace context of `X` and its adjoint, `u ≫ u*` has the
closed value `Tr (u u*) • 𝟙`, and `Tr (u u*) ≠ 0` for `u ≠ 0`. So every reading of generated maps in the
ranges has the property that its nonzero read maps generate the unit (`extRange_unitDetects`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open scoped Matrix ComplexOrder

variable (F₂ : Alphabet Unit) (D₂ : LetterDuals F₂)
include D₂

/-- **A nonzero arrow of the ranges generates the unit.** -/
theorem extRange_unitInIdeal {X Y : ExtRanges F₂} (u : X ⟶ Y) (hu : u ≠ 0) : UnitInIdeal u := by
  let t : ℂ := (Obj.read (DaggerKaroubi.underlying _ (u ≫ (extRangeDagger F₂).adjoint u))).trace
  have ht : t ≠ 0 := by
    intro h
    apply hu
    apply DaggerKaroubi.underlying_injective
    apply Obj.read_injective
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h
  have h := extRange_sand_trace F₂ D₂ X (u ≫ (extRangeDagger F₂).adjoint u)
  unfold Tensor.Opening.sand Tensor.Opening.ctx at h
  refine ⟨𝟙_ _, dualWordRange F₂ D₂ X, t⁻¹ • traceCtx F₂ D₂ X,
    (𝟙_ _ ◁ ((extRangeDagger F₂).adjoint u ▷ _)) ≫ (extRangeDagger F₂).adjoint (traceCtx F₂ D₂ X), ?_⟩
  have e : (t⁻¹ • traceCtx F₂ D₂ X) ≫ (𝟙_ _ ◁ (u ▷ dualWordRange F₂ D₂ X)) ≫
      (𝟙_ _ ◁ ((extRangeDagger F₂).adjoint u ▷ _)) ≫ (extRangeDagger F₂).adjoint (traceCtx F₂ D₂ X) =
      t⁻¹ • (traceCtx F₂ D₂ X ≫ (𝟙_ _ ◁ ((u ≫ (extRangeDagger F₂).adjoint u) ▷ dualWordRange F₂ D₂ X)) ≫
        (extRangeDagger F₂).adjoint (traceCtx F₂ D₂ X)) := by
    rw [Linear.smul_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [e, h, smul_smul, inv_mul_cancel₀ ht, one_smul]

end SymPlGH.Evaluation.Symmetric
