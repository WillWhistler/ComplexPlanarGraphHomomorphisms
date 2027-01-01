module

public import SymPlGH.Evaluation.Odd.Structure.NativeSpan
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastCentreRead

/-!
# Every map of the words over the native span is native (Section 44)

See Section 44.

* `NativeSpan.mem_span_nativeAct`: **every map of the native span is a combination of actual maps**;
* `NativeSpan.aWords_mem_span`: **every map of the words over an alphabet in the native span is a combination of
  actual maps of the words** (`aWordsAct`): on the words over the native span, a natural map carries the realized
  actual states of one word into those of another by functoriality alone.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.NativeSpan

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors.Alpha
  SymPlGH.Evaluation.Odd.Record

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- **Every map of the native span is a combination of actual maps.** -/
theorem mem_span_nativeAct {X Y : NativeSpan act} (f : X ⟶ Y) :
    f ∈ Submodule.span ℂ {g | g ∈ (nativeAct act).actual} :=
  (Submodule.eq_top_iff'.mp
    (Submodule.span_span_coe_preimage (R := ℂ) (s := {g : X.obj ⟶ Y.obj | g ∈ act.actual}))) f

/-- **Every map of the words over an alphabet in the native span is a combination of actual maps of the words.** -/
theorem aWords_mem_span {L : Type} (f : L → NativeSpan act) {X Y : AWords f} (g : X ⟶ Y) :
    g ∈ Submodule.span ℂ {h | h ∈ (aWordsAct (nativeAct act) f).actual} := by
  have h1 := mem_span_nativeAct g.hom
  have h2 : g ∈ Submodule.map (InducedCategory.homLinearEquiv (R := ℂ) (X := X) (Y := Y)).symm.toLinearMap
      (Submodule.span ℂ {h | h ∈ (nativeAct act).actual}) := ⟨g.hom, h1, rfl⟩
  rw [← Submodule.span_image] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨h, hh, rfl⟩
  exact hh

end SymPlGH.Evaluation.Odd.Structure.NativeSpan
