module

public import SymPlGH.Statement.FiniteQbarPresentationExtension
public import SymPlGH.Statement.QbarComplexEmbedding
public import SymPlGH.Bridge.PresentationComplexEmbedding
public import SymPlGH.Statement.CoefficientFieldEmbedding

/-!
# One exact presentation for a finite algebraic complex family

An exact palette presentation can be enlarged by finitely many
algebraic complex constants. The old palette and its `Qbar` values
are carried through the same field embedding. All new constants use
the fixed complex embedding of `Qbar`.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.Statement

open SymPlGH.Bridge
open scoped Classical

/-- Adjoin a finite algebraic complex family to the original exact
palette presentation, retaining the old palette by field mapping. -/
theorem Presentation.exists_extension_for_finite_complex_family
    {d : ℕ} (P : Presentation d)
    {A : Type*} [Fintype A]
    (values : A → ℂ)
    (halgebraic : ∀ a, IsAlgebraic ℚ (values a)) :
    ∃ (R : Presentation d)
      (old : P.K →ₐ[ℚ] R.K)
      (lifted : A → R.K),
      (∀ x, R.intoQbar (old x) = P.intoQbar x) ∧
      (∀ a,
        qbarComplexEmbedding (R.intoQbar (lifted a)) =
          values a) ∧
      R.palette = P.palette.map old.toRingHom ∧
      R.denotation = P.denotation := by
  classical
  let qvalue : A → Qbar := fun a =>
    Classical.choose
      (qbarEmbed_surjective_on_algebraic
        qbarComplexEmbedding (values a) (halgebraic a))
  have hqvalue (a : A) :
      qbarComplexEmbedding (qvalue a) = values a :=
    Classical.choose_spec
      (qbarEmbed_surjective_on_algebraic
        qbarComplexEmbedding (values a) (halgebraic a))
  let constants : Finset Qbar := Finset.univ.image qvalue
  have hmem (a : A) : qvalue a ∈ constants :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  let old := P.intoExtendedQbarField constants
  let palette : Palette (P.extendedQbarField constants) d :=
    P.palette.map old.toRingHom
  let R := P.extendFiniteQbarConstants constants palette
  let lifted : A → R.K := fun a =>
    ⟨qvalue a, P.constant_mem_extendedQbarField
      constants (qvalue a) (hmem a)⟩
  refine ⟨R, old, lifted, ?_, ?_, ?_, ?_⟩
  · intro x
    exact P.extendFiniteQbarConstants_intoQbar
      constants palette x
  · intro a
    exact hqvalue a
  · rfl
  · exact denotation_fieldEmbedding P R old rfl
      (fun x => P.extendFiniteQbarConstants_intoQbar
        constants palette x)

end SymPlGH.Statement
