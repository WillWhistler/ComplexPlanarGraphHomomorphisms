module

public import SymPlGH.Problem.ReferenceFieldCoefficients
public import SymPlGH.Structure.Sheet.Extension

/-!
# Adjoining finitely many algebraic numbers to an exact field

Theorem 14.1 and Lemma 14.24: the table is read over one
exact field containing the field of the record frame, the orthonormal coordinates of the letters,
and the coordinates of the codes (the atoms of the codes divided by the square root of their common
rank, algebraic by `NativeUniformCodeModel.codeAtomProbeChart_algebraic`).

* `exists_overfieldValues`: a finite family of algebraic complex numbers lies in an exact
  overfield, compatibly with the complex embeddings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open PlanarCounting.Statement (ExactFieldPresentation)

/-- **Adjoining finitely many algebraic numbers** (Theorem 14.1): over an exact field `F₀`, an exact
field `F₁` with an embedding of `F₀` compatible with the complex embeddings, containing the given
algebraic complex numbers. -/
theorem exists_overfieldValues {E : Type} [Fintype E] (F₀ : ExactFieldPresentation) (v : E → ℂ)
    (alg : ∀ e, IsAlgebraic ℚ (v e)) :
    ∃ (F₁ : ExactFieldPresentation) (old : F₀.K →ₐ[ℚ] F₁.K) (w : E → F₁.K),
      (∀ z, F₁.complexEmbedding (old z) = F₀.complexEmbedding z) ∧ ∀ e, F₁.complexEmbedding (w e) = v e := by
  obtain ⟨F₁, old, weight, -, old_read, weightRead, -⟩ :=
    SymPlGH.exists_exact_referenceCoefficients (instructions := 0) F₀ SymPlGH.Bridge.qbarComplexEmbedding
      v (fun i => i.elim0) alg (fun i => i.elim0)
  refine ⟨F₁, old, weight, fun z => ?_, weightRead⟩
  change SymPlGH.Bridge.qbarComplexEmbedding (F₁.intoQbar (old z)) =
    SymPlGH.Bridge.qbarComplexEmbedding (F₀.intoQbar z)
  rw [old_read]

end SymPlGH.Record.Direct
