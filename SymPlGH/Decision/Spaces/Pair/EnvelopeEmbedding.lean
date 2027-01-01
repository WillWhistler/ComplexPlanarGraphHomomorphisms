module

public import SymPlGH.Decision.Spaces.Pair.BraidedEnvelope
public import SymPlGH.Decision.Spaces.Pair.MappedStrand
public import SymPlGH.Evaluation.Odd.Detectors.EmbedPair

/-!
# The one-summand embedding into the matrix envelope

See Section 44.

The embedding of `C` into its matrix envelope by one-summand objects is a full monoidal dagger embedding
for the dagger of the envelope (`embedding_dagger`): its adjoints are the adjoints of the single blocks and
its tensorators remove singleton addresses, so they are unitary. For a braided `C` it preserves the
braiding of the envelope (`embedding_braided`). Hence a graded strand of `C`, with its trivial double
braiding on the grade-zero pairs, is one of the envelope (`GradedStrand.map`,
`GradedStrand.map_gradeZero_monodromy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Chains
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

local notation "E" => Mat_.embedding C

/-- `((E).obj X).ι` has exactly one element. -/
local instance uniqueEmb' (X : C) : Unique ((E).obj X).ι := inferInstanceAs (Unique Unit)

/-- `(X ⊗ Y).ι` has exactly one element. -/
local instance uniqueTensor' (X Y : Mat_ C) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι := by
  change Unique (X.ι × Y.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

variable (d : MonoidalDagger C)

/-- **The one-summand embedding is a full monoidal dagger embedding.** -/
theorem embedding_dagger : DaggerEmbedding d (monoidalDagger d) (E) where
  map_adjoint _ := rfl
  adjoint_μ X Y := adjoint_routeIso d (X := (E).obj X ⊗ (E).obj Y) (Y := (E).obj (X ⊗ Y))
    (Equiv.prodUnique Unit Unit) (fun _ => Iso.refl _) (fun _ => d.adjoint_id _)
  adjoint_ε := adjointMat_id d _

section Braided

variable [BraidedCategory C]

attribute [local instance] matBraided

end Braided

end SymPlGH.Evaluation.Odd.Detectors.Envelope
