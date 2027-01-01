module

public import SymPlGH.Problem.Marked.MarkedComponentFiniteQuery
public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics

/-!
# Select one actual tagged summand using its literal cross-word bundle

The restricted shore keeps the original tag fibres; the other shore is
copied once per tag. Each probe bridge is compiled to parallel copies
of the given cross label. The old mixed tables and their policies survive
unchanged, including returns and ordinary unary coupons.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.IsingAmbient SymPlGH.MixedRootedClass
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedBipartiteContext (crossPolicy)
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {C Q K : Type} [Fintype C] [Fintype Q] [Field K] {b u : ℕ}

/-- The same tag is read at every allowed binary occurrence of the direct sum. -/
def taggedComponentMatrices (M : Fin b → Matrix C C K) : Fin b → Matrix (Q × C) (Q × C) K :=
  fun label x y => if x.1 = y.1 then M label x.2 y.2 else 0

/-- Copy the unrestricted shore, and keep just the claimed original fibre
on the restricted shore. -/
def taggedComponentDomains (D : Fin 2 → Set C) (restricted : Fin 2) (tag : C → Q) : Fin 2 → Set (Q × C) :=
  fun shore => {x | x.2 ∈ D shore ∧ (shore = restricted → tag x.2 = x.1)}

end SymPlGH.TwoSorted
