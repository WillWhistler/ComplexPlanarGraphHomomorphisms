module

public import SymPlGH.Problem.SchurRatioSeparation
public import SymPlGH.Problem.Source.SourceSchurCapGramWitness
public import SymPlGH.Problem.Source.SourceDomainUnaryProductBatch

/-!
# A paid neutral unary from a non-torsion ratio

The uniform phase response at a twin pair is an explicit hypothesis on
the source table. The Schur feature retains its zeros, kills that phase,
and is paid by the original typed source language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open scoped Classical

variable {K : Type} [Field K]

/-- A fixed-field table is nonnegative in the displayed embedding. -/
def FieldTableNonnegative {X : Type} (embed : K →+* ℂ) (f : X → K) : Prop :=
  ∀ x, ∃ v : ℝ, 0 ≤ v ∧ embed (f x) = (v : ℂ)

/-- A placed unary is neutral on its physical twin classes and takes
two different positive values. Payment of its label is a separate
condition on the whole language. -/
def HasNeutralUnaryLabel {q u dt : ℕ} (embed : K →+* ℂ) (D : Fin dt → Set (Fin q))
    (twins : ∀ tag, D tag → D tag → Prop) (U : Fin u → Fin q → K)
    (T : Fin u → Fin dt → Prop) : Prop :=
  ∃ label : Fin u, ∃ tag : Fin dt, T label tag ∧
    (∀ x y : D tag, twins tag x y → U label x.val = U label y.val) ∧
    FieldTableNonnegative embed (fun x : D tag => U label x.val) ∧
    HasTwoDistinctPositiveValues embed (fun x : D tag => U label x.val)

namespace SupportedSchurFeature

variable {X : Type} {A : X → K} (F : SupportedSchurFeature A)

end SupportedSchurFeature

variable {Q W : Type} [Algebra ℚ K] {q dimension bt ut dt : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

end SymPlGH.TwoSorted
