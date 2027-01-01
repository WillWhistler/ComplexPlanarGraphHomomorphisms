module

public import SymPlGH.Problem.NeutralSchurUnary

/-!
# A paid neutral cap or Gram from a non-torsion ratio

The two Schur samples retain the physical rectangular support.
Their caps and Gram are paid by the typed interpolation and
substitution programs, with one placement policy per test.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TypedPendant
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.PrescribedDomains
open scoped Classical BigOperators Matrix

variable {K : Type} [Field K]

/-- A placed same-shore label represents a real nonnegative positive
semidefinite Gram with two distinct positive eigenvalues. Neutrality
is tested on the physical twin classes at both ports. -/
def HasNeutralGramLabel {q b dt : ℕ} (embed : K →+* ℂ) (D : Fin dt → Set (Fin q))
    (twins : ∀ tag, D tag → D tag → Prop) (M : Fin b → Matrix (Fin q) (Fin q) K)
    (B : Fin b → Fin dt → Fin dt → Prop) : Prop :=
  ∃ label : Fin b, ∃ tag : Fin dt, B label tag tag ∧
    (∀ x x' y y' : D tag, twins tag x x' → twins tag y y' →
      M label x.val y.val = M label x'.val y'.val) ∧
    ∃ G : Matrix (D tag) (D tag) ℝ,
      (∀ i j, embed (M label i.val j.val) = (G i j : ℂ)) ∧
      (∀ i j, 0 ≤ G i j) ∧
      ∃ positive : G.PosSemidef, ∃ i j,
        0 < positive.isHermitian.eigenvalues i ∧ 0 < positive.isHermitian.eigenvalues j ∧
        positive.isHermitian.eigenvalues i ≠ positive.isHermitian.eigenvalues j

variable {Q W : Type} [Algebra ℚ K] {q dimension bt ut dt : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

end SymPlGH.TwoSorted
