module

public import SymPlGH.Problem.Actual.ActualCrossLaurentGrid
public import SymPlGH.Problem.Actual.ActualCrossLaurentAnchor

/-!
# Pure-grid monomial coordinates for the saturated cross group

The strict positive specialization fixes the site coordinates.
Its Laurent character identities then hold at every algebraic
parameter tuple.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement PlanarHom.Boolean
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

/-- The exponent of one physical entry in the pure grid. -/
def pureGridLaurentExponent {g m n k : ℕ}
    (left : Fin l ≃ Fin m × Cube k) (right : Fin r ≃ Fin n × Cube k)
    (base : Fin g → Multiplicative ℤ) (parameter : Fin k → Fin g → Multiplicative ℤ)
    (i : Fin l) (j : Fin r) (t : Fin g) : ℤ :=
  Multiplicative.toAdd
    ((base * ∏ h : Fin k, if (left i).2 h = (right j).2 h then 1 else parameter h) t)

/-- The Laurent dresser of a pure grid exponent at `(i, j)` is the base value times, for each cube
    coordinate where `i` and `j` differ, the value of that coordinate's parameter. -/
theorem laurentDresser_pureGrid_read {g m n k : ℕ}
    (left : Fin l ≃ Fin m × Cube k) (right : Fin r ≃ Fin n × Cube k)
    (base : Fin g → Multiplicative ℤ) (parameter : Fin k → Fin g → Multiplicative ℤ)
    (z : Fin g → Qbarˣ) (i : Fin l) (j : Fin r) :
    laurentDresser (pureGridLaurentExponent left right base parameter) z
        (leftDomainEquiv l r i,rightDomainEquiv l r j) =
      evalLaurentExponents z base *
        ∏ h : Fin k, if (left i).2 h = (right j).2 h then 1 else evalLaurentExponents z (parameter h) := by
  unfold laurentDresser
  simp only [Equiv.symm_apply_apply]
  change evalLaurentExponents z
    (base * ∏ h : Fin k, if (left i).2 h = (right j).2 h then 1 else parameter h) = _
  simp only [map_mul,map_prod,apply_ite,map_one]

/-- The Laurent exponents enumerate precisely the saturated relations. -/
theorem exists_actualCrossLaurentExponents
    (leftPositive : 0 < l) (rightPositive : 0 < r)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ (g m n k : ℕ) (left : Fin l ≃ Fin m × Cube k) (right : Fin r ≃ Fin n × Cube k)
      (base : Fin g → Multiplicative ℤ) (parameter : Fin k → Fin g → Multiplicative ℤ),
      ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
        ∃ z : Fin g → Qbarˣ, N = laurentDresser (pureGridLaurentExponent left right base parameter) z := by
  obtain ⟨g,m,n,k,left,right,base,parameter,form⟩ :=
    D.exists_actualCrossLaurentGrid leftPositive rightPositive reduced zeroFree notHard
  refine ⟨g,m,n,k,left,right,base,parameter,fun N => (form N).trans ⟨?_,?_⟩⟩
  · rintro ⟨z,read⟩
    refine ⟨z,?_⟩
    funext p
    obtain ⟨x,y⟩ := p
    obtain ⟨i,rfl⟩ := (leftDomainEquiv l r).surjective x
    obtain ⟨j,rfl⟩ := (rightDomainEquiv l r).surjective y
    exact (read i j).trans (laurentDresser_pureGrid_read left right base parameter z i j).symm
  · rintro ⟨z,rfl⟩
    exact ⟨z,laurentDresser_pureGrid_read left right base parameter z⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
