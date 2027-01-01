module

public import SymPlGH.Problem.Projecting.ProjectingSpiderChainLocal
/-!
# Small-arity spider chains

The arities zero and one emit no triangle; arity two emits one. These
cases test transformed unary placement and the first triangle weight.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators Classical

variable {q : ℕ} {L R E : Type}
variable (I : Incidence L R E) (legs : R → List E)
variable (H G : Matrix (Fin q) (Fin q) ℂ)
variable (g : R → Fin q → ℂ) (x : L → Fin q) (r : R)

/-- An isolated right vertex becomes one isolated internal vertex. -/
theorem chainLocalValue_nil (hlegs : legs r = []) :
    (∑ yr : Fin (chainInternalCount legs r) → Fin q,
      chainLocalWeight I legs H G g x r yr) =
      physicalChain H G (g r)
        ((legs r).map (fun e => x (I.left e))) := by
  classical
  have htri : (legs r).length - 1 = 0 := by simp [hlegs]
  have hint : chainInternalCount legs r = 1 := by
    simp [chainInternalCount, hlegs]
  haveI : IsEmpty (Fin ((legs r).length - 1)) := by
    rw [htri]
    infer_instance
  haveI : Unique (Fin (chainInternalCount legs r)) := by
    rw [hint]
    infer_instance
  simp [chainLocalWeight, chainLocalUnaryColour,
    hlegs, physicalChain]
  apply Fintype.sum_equiv
    (Equiv.funUnique (Fin (chainInternalCount legs r)) (Fin q))
  intro yr
  congr 1
  exact congrArg yr (Subsingleton.elim _ _)

end SymPlGH.ProjectingSpider
