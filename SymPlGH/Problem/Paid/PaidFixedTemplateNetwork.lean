module

public import SymPlGH.Problem.Ordered.OrderedBalancedTemplate
public import SymPlGH.Problem.Balanced.BalancedProbeClosure
public import PlanarHom.FixedGadgetNetworkCompiler
public import PlanarHom.FixedGadgetNetworkSemantics
public import SymPlGH.Problem.Balanced.BalancedIndexedGadgetQuery

/-!
# A paid query for a drawn ordered template network

The source records the gate label and the ordered host vertices
of each gate. A drawing of the compiled incidence graph certifies
planarity. The exact compiler preserves the vertex charges and
sums each template's private colours locally.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.FixedGadgetNetwork

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.MultiGraph
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {b dim : ℕ}

/-- The template signatures are read at the stored port list of each gate. -/
def fixedTemplateNetworkValue (ts : List Template) (M : Fin b → Matrix C C K) (w : Network) : K :=
  ∑ σ : Fin w.base.vertices → C, factor w.base M Fin.elim0 σ *
    (w.gates.map (gateFactor ts M Fin.elim0 w.base.vertices σ)).prod

omit [Algebra ℚ K] in
/-- The total evaluation of a compiled valid fixed-template network is its network value. -/
theorem fixedTemplateNetworkValue_eq_totalEvaluation (ts : List Template) (M : Fin b → Matrix C C K)
    (w : Network) (valid : w.Valid ts b 0) :
    totalEvaluation M Fin.elim0 (fun _ => 1) (compile ts w) = fixedTemplateNetworkValue ts M w := by
  have compiled := compile_valid ts valid.2.1 w.base w.gates valid.1 le_rfl valid.2.2
  rw [totalEvaluation_valid _ _ _ _ compiled]
  simp only [evaluate,Finset.prod_const_one,one_mul]
  change (∑ σ : Fin (compile ts w).vertices → C, factor (compile ts w) M Fin.elim0 σ) = _
  rcases w with ⟨base,gates⟩
  simpa only [fixedTemplateNetworkValue, restrictColor_refl] using
    sum_factor_compile ts valid.2.1 M Fin.elim0 base.vertices base gates valid.1 le_rfl valid.2.2

end PlanarHom.FixedGadgetNetwork

namespace SymPlGH.OrderedBalancedTemplate

open PlanarHom.FixedGadgetNetwork PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open PlanarHom.EdgeSubstitution (BalancedGraphQuery)
open scoped Classical Matrix

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {a b dim n : ℕ}
variable {charge : Fin a → ℤ}

end SymPlGH.OrderedBalancedTemplate
