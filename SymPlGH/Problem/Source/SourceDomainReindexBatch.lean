module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.PrescribedDomainReindexReduction

/-!
# Bit-costed renumbering of domain tags

Relabel the reserved domain records while retaining the old
binary alphabet, ordinary unaries and edge directions.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.PrescribedDomains PlanarHom.FiniteLabelLookupMachines
open PlanarHom.Complexity.PairProjectionMachines SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension a b bt ut : ℕ}

/-- The structured finite query renumbering the domain tags of a source along `ρ`. -/
def domainReindexStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ρ : Fin a → Fin b) (M : Fin bt → Matrix C C K) (U : Fin ut → C → K)
    (w : C → K) (D : Fin b → Set C)
    (BT : Fin bt → Fin a → Fin a → Prop) (BS : Fin bt → Fin b → Fin b → Prop)
    (TT : Fin ut → Fin a → Prop) (TS : Fin ut → Fin b → Prop)
    (hB : ∀ l x y, BT l x y → BS l (ρ x) (ρ y))
    (hT : ∀ l x, TT l x → TS l (ρ x)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BT TT))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BS TS))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph BT TT g} =>
        totalEvaluation M (extendedUnaries U (D ∘ ρ)) w g.val)
      (fun g : {g : MixedCode // EncodedGraph BS TS g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  let lift := liftDomainAlias ρ ut
  let F := numberFieldEncoding basis
  apply sourceCertifiedBatchFiniteQuery encoding encoding F F
    (EncodedGraph BT TT) (EncodedGraph BS TS)
    (totalEvaluation M (extendedUnaries U (D ∘ ρ)) w)
    (totalEvaluation M (extendedUnaries U D) w)
    (fun g => [g.relabelUnary (finTable lift)]) (fun _ answers => answers.sum)
  · exact ((fp_relabelUnary (finTable lift)).pair
      (fp_const encoding encoding.list [])).comp (PlanarHom.ListMutationMachines.fp_cons encoding)
  · exact (fp_snd encoding F.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  · intro g legal query member
    obtain rfl := List.mem_singleton.mp member
    exact legal.reindexDomains ρ hB hT
  · intro g legal
    let valid := (legal.planarValid BT TT).1
    let renamed := relabelUnary_valid (finTable lift) valid (lookup_finTable_lt lift)
    rw [List.map_singleton, List.sum_singleton,
      totalEvaluation_valid M (extendedUnaries U D) w _ renamed,
      totalEvaluation_valid M (extendedUnaries U (D ∘ ρ)) w _ valid]
    simpa only [extendedUnaries_comp_domainAlias,lift] using
      evaluate_relabelUnary g valid lift M (extendedUnaries U D) w

end PlanarHom.Complexity.MixedCode
