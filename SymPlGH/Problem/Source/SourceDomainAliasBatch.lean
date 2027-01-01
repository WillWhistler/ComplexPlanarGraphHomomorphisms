module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.PrescribedDomainAliasReductions

/-!
# Costed aliases for prescribed-domain GH languages

The source's binary and unary label writers preserve the selected vertex
domains, endpoint policies, and planar promise. Unary relabeling also moves
reserved domain-indicator labels to the correct offset. Both are typed
one-query reductions with exact fixed-field recovery.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLabelLookupMachines
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension a b ut bt d : ℕ}

/-- Relabel binary occurrences while preserving the certified endpoint
policy and all ordinary unary and reserved domain labels. -/
def domainBinaryRelabelStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ρ : Fin a → Fin b) (M : Fin b → Matrix C C K)
    (U : Fin ut → C → K) (w : C → K) (D : Fin d → Set C)
    (BT : Fin a → Fin d → Fin d → Prop)
    (BS : Fin b → Fin d → Fin d → Prop)
    (T : Fin ut → Fin d → Prop)
    (hB : ∀ i x y, BT i x y → BS (ρ i) x y) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BT T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BS T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph BT T g} =>
        totalEvaluation (M ∘ ρ) (extendedUnaries U D) w g.val)
      (fun g : {g : MixedCode // EncodedGraph BS T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  let queries : MixedCode → List MixedCode := fun g => [g.relabelBinary (finTable ρ)]
  let hqueries : FP encoding encoding.list queries := by
    exact ((fp_relabelBinary (finTable ρ)).pair
      (fp_const encoding encoding.list [])).comp
        (PlanarHom.ListMutationMachines.fp_cons encoding)
  let hrec : FP (encoding.prod (numberFieldEncoding basis).list)
      (numberFieldEncoding basis)
      (fun pair : MixedCode × List K => pair.2.sum) :=
    (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph BT T) (EncodedGraph BS T)
    (totalEvaluation (M ∘ ρ) (extendedUnaries U D) w)
    (totalEvaluation M (extendedUnaries U D) w)
    queries (fun _ answers => answers.sum) hqueries hrec
  · intro g hg query hq
    have he : query = g.relabelBinary (finTable ρ) := List.mem_singleton.mp hq
    subst query
    exact hg.relabelBinaryAlias ρ hB
  · intro g hg
    have hv := (hg.planarValid BT T).1
    have hv' := relabelBinary_valid (finTable ρ) hv (lookup_finTable_lt ρ)
    change [totalEvaluation M (extendedUnaries U D) w
      (g.relabelBinary (finTable ρ))].sum =
        totalEvaluation (M ∘ ρ) (extendedUnaries U D) w g
    rw [totalEvaluation_valid (M ∘ ρ) (extendedUnaries U D) w g hv]
    simpa only [List.sum_cons,List.sum_nil,add_zero,
      totalEvaluation_valid M (extendedUnaries U D) w _ hv'] using
      evaluate_relabelBinary g hv ρ M (extendedUnaries U D) w


/-- Relabel ordinary unary occurrences and adjust the reserved domain-label
offset without changing any typed domain or binary occurrence. -/
def domainUnaryRelabelStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ρ : Fin a → Fin b) (M : Fin bt → Matrix C C K)
    (U : Fin b → C → K) (w : C → K) (D : Fin d → Set C)
    (B : Fin bt → Fin d → Fin d → Prop)
    (TT : Fin a → Fin d → Prop)
    (TS : Fin b → Fin d → Prop)
    (hT : ∀ i x, TT i x → TS (ρ i) x) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B TT))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B TS))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B TT g} =>
        totalEvaluation M (extendedUnaries (U ∘ ρ) D) w g.val)
      (fun g : {g : MixedCode // EncodedGraph B TS g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  let lifted := liftUnaryAlias ρ d
  let queries : MixedCode → List MixedCode :=
    fun g => [g.relabelUnary (finTable lifted)]
  let hqueries : FP encoding encoding.list queries := by
    exact ((fp_relabelUnary (finTable lifted)).pair
      (fp_const encoding encoding.list [])).comp
        (PlanarHom.ListMutationMachines.fp_cons encoding)
  let hrec : FP (encoding.prod (numberFieldEncoding basis).list)
      (numberFieldEncoding basis)
      (fun pair : MixedCode × List K => pair.2.sum) :=
    (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph B TT) (EncodedGraph B TS)
    (totalEvaluation M (extendedUnaries (U ∘ ρ) D) w)
    (totalEvaluation M (extendedUnaries U D) w)
    queries (fun _ answers => answers.sum) hqueries hrec
  · intro g hg query hq
    have he : query = g.relabelUnary (finTable lifted) := List.mem_singleton.mp hq
    subst query
    exact hg.relabelUnaryAlias ρ hT
  · intro g hg
    have hv := (hg.planarValid B TT).1
    have hv' := relabelUnary_valid (finTable lifted) hv
      (lookup_finTable_lt lifted)
    change [totalEvaluation M (extendedUnaries U D) w
      (g.relabelUnary (finTable lifted))].sum =
        totalEvaluation M (extendedUnaries (U ∘ ρ) D) w g
    rw [totalEvaluation_valid M (extendedUnaries (U ∘ ρ) D) w g hv]
    simpa only [List.sum_cons,List.sum_nil,add_zero,
      totalEvaluation_valid M (extendedUnaries U D) w _ hv',
      lifted,extendedUnaries_comp_alias] using
      evaluate_relabelUnary g hv lifted M (extendedUnaries U D) w

end PlanarHom.Complexity.MixedCode
