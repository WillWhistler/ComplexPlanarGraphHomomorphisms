module

public import SymPlGH.Problem.Ising.IsingTwinClassFiniteQuery
public import SymPlGH.Problem.Source.SourceTypedSupportWeightQuery

/-!
# Costed uniform class restrictions at a prescribed domain

An ordinary labelled plane graph can be evaluated on one domain of
a paid typed language. Every vertex receives that domain's indicator.
If the selected tables are pullbacks along uniform class fibres, the
same graph evaluates the class language after one scalar correction.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLabelLookupMachines
open PlanarHom.TypedSideSourceAccess (unaries_nil relabeled_valid)
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical

theorem evaluate_constantDomain_noUnaries
    {C K : Type} [Fintype C] [CommSemiring K] {b u dt : ℕ}
    (g : MixedCode) (valid : g.Valid b 0) (ordinary : g.Valid b u)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K) (D : Fin dt → Set C) (tag : Fin dt) :
    (withDomains (unaryTypes := u) g (fun _ => tag)).evaluate
      (withDomains_valid g ordinary _) M (extendedUnaries U D) (fun _ => 1) =
      g.evaluate valid (fun l (i j : D tag) => M l i.val j.val)
        (fun l : Fin 0 => l.elim0) (fun _ => 1) := by
  let proof := evaluate_subset_colors g valid M (D tag)
  rw [evaluate_withDomains g ordinary, ← proof]
  unfold evaluateRestricted evaluate
  apply Finset.sum_congr rfl
  intro σ _
  simp only [unaries_nil g valid, List.map_nil, List.prod_nil, mul_one, Finset.prod_const_one, one_mul]
  rw [indicator_product (R := K) D (fun _ => tag) σ]
  split <;> simp_all

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q b u dt n dimension : ℕ}

/-- Restrict all original graph vertices to a fixed tag, retaining
ordered edges and allowing every aliased label at that tag. -/
def constantDomainStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid n 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid n 0} =>
        totalEvaluation (fun l (i j : D tag) => M (labels l) i.val j.val)
          (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let relabeled (g : MixedCode) := g.relabelBinary (finTable labels)
  let query (g : MixedCode) := (relabeled g).withFreshDomains 0 (u + tag.val)
  let restricted (l : Fin b) : Matrix (D tag) (D tag) K := fun i j => M l i.val j.val
  have queryEq (g : MixedCode) :
      query g = withDomains (unaryTypes := u) (relabeled g) (fun _ => tag) := by
    unfold query withFreshDomains withDomains domainOccurrences
    congr 2
    simp only [Nat.sub_zero, Nat.zero_add]
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  have good (g : MixedCode) (hg : g.PlanarValid n 0) : EncodedGraph B T (query g) := by
    rw [queryEq]
    apply encodedInput_encode_withDomains (hg := relabeled_valid labels g hg.1)
    · constructor
      · intro e he
        change e ∈ g.edges.map (fun e => (e.1, e.2.1, lookup (finTable labels) e.2.2)) at he
        obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
        have hv := hg.1.1 old hold
        have key :
            (⟨lookup (finTable labels) old.2.2, lookup_finTable_lt labels _ hv.2.2⟩ : Fin b) =
              labels ⟨old.2.2, hv.2.2⟩ := Fin.ext (lookup_finTable labels ⟨old.2.2, hv.2.2⟩)
        change B ⟨lookup (finTable labels) old.2.2, _⟩ tag tag
        rw [key]
        exact placed _
      · intro old member
        have edgeFree : (relabeled g).unaries = [] := unaries_nil (relabeled g)
          (relabelBinary_valid _ hg.1 (lookup_finTable_lt labels))
        rw [edgeFree] at member
        exact (List.not_mem_nil member).elim
    · simpa only [relabeled, relabelBinary_underlying] using hg.2
  have write : FP encoding encoding query :=
    ((fp_const encoding BitEncoding.unaryNat 0).pair
      (fp_relabelBinary (finTable labels))).comp (fp_withFreshDomains (u + tag.val))
  apply sourceCertifiedBatchFiniteQuery encoding encoding
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid n 0) (EncodedGraph B T)
    (totalEvaluation (restricted ∘ labels) (fun l : Fin 0 => l.elim0) (fun _ => 1))
    (totalEvaluation M (extendedUnaries U D) (fun _ => 1))
    (fun g => [query g]) (fun _ answers => answers.sum)
    (write.comp (PlanarHom.FisherCodeMachines.fp_singleton encoding))
    ((fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis))
  · intro g hg out member
    have eq := List.mem_singleton.mp member
    rw [eq]
    exact good g hg
  · intro g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [queryEq, totalEvaluation_valid _ _ _ _
      (withDomains_valid (relabeled g) (relabeled_valid labels g hg.1) _),
      totalEvaluation_valid _ _ _ _ hg.1]
    rw [evaluate_constantDomain_noUnaries (relabeled g)
      (relabelBinary_valid _ hg.1 (lookup_finTable_lt labels)) (relabeled_valid labels g hg.1)
      M U D tag]
    exact evaluate_relabelBinary g hg.1 labels restricted (fun l : Fin 0 => l.elim0) (fun _ => 1)

/-- Uniform class fibres give costed access to a whole class palette
whose pullback tables are simultaneously placed at a prescribed tag. -/
def constantDomainClassPaletteStructuredFiniteQuery
    {I : Type} [Fintype I]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag)
    (classOf : D tag → I) (width : ℕ) (positive : 0 < width)
    (fibres : ∀ a : I, Nat.card {i : D tag // classOf i = a} = width)
    (Y : Fin n → Matrix I I K)
    (reads : ∀ l (i j : D tag), M (labels l) i.val j.val = Y l (classOf i) (classOf j)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid n 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid n 0} =>
        totalEvaluation Y (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  have domain := constantDomainStructuredFiniteQuery basis M U D B T labels tag placed
  have values :
      (fun l (i j : D tag) => M (labels l) i.val j.val : Fin n → Matrix (D tag) (D tag) K) =
        binaryColourPullback classOf Y := by
    funext l i j
    exact reads l i j
  rw [values] at domain
  exact domain.comp (uniformColourPullbackStructuredFiniteQuery basis classOf width positive fibres Y)

end PlanarHom.Complexity.MixedCode
