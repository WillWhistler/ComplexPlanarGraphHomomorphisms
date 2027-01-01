/-
The right-shore access construction adapts
`planar-homomorphisms-lean/PlanarHom/TypedSideSourceAccess.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceTypedSideAccessBatch
public import PlanarHom.TypedYFamilyTransport

/-!
# Costed right-shore source access

The binary source graph is retained on the right shore of the combined
colour domain. Every vertex, including an isolate, receives the right
intrinsic tag. The physical writer preserves the plane promise and
charges all query and answer bits.
-/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.TypedSideSourceAccessRight

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.TypedBipartiteContext
open PlanarHom.TypedSideSourceAccess
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FiniteLabelLookupMachines
open SymPlGH.Reduction.Exact

variable {x y n bt ut dimension : ℕ}
variable {K : Type} [Field K] [Algebra ℚ K]

private theorem map_val_finRange (m : ℕ) :
    (List.finRange m).map Fin.val = List.range m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simpa [List.finRange_succ_last, List.range_succ,
      List.map_append, List.map_map, ih]

/-- Relabel every binary edge and tag each original vertex as right-shore. -/
def prepareRight (index : Fin n → Fin bt) (ut : ℕ)
    (g : MixedCode) : MixedCode :=
  (g.relabelBinary (finTable index)).withFreshDomains 0 (ut + 1)

/-- Right preparation is polynomial-time computable. -/
theorem fp_prepareRight (index : Fin n → Fin bt) (ut : ℕ) :
    FP encoding encoding (prepareRight index ut) :=
  ((fp_const encoding BitEncoding.unaryNat 0).pair
    (fp_relabelBinary (finTable index))).comp
      (fp_withFreshDomains (ut + 1))

/-- Right preparation relabels binary edges and tags every vertex with the right domain. -/
theorem prepareRight_eq_withDomains
    (index : Fin n → Fin bt) (ut : ℕ) (g : MixedCode) :
    prepareRight index ut g =
      withDomains (unaryTypes := ut)
        (g.relabelBinary (finTable index))
        (fun _ => (1 : Fin 2)) := by
  unfold prepareRight withFreshDomains withDomains domainOccurrences
  congr 2
  simp only [Nat.sub_zero, Nat.zero_add, Fin.val_one]
  rw [List.ofFn_eq_map, ← map_val_finRange]
  simp only [List.map_map, Function.comp_def]

/-- The emitted graph satisfies the retained binary and unary policies. -/
theorem prepareRight_typed
    (index : Fin n → Fin bt)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (hYY : ∀ l, B (index l) 1 1)
    (g : MixedCode) (hg : g.PlanarValid n 0) :
    EncodedGraph B T (prepareRight index ut g) := by
  rw [prepareRight_eq_withDomains]
  apply encodedInput_encode_withDomains
    (hg := relabeled_valid index g hg.1)
  · constructor
    · intro e he
      change e ∈ g.edges.map
        (fun e => (e.1, e.2.1, lookup (finTable index) e.2.2)) at he
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
      have hv := hg.1.1 old hold
      change B ⟨lookup (finTable index) old.2.2, _⟩ 1 1
      have hi :
          (⟨lookup (finTable index) old.2.2,
            lookup_finTable_lt index _ hv.2.2⟩ : Fin bt) =
            index ⟨old.2.2, hv.2.2⟩ :=
        Fin.ext (lookup_finTable index ⟨old.2.2, hv.2.2⟩)
      rw [hi]
      exact hYY _
    · intro u hu
      have : u ∈ g.unaries := hu
      simp [unaries_nil g hg.1] at this
  · simpa only [relabelBinary_underlying] using hg.2

/-- The finite right colour chart in the combined domain. -/
def yColorEquiv (x y : ℕ) :
    Fin y ≃ (domains x y 1) :=
  Equiv.ofInjective (Fin.natAdd x) (Fin.natAdd_injective y x)

/-- Right colours are numbered after the left colours. -/
@[simp] theorem yColorEquiv_val (i : Fin y) :
    (yColorEquiv x y i).val = Fin.natAdd x i := rfl

/-- Right-only tags restrict the ambient evaluation to the original
right colour set. -/
theorem evaluate_const_right_domains
    {R : Type} [CommSemiring R]
    (g : MixedCode) (hg : g.Valid bt 0)
    (M : Fin bt → Matrix (Fin (x + y)) (Fin (x + y)) R)
    (U : Fin ut → Fin (x + y) → R) :
    (withDomains (unaryTypes := ut) g
      (fun _ => (1 : Fin 2))).evaluate
      (withDomains_valid g
        (show g.Valid bt ut from
          ⟨hg.1, by simp [unaries_nil g hg]⟩) _)
      M (extendedUnaries U (domains x y)) (fun _ => 1) =
    g.evaluate hg
      (fun l i j => M l (Fin.natAdd x i) (Fin.natAdd x j))
      (fun l : Fin 0 => l.elim0) (fun _ => 1) := by
  let hv : g.Valid bt ut :=
    ⟨hg.1, by simp [unaries_nil g hg]⟩
  rw [evaluate_withDomains g hv]
  have hind :
      evaluateRestricted g hv M U (fun _ => 1)
        (domains x y) (fun _ => (1 : Fin 2)) =
      g.evaluate hg M (fun l : Fin 0 => l.elim0)
        (indicator (domains x y 1)) := by
    unfold evaluateRestricted evaluate
    apply Finset.sum_congr rfl
    intro σ _
    simp only [unaries_nil g hg, List.map_nil, List.prod_nil,
      mul_one, Finset.prod_const_one, one_mul]
    have hi := indicator_product (R := R) (domains x y)
      (fun _ : Fin g.vertices => (1 : Fin 2)) σ
    rw [hi]
    split <;> simp_all
  rw [hind, evaluate_subset_colors g hg M (domains x y 1)]
  have he := (evaluate_color_equiv (yColorEquiv x y) g hg
    (fun l (i j : domains x y 1) => M l i.val j.val)
    (fun l : Fin 0 => l.elim0) (fun _ => 1)).symm
  have hu :
      (fun (l : Fin 0) (i : Fin y) =>
        (l.elim0 : domains x y 1 → R) (yColorEquiv x y i)) =
      (fun l : Fin 0 => l.elim0) := by
    funext l
    exact l.elim0
  simpa only [yColorEquiv_val, hu] using he

/-- A fixed family of right-shore matrices reduces by one certified
typed planar query to its retained source context. -/
def structuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin (x + y)) (Fin (x + y)) K)
    (U : Fin ut → Fin (x + y) → K)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (index : Fin n → Fin bt)
    (hYY : ∀ l, B (index l) 1 1) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid n 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // PlanarValid n 0 g} =>
        totalEvaluation
          (fun l i j => M (index l)
            (Fin.natAdd x i) (Fin.natAdd x j))
          (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U (domains x y))
          (fun _ => 1) g.val) := by
  let hqueries : FP encoding encoding.list
      (fun g => [prepareRight index ut g]) := by
    exact (fp_prepareRight index ut).pair
      (fp_const encoding encoding.list []) |>.comp
        (PlanarHom.ListMutationMachines.fp_cons encoding)
  let hrecover :
      FP (encoding.prod (numberFieldEncoding basis).list)
        (numberFieldEncoding basis)
        (fun pair : MixedCode × List K => pair.2.sum) := by
    exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis)
    (numberFieldEncoding basis)
    (PlanarValid n 0) (EncodedGraph B T)
    (totalEvaluation
      (fun l i j => M (index l)
        (Fin.natAdd x i) (Fin.natAdd x j))
      (fun l : Fin 0 => l.elim0) (fun _ => 1))
    (totalEvaluation M (extendedUnaries U (domains x y))
      (fun _ => 1))
    (fun g => [prepareRight index ut g])
    (fun _ answers => answers.sum)
  · exact hqueries
  · exact hrecover
  · intro g hg query hq
    obtain rfl := List.mem_singleton.mp hq
    exact prepareRight_typed index B T hYY g hg
  · intro g hg
    simp only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [totalEvaluation_valid M
      (extendedUnaries U (domains x y)) (fun _ => 1)
      _ ((prepareRight_typed index B T hYY g hg).planarValid B T).1]
    simp only [prepareRight_eq_withDomains]
    have hr := relabelBinary_valid (finTable index)
      hg.1 (lookup_finTable_lt index)
    rw [evaluate_const_right_domains _ hr M U]
    rw [totalEvaluation_valid
      (fun l i j => M (index l)
        (Fin.natAdd x i) (Fin.natAdd x j))
      (fun l : Fin 0 => l.elim0) (fun _ => 1)
      g hg.1]
    exact evaluate_relabelBinary g hg.1 index
      (fun l i j => M l (Fin.natAdd x i) (Fin.natAdd x j))
      (fun l : Fin 0 => l.elim0) (fun _ => 1)

end PlanarHom.TypedSideSourceAccessRight
