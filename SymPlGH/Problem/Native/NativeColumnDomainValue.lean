module

public import SymPlGH.Problem.Native.NativeColumnDomainCode
public import SymPlGH.Problem.Source.SourceDomainAliasBatch

/-!
# Exact value of the tagged column query

On the untagged graph the forward edges enforce the same domains
as the reserved tags. Coverage by the forward edges also handles
vertices incident to several projector edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.Complexity.PairProjectionMachines PlanarHom.HomogeneousSourceOrientation
open SymPlGH.TwoSorted.ColumnCorners SymPlGH.IsingAmbient
open SymPlGH.Reduction.Exact
open scoped Classical

variable {C K : Type} [Fintype C] [Field K]

/-- Pad the two ordered tables by zero outside their allowed domains. -/
def maskedColumnTables (M : Fin 2 → Matrix C C K) (D : Fin 2 → Set C) :
    Fin 2 → Matrix C C K :=
  fun i x y => if x ∈ D (if i = 0 then 0 else 1) ∧ y ∈ D 1 then M i x y else 0

set_option backward.isDefEq.respectTransparency false in
/-- The value under masked column tables equals the value of the domain-tagged graph. -/
theorem withColumnDomains_value
    (M : Fin 2 → Matrix C C K) (D : Fin 2 → Set C)
    {g : MixedCode} {permitted : Bool → ℕ → Prop} (valid : NativeColumnValid permitted g) :
    totalEvaluation (maskedColumnTables M D) Fin.elim0 (fun _ => 1) g =
      totalEvaluation M (extendedUnaries (fun i : Fin 0 => i.elim0) D) (fun _ => 1)
        (withColumnDomains g) := by
  let good := valid.1.1
  let word := Classical.choice valid.2
  let δ (v : Fin g.vertices) := columnDomain g v.val
  let empty : Fin 0 → C → K := Fin.elim0
  rw [totalEvaluation_valid _ _ _ _ good]
  change _ = totalEvaluation M (extendedUnaries empty D) (fun _ => 1) (withDomains (unaryTypes := 0) g δ)
  rw [totalEvaluation_valid _ _ _ _ (withDomains_valid g good δ), evaluate_withDomains g good]
  have unmarked : g.unaries = [] := List.eq_nil_iff_forall_not_mem.mpr
    (fun u mem => ((good.2 u mem).2.not_ge (Nat.zero_le _)))
  unfold evaluate evaluateRestricted
  simp only [unmarked, List.map_nil, List.prod_nil, mul_one,
    Finset.prod_const_one, one_mul]
  apply Finset.sum_congr rfl
  intro f _
  by_cases ok : Allowed D δ f
  · rw [ite_eq_left ok]
    apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    let validEdge := good.1 e he
    let u : Fin g.vertices := ⟨e.1, validEdge.1⟩
    let v : Fin g.vertices := ⟨e.2.1, validEdge.2.1⟩
    have place : δ u = (if (⟨e.2.2,validEdge.2.2⟩ : Fin 2) = 0 then 0 else 1) ∧ δ v = 1 :=
      columnDomain_edge word good e he
    simp only [binaryValue, dite_eq_left validEdge, maskedColumnTables]
    exact ite_eq_left ⟨place.1 ▸ ok u, place.2 ▸ ok v⟩
  · rw [ite_eq_right ok]
    obtain ⟨j, failed⟩ := not_forall.mp ok
    obtain ⟨e, he, zero, incidence⟩ := word.covered j.val j.isLt
    let validEdge := good.1 e he
    let src : Fin g.vertices := ⟨e.1,validEdge.1⟩
    let dst : Fin g.vertices := ⟨e.2.1,validEdge.2.1⟩
    have place := columnDomain_edge word good e he
    change δ src = (if (⟨e.2.2,validEdge.2.2⟩ : Fin 2) = 0 then 0 else 1) ∧ δ dst = 1 at place
    rw [ite_eq_left (Fin.ext zero)] at place
    obtain ⟨srcRead,dstRead⟩ := place
    have neither : ¬ (f src ∈ D 0 ∧ f dst ∈ D 1) := by
      rintro ⟨L,R⟩
      rcases incidence with here | there
      · have eq : src = j := Fin.ext here
        exact failed (eq ▸ (srcRead.symm ▸ L))
      · have eq : dst = j := Fin.ext there
        exact failed (eq ▸ (dstRead.symm ▸ R))
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨e,he,?_⟩
    simp only [binaryValue, dite_eq_left validEdge, maskedColumnTables,
      show (⟨e.2.2,validEdge.2.2⟩ : Fin 2) = 0 from Fin.ext zero, ite_true]
    exact ite_eq_right neither

variable [Algebra ℚ K] {dim : ℕ}

/-- Read each native column query with the same alphabet and an
explicit domain tag per vertex. -/
def typedColumnDomainFiniteQuery
    (basis : Module.Basis (Fin dim) ℚ K)
    (M : Fin 2 → Matrix C C K) (D : Fin 2 → Set C) (permitted : Bool → ℕ → Prop) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (NativeColumnValid permitted))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph ColumnPolicies emptyPolicies))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // NativeColumnValid permitted g} =>
        totalEvaluation (maskedColumnTables M D) Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph ColumnPolicies emptyPolicies g} =>
        totalEvaluation M (extendedUnaries (fun i : Fin 0 => i.elim0) D) (fun _ => 1) g.val) := by
  let field := numberFieldEncoding basis
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field (NativeColumnValid permitted)
    (EncodedGraph ColumnPolicies emptyPolicies) _ _ (fun g => [withColumnDomains g])
    (fun _ answer => answer.sum)
  · exact fp_withColumnDomains.comp (PlanarHom.FisherCodeMachines.fp_singleton encoding)
  · exact (fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  · intro g h query inList
    obtain rfl := List.mem_singleton.mp inList
    exact withColumnDomains_encodedGraph h
  · intro g h
    rw [List.map_singleton, List.sum_singleton]
    exact (withColumnDomains_value M D h).symm

end SymPlGH.TwoSorted.NativeColumnCoupon
