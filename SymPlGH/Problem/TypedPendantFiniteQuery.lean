module

public import SymPlGH.Problem.TypedPendantValue
public import PlanarHom.ListFilterMachines
public import PlanarHom.BinarySubtractionMachine

/-!
# Costed typed pendant substitution

The writer filters the consumed unary occurrences, reindexes the
reserved domain records, and emits one existing-label edge per
new leaf. Its exact single-query recovery returns the oracle value
in the same fixed field presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TypedPendant

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.FixedGadgetNetwork
open SymPlGH.Reduction.Exact

private abbrev MarkBits := BitEncoding.nat.prod BitEncoding.nat

private theorem fp_baseCode (u : ℕ) :
    FP encoding encoding (baseCode u) := by
  let nat := BitEncoding.nat
  have leftTest : FP MarkBits BitEncoding.bool (fun mark : ℕ × ℕ => decide (mark.2 < u)) :=
    ((fp_snd nat nat).pair (fp_const MarkBits nat u)).comp BinaryArithmetic.fp_comparison
  have rightTest : FP MarkBits BitEncoding.bool (fun mark : ℕ × ℕ => decide (u < mark.2)) :=
    ((fp_const MarkBits nat u).pair (fp_snd nat nat)).comp BinaryArithmetic.fp_comparison
  have shift : FP MarkBits MarkBits (fun mark : ℕ × ℕ => (mark.1, mark.2 - 1)) :=
    (fp_fst nat nat).pair
      (((fp_snd nat nat).pair (fp_const MarkBits nat 1)).comp BinaryArithmetic.fp_subtraction)
  have companions := fp_unaries.comp (ListFilterMachines.fp_filter MarkBits _ leftTest)
  have domains := (fp_unaries.comp (ListFilterMachines.fp_filter MarkBits _ rightTest)).comp
    (ListMapMachines.fp_map MarkBits MarkBits _ shift)
  have marks := (companions.pair domains).comp (ListMutationMachines.fp_append MarkBits)
  exact (fp_vertices.pair (fp_edges.pair marks)).transportOutput (fun _ => rfl)

private theorem fp_roots (u : ℕ) :
    FP encoding BitEncoding.nat.list (roots u) := by
  let nat := BitEncoding.nat
  have test : FP MarkBits BitEncoding.bool (fun mark : ℕ × ℕ => decide (mark.2 = u)) :=
    ((fp_snd nat nat).pair (fp_const MarkBits nat u)).comp PfaffianList.fp_nat_eq
  exact (fp_unaries.comp (ListFilterMachines.fp_filter MarkBits _ test)).comp
    (ListMapMachines.fp_map MarkBits nat Prod.fst (fp_fst nat nat))

/-- The physical leaf-and-tag printer is polynomial time in the
original mixed graph encoding, with the vertex count paid in unary. -/
theorem fp_query {b dt : ℕ} (u : ℕ) (selected : Fin b) (leafTag : Fin dt) :
    FP encoding encoding (query u selected leafTag) :=
  ((fp_roots u).pair (fp_baseCode u)).comp
    (fp_pendantNetwork.comp (fp_compile [template u selected leafTag]))

/-- A paid typed binary label supplies its pendant table as an
appended ordinary unary, with every original label still available. -/
def structuredFiniteQuery
    {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
    {b u dt dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (D : Fin dt → Set C)
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (selected : Fin b) (rootTag leafTag : Fin dt)
    (hB : B selected rootTag leafTag) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B (appendOne T (· = rootTag))))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B (appendOne T (· = rootTag)) g} =>
        totalEvaluation M (extendedUnaries (appendOne U (unaryTable M D selected leafTag)) D)
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph B (appendOne T (· = rootTag))) (EncodedGraph B T)
    (totalEvaluation M (extendedUnaries (appendOne U (unaryTable M D selected leafTag)) D) (fun _ => 1))
    (totalEvaluation M (extendedUnaries U D) (fun _ => 1))
    (fun g => [query u selected leafTag g])
    (fun _ answers => answers.sum)
  · exact (fp_query u selected leafTag).comp (FisherCodeMachines.fp_singleton encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (MaterializedFieldListMachines.fp_sum basis)
  · intro g hg out hout
    obtain rfl := List.mem_singleton.mp hout
    exact query_encodedGraph B T selected rootTag leafTag hB g hg
  · intro g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    exact (query_value M U D B T selected rootTag leafTag hB g hg).symm

end SymPlGH.TypedPendant
