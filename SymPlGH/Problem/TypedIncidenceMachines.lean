module

public import SymPlGH.Problem.TypedIncidenceCode
public import PlanarHom.BinaryArithmetic

/-!
# Polynomial-time typed endpoint marking

The query computes each declared endpoint tag from the intrinsic
records. It emits two marks per selected edge occurrence, so repeated
edges retain their multiplicity.
-/

@[expose] public section

namespace SymPlGH.TypedIncidence

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives
open PlanarHom.EndpointUnaryDecoration (fp_rewriteEdge)
open PlanarHom.FiniteLabelLookupMachines

private abbrev markBits := EndpointUnaryDecoration.unaryEncoding
private abbrev edgeBits := EndpointUnaryDecoration.edgeEncoding

private theorem fp_beforeBoundary (u : ℕ) :
    FP markBits BitEncoding.bool (fun m : ℕ × ℕ => decide (m.2 < u)) :=
  ((fp_snd BitEncoding.nat BitEncoding.nat).pair
    (fp_const markBits BitEncoding.nat u)).comp BinaryArithmetic.fp_comparison

private theorem fp_ordinaryMarks (u : ℕ) : FP encoding markBits.list (ordinaryMarks u) :=
  fp_unaries.comp (ListFilterMachines.fp_filter markBits _ (fp_beforeBoundary u))

private theorem fp_domainCode (u : ℕ) : FP encoding encoding (domainCode u) := by
  have negate : FP BitEncoding.bool BitEncoding.bool (!·) :=
    ((fp_id BitEncoding.bool).pair (fp_const BitEncoding.bool BitEncoding.bool false)).comp
      (fp_bool_gate (fun p => !p.1))
  have test : FP markBits BitEncoding.bool (fun m : ℕ × ℕ => decide (u ≤ m.2)) :=
    ((fp_beforeBoundary u).comp negate).congr (fun m => by
      change (!decide (m.2 < u)) = decide (u ≤ m.2)
      by_cases h : m.2 < u
      · simp [h, Nat.not_le.mpr h]
      · simp [h, Nat.le_of_not_gt h])
  have domains := fp_unaries.comp (ListFilterMachines.fp_filter markBits _ test)
  exact (fp_vertices.pair (fp_edges.pair domains)).transportOutput (fun _ => rfl)

private theorem fp_intrinsicTag (u : ℕ) :
    FP (encoding.prod BitEncoding.nat) BitEncoding.nat (fun p => intrinsicTag u p.1 p.2) := by
  let input := encoding.prod BitEncoding.nat
  have domains := (fp_fst encoding BitEncoding.nat).comp (fp_domainCode u)
  have tag := (domains.pair (fp_snd encoding BitEncoding.nat)).comp
    HomogeneousSourceOrientation.fp_tagAt
  exact (tag.pair (fp_const input BitEncoding.nat u)).comp BinaryArithmetic.fp_subtraction

private theorem fp_endpointMarks {u dt : ℕ} (new : ℕ) (select : Fin dt → Fin u) :
    FP (encoding.prod edgeBits) markBits.list
      (fun p => endpointMarks new (fun v => lookup (finTable select) (intrinsicTag u p.1 v)) p.2) := by
  let n := BitEncoding.nat
  let input := encoding.prod edgeBits
  have hg := fp_fst encoding edgeBits
  have he := fp_snd encoding edgeBits
  have hv := he.comp (fp_fst n (n.prod n))
  have hp := he.comp (fp_snd n (n.prod n))
  have hw := hp.comp (fp_fst n n)
  have hl := hp.comp (fp_snd n n)
  have test := (hl.pair (fp_const input n new)).comp NatListSumMachines.fp_equal
  have read := (fp_intrinsicTag u).comp (fp_lookup (finTable select))
  have first := hv.pair ((hg.pair hv).comp read)
  have second := hw.pair ((hg.pair hw).comp read)
  have tail := (second.pair (fp_const input markBits.list [])).comp
    (ListMutationMachines.fp_cons markBits)
  have both := (first.pair tail).comp (ListMutationMachines.fp_cons markBits)
  exact test.ite both (fp_const input markBits.list [])

/-- The incidence compiler is polynomial in the mixed input word. -/
theorem fp_query {u dt : ℕ} (new old : ℕ) (select : Fin dt → Fin u) :
    FP encoding encoding (query new old select) := by
  have edges := fp_edges.comp
    (ListMapMachines.fp_map edgeBits edgeBits _ (fp_rewriteEdge new old))
  have marked := ((fp_id encoding).pair fp_edges).comp
    (ListContextMachines.fp_mapWithContext encoding edgeBits markBits.list _
      (fp_endpointMarks new select))
  have occurrences := marked.comp (ListFlattenMachines.fp_flatten markBits)
  have ordinary := ((fp_ordinaryMarks u).pair occurrences).comp
    (ListMutationMachines.fp_append markBits)
  have domains := (fp_domainCode u).comp fp_unaries
  have unaries := (ordinary.pair domains).comp (ListMutationMachines.fp_append markBits)
  exact (fp_vertices.pair (edges.pair unaries)).transportOutput (fun _ => rfl)

end SymPlGH.TypedIncidence
