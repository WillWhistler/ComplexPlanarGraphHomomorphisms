module

public import SymPlGH.Problem.Native.NativeColumnSectorFiniteQuery
public import PlanarHom.PrescribedDomainQueryPromises
public import PlanarHom.HomogeneousSourceOrientationComponents

/-!
# Domain tags for the native column query

An ordinary cross edge fixes the shore of each of its ends.
Every vertex of a native column probe is covered by such an
edge, so the emitted tags are computed from the graph itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.Complexity.PairProjectionMachines PlanarHom.HomogeneousSourceOrientation

def crossSources (g : MixedCode) : List ℕ :=
  (g.edges.filter (fun e => e.2.2 == 0)).map Prod.fst

/-- A source of a cross edge is a row. The other vertices are columns. -/
def columnDomain (g : MixedCode) (v : ℕ) : Fin 2 :=
  if v ∈ crossSources g then 0 else 1

/-- The column domain tag of a vertex is one exactly when the word puts it on the shore. -/
theorem columnDomain_eq_of_word {g : MixedCode} {permitted : Bool → ℕ → Prop}
    (word : ColumnWord permitted g) (v : Fin g.vertices) :
    columnDomain g v.val = if word.shore v.val then 1 else 0 := by
  have inSources : v.val ∈ crossSources g ↔ word.shore v.val = false := by
    constructor
    · intro member
      obtain ⟨e,he,read⟩ := List.mem_map.mp member
      have edge := List.mem_filter.mp he
      have typed := word.typed e edge.1
      rw [EdgeTyped, ite_eq_left (beq_iff_eq.mp edge.2), read] at typed
      exact typed.1
    · intro shore
      obtain ⟨e,he,label,here | there⟩ := word.covered v.val v.isLt
      · exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,beq_iff_eq.mpr label⟩,here⟩
      · have typed := word.typed e he
        rw [EdgeTyped, ite_eq_left label, there, shore] at typed
        exact Bool.noConfusion typed.2
  by_cases source : v.val ∈ crossSources g
  · rw [columnDomain, ite_eq_left source, inSources.mp source]
    rfl
  · have shore := Bool.eq_true_of_not_eq_false (fun h => source (inSources.mpr h))
    rw [columnDomain, ite_eq_right source, shore]
    rfl

/-- The forward edge and column coupon retain their ordered placements. -/
def ColumnPolicies : Fin 2 → Fin 2 → Fin 2 → Prop :=
  fun i x y => x = (if i = 0 then 0 else 1) ∧ y = 1

/-- Append one reserved domain record at each vertex. -/
def withColumnDomains (g : MixedCode) : MixedCode :=
  withDomains (unaryTypes := 0) g (fun v => columnDomain g v.val)

/-- Each edge of a valid column code joins vertices whose column domains are allowed by the column
    policy of the edge label. -/
theorem columnDomain_edge {g : MixedCode} {permitted : Bool → ℕ → Prop}
    (word : ColumnWord permitted g) (good : g.Valid 2 0) (e : RawEdge) (he : e ∈ g.edges) :
    let h := good.1 e he
    ColumnPolicies ⟨e.2.2,h.2.2⟩ (columnDomain g (⟨e.1,h.1⟩ : Fin g.vertices).val)
      (columnDomain g (⟨e.2.1,h.2.1⟩ : Fin g.vertices).val) := by
  let validEdge := good.1 e he
  have typed := word.typed e he
  change ColumnPolicies (⟨e.2.2,validEdge.2.2⟩ : Fin 2)
    (columnDomain g (⟨e.1,validEdge.1⟩ : Fin g.vertices).val)
    (columnDomain g (⟨e.2.1,validEdge.2.1⟩ : Fin g.vertices).val)
  rw [columnDomain_eq_of_word word, columnDomain_eq_of_word word]
  change (if word.shore e.1 then (1 : Fin 2) else 0) =
    (if (⟨e.2.2,validEdge.2.2⟩ : Fin 2) = 0 then 0 else 1) ∧
    (if word.shore e.2.1 then (1 : Fin 2) else 0) = 1
  by_cases zero : e.2.2 = 0
  · rw [EdgeTyped, ite_eq_left zero] at typed
    simp [typed.1,typed.2,zero]
  · rw [EdgeTyped, ite_eq_right zero] at typed
    have nz : (⟨e.2.2,validEdge.2.2⟩ : Fin 2) ≠ 0 := by simpa [Fin.ext_iff] using zero
    simp [typed.1,typed.2,nz]

/-- A native column valid code with its column domains attached is an encoded graph for the column
    policies. -/
theorem withColumnDomains_encodedGraph {g : MixedCode} {permitted : Bool → ℕ → Prop}
    (valid : NativeColumnValid permitted g) :
    EncodedGraph ColumnPolicies emptyPolicies (withColumnDomains g) := by
  obtain ⟨plane,⟨word⟩⟩ := valid
  apply encodedInput_encode_withDomains (hg := plane.1) _ plane.2
  constructor
  · exact columnDomain_edge word plane.1
  · intro u hu
    exact ((plane.1.2 u hu).2.not_ge (Nat.zero_le _)).elim

private abbrev N := BitEncoding.nat
private abbrev NN := N.prod N
private abbrev Edge := N.prod NN

private theorem fp_crossSources : FP encoding N.list crossSources := by
  have bits := (((fp_snd N NN).comp (fp_snd N N)).pair (fp_const Edge N 0)).comp
    PlanarHom.NatListSumMachines.fp_equal
  have bit : FP Edge BitEncoding.bool (fun e : RawEdge => e.2.2 == 0) :=
    bits.congr (fun e => by by_cases h : e.2.2 = 0 <;> simp [h])
  exact ((fp_edges.comp (PlanarHom.ListFilterMachines.fp_filter Edge _ bit)).comp
    (PlanarHom.ListMapMachines.fp_map Edge N Prod.fst (fp_fst N NN)))

/-- Attaching column domains to a code is computable in polynomial time. -/
theorem fp_withColumnDomains : FP encoding encoding withColumnDomains := by
  let I := N.list.prod N
  have mem : FP I BitEncoding.bool (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1)) :=
    ((fp_snd N.list N).pair (fp_fst N.list N)).comp PlanarHom.GraphComponentMachines.fp_mem
  have tag : FP BitEncoding.bool N (fun b : Bool => if b then 0 else 1) := by
    exact PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary N _
  have item : FP I NN (fun p : List ℕ × ℕ => (p.2, if p.2 ∈ p.1 then 0 else 1)) := by
    refine ((fp_snd N.list N).pair (mem.comp tag)).congr ?_
    intro p
    by_cases h : p.2 ∈ p.1 <;> simp [h]
  have domains := (fp_crossSources.pair (fp_vertices.comp PlanarHom.UnaryArithmeticMachines.fp_range)).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext N.list N NN _ item)
  have codes := fp_vertices.pair (fp_edges.pair ((fp_unaries.pair domains).comp
    (PlanarHom.ListMutationMachines.fp_append NN)))
  apply codes.transportOutput
  intro g
  change encoding.encode ⟨g.vertices,g.edges,g.unaries ++ (List.range g.vertices).map
    (fun v => (v, if v ∈ crossSources g then 0 else 1))⟩ = encoding.encode (withColumnDomains g)
  apply congrArg encoding.encode
  unfold withColumnDomains withDomains domainOccurrences
  congr 2
  have values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [List.finRange_succ_last, List.range_succ, List.map_append, List.map_map,
        List.map_singleton, Function.comp_def, Fin.val_castSucc, Fin.val_last] using congrArg (· ++ [n]) ih
  rw [List.ofFn_eq_map, ← values, List.map_map]
  exact List.map_congr_left (fun v _ => by by_cases h : v.val ∈ crossSources g <;> simp [columnDomain,h])

end SymPlGH.TwoSorted.NativeColumnCoupon
