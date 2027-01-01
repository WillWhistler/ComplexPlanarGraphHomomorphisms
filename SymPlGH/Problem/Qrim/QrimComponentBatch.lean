module

public import SymPlGH.Problem.Qrim.QrimComponentDomains
public import SymPlGH.Problem.ConnectedQrimSourceRecovery
public import SymPlGH.Problem.Source.SourceConnectedBatch

/-!
# The canonical typed Q-rim component batch

The component writer performs the local-numbering pass.
Only its intrinsic domain suffix is reordered before the same
connected Q-rim evaluator is called on each component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.GraphComponentCode PlanarHom.HomogeneousSourceOrientation
open PlanarHom.PrescribedDomains PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical

private abbrev N := PlanarHom.Complexity.BitEncoding.nat
private abbrev Key := N.prod N
private abbrev BoolBits := PlanarHom.Complexity.BitEncoding.bool

private theorem fp_qrimCanonicalComponent (u : ℕ) :
    FP MixedCode.encoding MixedCode.encoding (qrimCanonicalComponent u) := by
  let second := fp_snd N N
  let first := fp_fst N N
  let threshold := fp_const Key N u
  have ordinary : FP Key BoolBits (fun j : ℕ × ℕ => decide (j.2 < u)) :=
    (second.pair threshold).comp BinaryArithmetic.fp_comparison
  have reserved : FP Key BoolBits (fun j : ℕ × ℕ => decide (u ≤ j.2)) :=
    (threshold.pair second).comp PlanarityLRRawConstraints.fp_le
  have lower : FP Key Key (fun j : ℕ × ℕ => (j.1,j.2-u)) :=
    first.pair ((second.pair threshold).comp BinaryArithmetic.fp_subtraction)
  have shift : FP Key Key (fun j : ℕ × ℕ => (j.1,u+j.2)) :=
    first.pair ((threshold.pair second).comp BinaryArithmetic.fp_addition)
  let readOrdinary := MixedCode.fp_unaries.comp (ListFilterMachines.fp_filter Key _ ordinary)
  let readReserved := MixedCode.fp_unaries.comp (ListFilterMachines.fp_filter Key _ reserved)
  let lowerReserved := readReserved.comp (ListMapMachines.fp_map Key Key _ lower)
  have code : FP MixedCode.encoding MixedCode.encoding (qrimReserved u) :=
    (MixedCode.fp_vertices.pair (MixedCode.fp_edges.pair lowerReserved)).transportOutput (fun _ => rfl)
  let canonical := (code.comp fp_canonicalDomains).comp MixedCode.fp_unaries
  let ordered := canonical.comp (ListMapMachines.fp_map Key Key _ shift)
  let unaries := (readOrdinary.pair ordered).comp (ListMutationMachines.fp_append Key)
  exact (MixedCode.fp_vertices.pair (MixedCode.fp_edges.pair unaries)).transportOutput (fun _ => rfl)

def qrimTypedComponents (u : ℕ) (g : MixedCode) : List MixedCode :=
  (components g).map (qrimCanonicalComponent u)

theorem fp_qrimTypedComponents (u : ℕ) :
    FP MixedCode.encoding MixedCode.encoding.list (qrimTypedComponents u) :=
  GraphComponentMachines.fp_components.comp (ListMapMachines.fp_map MixedCode.encoding MixedCode.encoding _
    (fp_qrimCanonicalComponent u))

variable {b u : ℕ} {B : Fin b → Fin 2 → Fin 2 → Prop} {T : Fin u → Fin 2 → Prop}

theorem qrimTypedComponents_promises (ret : Fin b) (tag : Fin 2)
    (g : MixedCode) (typed : EncodedGraph (QrimSourcePolicy B ret tag) T g) :
    ∀ c ∈ qrimTypedComponents u g, ConnectedQrimSource B T ret tag c := by
  intro c found
  obtain ⟨r,reported,rfl⟩ := List.mem_map.mp found
  obtain ⟨raw,valid,δ,shape,plane,issued⟩ := typed
  have same : g = withDomains (unaryTypes := u) raw δ :=
    Option.some.inj ((MixedCode.encoding.decode_encode g).symm.trans issued)
  subst g
  obtain ⟨xs,selected,rfl⟩ := List.mem_map.mp reported
  have chosen : xs ∈ parts raw := selected
  have unique := part_nodup raw xs chosen
  have fits := part_vertex_lt raw xs chosen
  let δ' : Fin xs.length → Fin 2 := fun v => δ (localVertex raw xs fits v)
  have reads := (qrimCanonicalComponent_atExtract raw valid δ xs unique fits).1
  change qrimCanonicalComponent u (extract (withDomains (unaryTypes := u) raw δ) xs) =
    withDomains (unaryTypes := u) (extract raw xs) δ' at reads
  rw [reads]
  have extracted := qrimExtract_typed raw valid δ shape xs fits
  exact ⟨encodedInput_encode_withDomains extracted (extract_planarValid raw ⟨valid,plane⟩ xs unique fits).2,
    extract_connected raw valid xs chosen,List.length_pos_iff.mpr (parts_nonempty raw xs chosen)⟩

theorem qrimTypedComponents_value {X K : Type} [Fintype X] [Field K]
    (M : Fin b → Matrix X X K) (U : Fin (u+2) → X → K) (w : X → K)
    (g : MixedCode) (typed : EncodedGraph B T g) :
    ((qrimTypedComponents u g).map (totalEvaluation M U w)).prod = totalEvaluation M U w g := by
  have legal := typed.planarValid.1
  rw [totalEvaluation_valid _ _ _ _ legal,evaluate_components g legal M U w]
  unfold qrimTypedComponents
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro s kept
  obtain ⟨raw,valid,δ,_,_,issued⟩ := typed
  have same : g = withDomains (unaryTypes := u) raw δ :=
    Option.some.inj ((MixedCode.encoding.decode_encode g).symm.trans issued)
  subst g
  obtain ⟨xs,selected,rfl⟩ := List.mem_map.mp kept
  have fits := part_vertex_lt raw xs selected
  have unique := part_nodup raw xs selected
  let old := extract (withDomains (unaryTypes := u) raw δ) xs
  let new := qrimCanonicalComponent u old
  have validOld := extract_valid _ (withDomains_valid raw valid δ) xs
  obtain ⟨eq,perm⟩ := qrimCanonicalComponent_atExtract raw valid δ xs unique fits
  have validNew : new.Valid b (u+2) := by
    change (qrimCanonicalComponent u (extract (withDomains raw δ) xs)).Valid b (u+2)
    rw [eq]
    exact withDomains_valid (extract raw xs) (extract_valid raw valid xs)
      (fun v => δ (localVertex raw xs fits v))
  change totalEvaluation M U w new = totalEvaluation M U w old
  rw [totalEvaluation_valid _ _ _ _ validNew,totalEvaluation_valid _ _ _ _ validOld]
  unfold evaluate
  apply Finset.sum_congr rfl
  intro σ _
  exact congrArg (fun field => (∏ v, w (σ v)) * (old.edges.map (binaryValue old.vertices b M σ)).prod * field)
    (perm.map (unaryValue old.vertices (u+2) U σ)).prod_eq

/-- Every original typed graph, including the empty input, is
evaluated by multiplying its issued connected typed requests. -/
def qrimTypedComponentBatch {X K : Type} [Fintype X] [Field K] [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix X X K) (U : Fin (u+2) → X → K) (w : X → K)
    (ret : Fin b) (tag : Fin 2) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (QrimSourcePolicy B ret tag) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (ConnectedQrimSource B T ret tag))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // EncodedGraph (QrimSourcePolicy B ret tag) T g} => totalEvaluation M U w g.val)
      (fun g : {g // ConnectedQrimSource B T ret tag g} => totalEvaluation M U w g.val) := by
  apply sourceCertifiedBatchFiniteQuery encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph (QrimSourcePolicy B ret tag) T) (ConnectedQrimSource B T ret tag)
    (totalEvaluation M U w) (totalEvaluation M U w) (qrimTypedComponents u) (fun _ answers => answers.prod)
  · exact fp_qrimTypedComponents u
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp (MaterializedFieldListMachines.fp_product basis)
  · exact qrimTypedComponents_promises ret tag
  · intro g typed
    exact qrimTypedComponents_value M U w g typed

end SymPlGH.TwoSorted
