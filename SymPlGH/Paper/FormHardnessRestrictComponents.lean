module

public import SymPlGH.Paper.FormHardnessRestrictConnected
public import SymPlGH.Problem.Qrim.QrimComponentBatch

/-!
# Typed inputs split into connected components

The value of a typed plane input is the product of the values of its
connected components. A component keeps its ordinary unary occurrences in
place; its domain records are put back into vertex order, so every
component is again a typed plane input, connected and with a vertex. This
gives one costed finite query from all typed plane inputs to connected
ones, for any number of tags and any domains.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FormHardness

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.GraphComponentCode PlanarHom.HomogeneousSourceOrientation
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.TwoSorted (qrimOrdinary qrimReserved qrimCanonicalComponent)
open SymPlGH.Reduction.Exact
open scoped Classical

set_option backward.isDefEq.respectTransparency false


variable {bt ut dt : ℕ}

/-- The domain records of a code are those of the tags `δ`, in some
order. -/
def DomainTags (g : MixedCode) (δ : Fin g.vertices → Fin dt) : Prop :=
  g.unaries.Perm (domainOccurrences (unaryTypes := 0) g δ)

theorem domainOccurrences_nodup' (g : MixedCode) (δ : Fin g.vertices → Fin dt) :
    (domainOccurrences (unaryTypes := 0) g δ).Nodup := by
  apply List.nodup_ofFn.mpr
  intro a b h
  exact Fin.ext (congrArg Prod.fst h)

theorem tagAt_of_domainTags (g : MixedCode) (δ : Fin g.vertices → Fin dt)
    (ht : DomainTags g δ) (v : Fin g.vertices) : tagAt g v.val = (δ v).val := by
  let p : ℕ × ℕ → Bool := fun u => decide (u.1 = v.val)
  have hperm := ht.filter p
  have hn := (domainOccurrences_nodup' g δ).filter p
  have he : ((domainOccurrences (unaryTypes := 0) g δ).filter p).Perm [(v.val, (δ v).val)] := by
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_singleton _)).mpr
    intro u
    simp only [List.mem_filter, domainOccurrences, List.mem_ofFn, List.mem_singleton]
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      have hav : a = v := Fin.ext (of_decide_eq_true ha)
      subst a
      simp only [Nat.zero_add]
    · intro hu
      subst u
      exact ⟨⟨v, by simp only [Nat.zero_add]⟩, by simp only [p, decide_true]⟩
  have hfilter := List.perm_singleton.mp (hperm.trans he)
  change ((g.unaries.filter p).headD (0, 0)).2 = _
  rw [hfilter]
  rfl

theorem canonicalDomains_eq' (g : MixedCode) (δ : Fin g.vertices → Fin dt)
    (ht : DomainTags g δ) :
    canonicalDomains g = withDomains (unaryTypes := 0) (eraseDomains g) δ := by
  unfold canonicalDomains withDomains eraseDomains
  congr 1
  change (List.range g.vertices).map (fun v => (v, tagAt g v)) =
      [] ++ domainOccurrences (unaryTypes := 0) (eraseDomains g) δ
  rw [List.nil_append]
  unfold domainOccurrences
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]; rfl
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Nat.zero_add]
    exact congrArg (fun n => (i, n)) (tagAt_of_domainTags g δ ht ⟨i, by simpa using hi⟩)

theorem extract_domainTags (g : MixedCode) (δ : Fin g.vertices → Fin dt)
    (ht : DomainTags g δ) (xs : List ℕ) (hxs : xs.Nodup)
    (hb : ∀ v ∈ xs, v < g.vertices) :
    DomainTags (extract g xs) (fun v => δ (localVertex g xs hb v)) := by
  have hn : (extract g xs).unaries.Nodup := by
    apply List.Nodup.map_on ?_ ((ht.nodup_iff.mpr (domainOccurrences_nodup' g δ)).filter _)
    intro a ha b hbb he
    have ha' : a.1 ∈ xs := of_decide_eq_true (List.mem_filter.mp ha).2
    have hh := Prod.mk.inj he
    exact Prod.ext ((List.idxOf_inj ha').mp hh.1) hh.2
  apply (List.perm_ext_iff_of_nodup hn (domainOccurrences_nodup' _ _)).mpr
  intro u
  constructor
  · intro hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨ha, hai⟩ := List.mem_filter.mp ha
    have hai' : a.1 ∈ xs := of_decide_eq_true hai
    have ham := ht.mem_iff.mp ha
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp ham
    change (i.val, 0 + (δ i).val) = a at hi
    simp only [Nat.zero_add] at hi
    subst a
    apply List.mem_ofFn.mpr
    refine ⟨⟨xs.idxOf i.val, List.idxOf_lt_length_iff.mpr hai'⟩, ?_⟩
    have hv := localVertex_index g xs hb i hai'
    have hh := congrArg (fun v : Fin g.vertices => (xs.idxOf i.val, (δ v).val)) hv
    simp only [Nat.zero_add]
    exact hh
  · intro hu
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hu
    apply List.mem_map.mpr
    refine ⟨((localVertex g xs hb v).val, (δ (localVertex g xs hb v)).val), ?_, ?_⟩
    · apply List.mem_filter.mpr
      constructor
      · apply ht.mem_iff.mpr
        exact List.mem_ofFn.mpr ⟨localVertex g xs hb v, by simp only [Nat.zero_add]⟩
      · exact decide_eq_true (List.get_mem xs v)
    · change (xs.idxOf (xs.get v), _) = (v.val, 0 + _)
      rw [List.get_idxOf hxs v, Nat.zero_add]

theorem extract_typed' {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    (g : MixedCode) (valid : g.Valid bt ut) (δ : Fin g.vertices → Fin dt)
    (typed : PrescribedDomains.Typed B T g valid δ)
    (xs : List ℕ) (bound : ∀ v ∈ xs, v < g.vertices) :
    PrescribedDomains.Typed B T (extract g xs) (extract_valid g valid xs)
      (fun v => δ (localVertex g xs bound v)) := by
  constructor
  · intro e seen
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp seen
    obtain ⟨ha, kept⟩ := List.mem_filter.mp ha
    have ends : a.1 ∈ xs ∧ a.2.1 ∈ xs := of_decide_eq_true kept
    have fits := valid.1 a ha
    change B ⟨a.2.2, fits.2.2⟩
      (δ (localVertex g xs bound ⟨xs.idxOf a.1, List.idxOf_lt_length_iff.mpr ends.1⟩))
      (δ (localVertex g xs bound ⟨xs.idxOf a.2.1, List.idxOf_lt_length_iff.mpr ends.2⟩))
    rw [localVertex_index g xs bound ⟨a.1, fits.1⟩ ends.1,
      localVertex_index g xs bound ⟨a.2.1, fits.2.1⟩ ends.2]
    exact typed.1 a ha
  · intro j seen
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp seen
    obtain ⟨ha, kept⟩ := List.mem_filter.mp ha
    have loc : a.1 ∈ xs := of_decide_eq_true kept
    have fits := valid.2 a ha
    change T ⟨a.2, fits.2⟩
      (δ (localVertex g xs bound ⟨xs.idxOf a.1, List.idxOf_lt_length_iff.mpr loc⟩))
    rw [localVertex_index g xs bound ⟨a.1, fits.1⟩ loc]
    exact typed.2 a ha

theorem canonicalComponent_atExtract (g : MixedCode) (valid : g.Valid bt ut)
    (δ : Fin g.vertices → Fin dt) (xs : List ℕ) (unique : xs.Nodup)
    (bound : ∀ v ∈ xs, v < g.vertices) :
    let original := extract (withDomains (unaryTypes := ut) g δ) xs
    let c := qrimCanonicalComponent ut original
    let tag := fun v : Fin xs.length => δ (localVertex g xs bound v)
    c = withDomains (unaryTypes := ut) (extract g xs) tag ∧ c.unaries.Perm original.unaries := by
  intro original c tag
  let bare : MixedCode := ⟨g.vertices, g.edges, []⟩
  let port (j : ℕ × ℕ) := decide (j.1 ∈ xs)
  let move (j : ℕ × ℕ) := (xs.idxOf j.1, j.2)
  let shift (j : ℕ × ℕ) := (j.1, j.2 - ut)
  let offset (j : ℕ × ℕ) := (j.1, ut + j.2)
  let old := extract g xs
  let saved (us : List (ℕ × ℕ)) := (us.filter port).map move
  let reserved := saved (domainOccurrences (unaryTypes := ut) g δ)
  let reservedZero := extract (withDomains (unaryTypes := 0) bare δ) xs
  have taken : original.unaries = old.unaries ++ reserved := by
    simp [original, old, reserved, saved, withDomains, extract, List.filter_append, List.map_append,
      port, move]
  have ordinarySmall (j : ℕ × ℕ) (seen : j ∈ old.unaries) : j.2 < ut :=
    (extract_valid g valid xs).2 j seen |>.2
  have reservedLarge (j : ℕ × ℕ) (seen : j ∈ reserved) : ut ≤ j.2 := by
    obtain ⟨original, parked, rfl⟩ := List.mem_map.mp seen
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp parked).1
    exact Nat.le_add_right _ _
  have ordinaryRead : qrimOrdinary ut original = old.unaries := by
    unfold qrimOrdinary
    rw [taken, List.filter_append]
    have kept : (old.unaries.filter fun j => decide (j.2 < ut)) = old.unaries :=
      List.filter_eq_self.mpr (fun j hj => decide_eq_true (ordinarySmall j hj))
    have dropped : (reserved.filter fun j => decide (j.2 < ut)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      exact (Nat.not_lt.mpr (reservedLarge j (List.mem_filter.mp hj).1))
        (of_decide_eq_true (List.mem_filter.mp hj).2)
    rw [kept, dropped, List.append_nil]
  have shiftRead : (qrimReserved ut original).unaries = reserved.map shift := by
    unfold qrimReserved
    change ((original.unaries.filter fun j => decide (ut ≤ j.2)).map shift) = _
    rw [taken, List.filter_append]
    have dropped : (old.unaries.filter fun j => decide (ut ≤ j.2)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      exact (Nat.not_le.mpr (ordinarySmall j (List.mem_filter.mp hj).1))
        (of_decide_eq_true (List.mem_filter.mp hj).2)
    have kept : (reserved.filter fun j => decide (ut ≤ j.2)) = reserved :=
      List.filter_eq_self.mpr (fun j hj => decide_eq_true (reservedLarge j hj))
    rw [dropped, kept, List.nil_append]
  have sameReserved : reserved.map shift = reservedZero.unaries := by
    have unshifted : domainOccurrences (unaryTypes := ut) g δ =
        (domainOccurrences (unaryTypes := 0) bare δ).map offset := by
      simp only [domainOccurrences, List.map_ofFn, Nat.zero_add, offset]
      rfl
    change ((saved (domainOccurrences (unaryTypes := ut) g δ)).map shift) =
      saved (domainOccurrences (unaryTypes := 0) bare δ)
    rw [unshifted]
    simp only [saved, List.filter_map, List.map_map]
    have samePort : port ∘ offset = port := rfl
    rw [samePort]
    apply List.map_congr_left
    intro j _
    simp [shift, move, offset]
  have reserveEq : qrimReserved ut original = reservedZero :=
    congrArg (MixedCode.mk original.vertices original.edges) (shiftRead.trans sameReserved)
  have zeros : DomainTags (withDomains (unaryTypes := 0) bare δ) δ := List.Perm.refl _
  have correct : DomainTags reservedZero tag :=
    extract_domainTags (withDomains (unaryTypes := 0) bare δ) δ zeros xs unique bound
  have typedTags : (canonicalDomains reservedZero).unaries =
      domainOccurrences (unaryTypes := 0) reservedZero tag :=
    congrArg MixedCode.unaries (canonicalDomains_eq' reservedZero tag correct)
  have canonical :
      c.unaries = old.unaries ++ domainOccurrences (unaryTypes := ut) old tag := by
    change qrimOrdinary ut original ++
      ((canonicalDomains (qrimReserved ut original)).unaries.map offset) = _
    rw [ordinaryRead, reserveEq, typedTags]
    simp only [domainOccurrences, List.map_ofFn, Nat.zero_add, offset]
    rfl
  refine ⟨?_, ?_⟩
  · exact congrArg (MixedCode.mk old.vertices old.edges) canonical
  · rw [taken]
    have rebuilt : c.unaries = old.unaries ++
        ((canonicalDomains reservedZero).unaries.map offset) := by
      change qrimOrdinary ut original ++
        ((canonicalDomains (qrimReserved ut original)).unaries.map offset) = _
      rw [ordinaryRead, reserveEq]
    rw [rebuilt, typedTags]
    apply List.Perm.append_left
    have fromOriginal : (reservedZero.unaries.map offset) = reserved := by
      rw [← sameReserved, List.map_map]
      conv_rhs => rw [← List.map_id reserved]
      apply List.map_congr_left
      intro j seen
      exact Prod.ext rfl (Nat.add_sub_of_le (reservedLarge j seen))
    rw [← fromOriginal]
    exact correct.symm.map offset

theorem fp_canonicalComponent (u : ℕ) :
    FP MixedCode.encoding MixedCode.encoding (qrimCanonicalComponent u) := by
  let N := BitEncoding.nat
  let Key := N.prod N
  let second := fp_snd N N
  let first := fp_fst N N
  let threshold := fp_const Key N u
  have ordinary : FP Key BitEncoding.bool (fun j : ℕ × ℕ => decide (j.2 < u)) :=
    (second.pair threshold).comp BinaryArithmetic.fp_comparison
  have reserved : FP Key BitEncoding.bool (fun j : ℕ × ℕ => decide (u ≤ j.2)) :=
    (threshold.pair second).comp PlanarityLRRawConstraints.fp_le
  have lower : FP Key Key (fun j : ℕ × ℕ => (j.1, j.2 - u)) :=
    first.pair ((second.pair threshold).comp BinaryArithmetic.fp_subtraction)
  have shift : FP Key Key (fun j : ℕ × ℕ => (j.1, u + j.2)) :=
    first.pair ((threshold.pair second).comp BinaryArithmetic.fp_addition)
  let readOrdinary := MixedCode.fp_unaries.comp (ListFilterMachines.fp_filter Key _ ordinary)
  let readReserved := MixedCode.fp_unaries.comp (ListFilterMachines.fp_filter Key _ reserved)
  let lowerReserved := readReserved.comp (ListMapMachines.fp_map Key Key _ lower)
  have code : FP MixedCode.encoding MixedCode.encoding (qrimReserved u) :=
    (MixedCode.fp_vertices.pair (MixedCode.fp_edges.pair lowerReserved)).transportOutput
      (fun _ => rfl)
  let canonical := (code.comp fp_canonicalDomains).comp MixedCode.fp_unaries
  let ordered := canonical.comp (ListMapMachines.fp_map Key Key _ shift)
  let unaries := (readOrdinary.pair ordered).comp (ListMutationMachines.fp_append Key)
  exact (MixedCode.fp_vertices.pair (MixedCode.fp_edges.pair unaries)).transportOutput
    (fun _ => rfl)

/-- The connected components of a typed code, each with its domain records
in vertex order. -/
def typedComponents (u : ℕ) (g : MixedCode) : List MixedCode :=
  (components g).map (qrimCanonicalComponent u)

theorem fp_typedComponents (u : ℕ) :
    FP MixedCode.encoding MixedCode.encoding.list (typedComponents u) :=
  GraphComponentMachines.fp_components.comp (ListMapMachines.fp_map MixedCode.encoding
    MixedCode.encoding _ (fp_canonicalComponent u))

theorem typedComponents_connected {B : Fin bt → Fin dt → Fin dt → Prop}
    {T : Fin ut → Fin dt → Prop} (g : MixedCode) (typed : EncodedGraph B T g) :
    ∀ c ∈ typedComponents ut g, ConnectedInput B T c := by
  intro c found
  obtain ⟨r, reported, rfl⟩ := List.mem_map.mp found
  obtain ⟨raw, valid, δ, ht, plane, rfl⟩ := encodedGraph_unpack typed
  obtain ⟨xs, selected, rfl⟩ := List.mem_map.mp reported
  have chosen : xs ∈ parts raw := selected
  have unique := part_nodup raw xs chosen
  have fits := part_vertex_lt raw xs chosen
  have reads := (canonicalComponent_atExtract raw valid δ xs unique fits).1
  change qrimCanonicalComponent ut (extract (withDomains (unaryTypes := ut) raw δ) xs) = _ at reads
  rw [reads]
  have extracted := extract_typed' raw valid δ ht xs fits
  exact ⟨encodedInput_encode_withDomains extracted
      (extract_planarValid raw ⟨valid, plane⟩ xs unique fits).2,
    extract_connected raw valid xs chosen, List.length_pos_iff.mpr (parts_nonempty raw xs chosen)⟩

theorem typedComponents_value {X K : Type} [Fintype X] [Field K]
    {B : Fin bt → Fin dt → Fin dt → Prop} {T : Fin ut → Fin dt → Prop}
    (M : Fin bt → Matrix X X K) (U : Fin (ut + dt) → X → K) (w : X → K)
    (g : MixedCode) (typed : EncodedGraph B T g) :
    ((typedComponents ut g).map (totalEvaluation M U w)).prod = totalEvaluation M U w g := by
  have legal := typed.planarValid.1
  rw [totalEvaluation_valid _ _ _ _ legal, evaluate_components g legal M U w]
  unfold typedComponents
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro s kept
  obtain ⟨raw, valid, δ, _, _, rfl⟩ := encodedGraph_unpack typed
  obtain ⟨xs, selected, rfl⟩ := List.mem_map.mp kept
  have fits := part_vertex_lt raw xs selected
  have unique := part_nodup raw xs selected
  let old := extract (withDomains (unaryTypes := ut) raw δ) xs
  let new := qrimCanonicalComponent ut old
  have validOld := extract_valid _ (withDomains_valid raw valid δ) xs
  obtain ⟨eq, perm⟩ := canonicalComponent_atExtract raw valid δ xs unique fits
  have validNew : new.Valid bt (ut + dt) := by
    change (qrimCanonicalComponent ut (extract (withDomains raw δ) xs)).Valid bt (ut + dt)
    rw [eq]
    exact withDomains_valid (extract raw xs) (extract_valid raw valid xs)
      (fun v => δ (localVertex raw xs fits v))
  change totalEvaluation M U w new = totalEvaluation M U w old
  rw [totalEvaluation_valid _ _ _ _ validNew, totalEvaluation_valid _ _ _ _ validOld]
  unfold evaluate
  apply Finset.sum_congr rfl
  intro σ _
  exact congrArg
    (fun field => (∏ v, w (σ v)) * (old.edges.map (binaryValue old.vertices bt M σ)).prod * field)
    (perm.map (unaryValue old.vertices (ut + dt) U σ)).prod_eq

/-- **Typed inputs split into components.** The value of every typed plane
input, for any domains, is the product of the values of its connected
components, by one costed finite query. -/
def componentQuery {K : Type} [Field K] [Algebra ℚ K] {q dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (EncodedGraph B T))
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (ConnectedInput B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g // ConnectedInput B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  apply sourceCertifiedBatchFiniteQuery MixedCode.encoding MixedCode.encoding
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph B T) (ConnectedInput B T)
    (totalEvaluation M (extendedUnaries U D) (fun _ => 1))
    (totalEvaluation M (extendedUnaries U D) (fun _ => 1))
    (typedComponents ut) (fun _ answers => answers.prod)
  · exact fp_typedComponents ut
  · exact (fp_snd MixedCode.encoding (numberFieldEncoding basis).list).comp
      (MaterializedFieldListMachines.fp_product basis)
  · exact typedComponents_connected
  · intro g typed
    exact typedComponents_value M (extendedUnaries U D) (fun _ => 1) g typed

end SymPlGH.Paper.FormHardness
