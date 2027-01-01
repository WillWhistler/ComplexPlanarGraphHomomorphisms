module

public import SymPlGH.Paper.Witnesses.TwistTestStatement
public import SymPlGH.Paper.Witnesses.RankOneSorted
public import SymPlGH.Paper.RealHadamard.CofacialPinsFace
public import SymPlGH.Paper.Witnesses.PinClash

/-!
# The pinned value of the twist sheet as a pinned graph value

The twist of order sixteen with pins on one face (Section 49), as a sorted test for the one-face theorem of
Section 48. A pinned
plane input is read as a record: its multigraph code and its pins as pairs
`(vertex, colour)` of natural numbers. If two pins at one vertex prescribe
different colours, the value is zero. Otherwise the pins are replaced by the
first pin at every pinned vertex (`firstPins`); this does not change the set
of colourings agreeing with them. The record then becomes a checked graph code
with at most one pin per vertex (`twistSource`), and

* `pinnedValue_twistSheet`: the pinned value of the sorted sheet of
  `c · twistTwinBlock` is `c^|E|` times the pinned graph value of the twinned
  double of the twist on `twistSource`, or zero if the pins clash;
* `cofacialPinsPromise_twistSource`: `twistSource` has every vertex pinned at
  most once and its pinned vertices on one face (the apex graph is plane).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Paper.RealHadamard SymPlGH.Paper.Example
open SymPlGH.Problem.GraphMatrix
open PlanarHom.Complexity
open scoped BigOperators

/-! ### Pins as pairs of numbers -/

/-- Equality of two vertex numbers. -/
def vertexTest (p : ℕ × ℕ) : Bool := decide (p.1 = p.2)

theorem vertexTest_equivalence : Equivalence (PlanarHom.ListDedupMachines.Rel vertexTest) :=
  ⟨fun _ => by simp [PlanarHom.ListDedupMachines.Rel, vertexTest],
    fun h => by simp_all [PlanarHom.ListDedupMachines.Rel, vertexTest],
    fun h₁ h₂ => by simp_all [PlanarHom.ListDedupMachines.Rel, vertexTest]⟩

/-- The first pin at every pinned vertex, in the order of the pins. -/
def firstPins (pins : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  PlanarHom.ListDedupMachines.dedupByFirst vertexTest pins

theorem firstPins_sublist (pins : List (ℕ × ℕ)) : (firstPins pins).Sublist pins :=
  PlanarHom.ListDedupMachines.dedupByFirst_sublist _ _

theorem firstPins_keys_nodup (pins : List (ℕ × ℕ)) : ((firstPins pins).map Prod.fst).Nodup := by
  have h := PlanarHom.ListDedupMachines.dedupByFirst_pairwise vertexTest vertexTest_equivalence pins
  rw [List.Nodup, List.pairwise_map]
  exact h.imp fun hr => by simpa [PlanarHom.ListDedupMachines.Rel, vertexTest] using hr

theorem firstPins_cover (pins : List (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p ∈ pins) :
    ∃ s ∈ firstPins pins, s.1 = p.1 := by
  obtain ⟨s, hs, hr⟩ := PlanarHom.ListDedupMachines.dedupByFirst_coverage vertexTest
    vertexTest_equivalence pins p hp
  exact ⟨s, hs, by simpa [PlanarHom.ListDedupMachines.Rel, vertexTest, eq_comm] using hr⟩

theorem pinsClash_eq_false {pins : List (ℕ × ℕ)} (h : pinsClash pins = false) :
    ∀ p ∈ pins, ∀ p' ∈ pins, p.1 = p'.1 → p.2 = p'.2 := by
  intro p hp p' hp' hk
  by_contra hne
  have : pinsClash pins = true := by
    unfold pinsClash
    rw [List.any_eq_true]
    refine ⟨p, hp, ?_⟩
    rw [List.any_eq_true]
    exact ⟨p', hp', by simp [pinClash, hk, hne]⟩
  rw [h] at this
  exact Bool.false_ne_true this

theorem pinsClash_eq_true {pins : List (ℕ × ℕ)} (h : pinsClash pins = true) :
    ∃ p ∈ pins, ∃ p' ∈ pins, p.1 = p'.1 ∧ p.2 ≠ p'.2 := by
  unfold pinsClash at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨p', hp', h⟩ := h
  refine ⟨p, hp, p', hp', ?_⟩
  unfold pinClash at h
  split_ifs at h with hk
  · exact ⟨hk, by simpa using h⟩

/-- The colour of the vertex `i` under `a`, as a number, and `0` for a number
that is not a vertex. -/
def pinColourAt {n q : ℕ} (a : Fin n → Fin q) (i : ℕ) : ℕ :=
  if h : i < n then (a ⟨i, h⟩).val else 0

/-- The colouring `a` agrees with every pin of a list of pairs of numbers. -/
def PinsHold {n q : ℕ} (a : Fin n → Fin q) (pins : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ pins, pinColourAt a p.1 = p.2

theorem not_pinsHold_of_clash {n q : ℕ} (a : Fin n → Fin q) {pins : List (ℕ × ℕ)}
    (h : pinsClash pins = true) : ¬ PinsHold a pins := by
  intro hold
  obtain ⟨p, hp, p', hp', hk, hne⟩ := pinsClash_eq_true h
  exact hne ((hold p hp).symm.trans (hk ▸ hold p' hp'))

/-- Without a clash, agreeing with the first pins is agreeing with all pins. -/
theorem pinsHold_firstPins_iff {n q : ℕ} (a : Fin n → Fin q) {pins : List (ℕ × ℕ)}
    (h : pinsClash pins = false) : PinsHold a (firstPins pins) ↔ PinsHold a pins := by
  constructor
  · intro hold p hp
    obtain ⟨s, hs, hk⟩ := firstPins_cover pins p hp
    have hs' := (firstPins_sublist pins).subset hs
    rw [← hk, hold s hs]
    exact pinsClash_eq_false h s hs' p hp hk
  · intro hold p hp
    exact hold p ((firstPins_sublist pins).subset hp)

/-- Typed pins agree with a colouring exactly when their pairs of numbers do. -/
theorem forall_pins_iff_pinsHold {n q : ℕ} (a : Fin n → Fin q) (pins : List (Fin n × Fin q)) :
    (∀ p ∈ pins, a p.1 = p.2) ↔ PinsHold a (pins.map fun p => (p.1.val, p.2.val)) := by
  unfold PinsHold
  simp only [List.mem_map, forall_exists_index, and_imp]
  constructor
  · rintro h _ p hp rfl
    simp [pinColourAt, h p hp]
  · intro h p hp
    have := h _ p hp rfl
    simp only [pinColourAt, p.1.isLt, dite_eq_left] at this
    exact Fin.ext this

/-! ### The record of a pinned input and its checked graph code -/

/-- A record of a multigraph code and pins is in range: every edge has its ends
among the vertices and the label `0`, and every pin names a vertex and one of
the sixty-four colours. -/
def TwistRecordValid (s : MixedCode × List (ℕ × ℕ)) : Prop :=
  s.1.Valid 1 0 ∧ ∀ p ∈ s.2, p.1 < s.1.vertices ∧ p.2 < 64

/-- The records in range. -/
abbrev TwistRecord := {s : MixedCode × List (ℕ × ℕ) // TwistRecordValid s}

/-- The checked graph code of a record in range, with its first pins. -/
def twistSource (s : TwistRecord) : PinnedGraphCode 64 :=
  ⟨(MixedCode.toLocalCode s.1.1 s.2.1, firstPins s.1.2), fun p hp =>
    s.2.2 p ((firstPins_sublist s.1.2).subset hp)⟩

/-- The record of a pinned plane input with sixty-four colours. -/
def twistRecord (input : PinnedFaceInput (32 + 32)) : TwistRecord :=
  ⟨(input.graph.toPlanarHomMixedCode, input.pinPairs), by
    refine ⟨⟨fun e he => ?_, fun u hu => by simp [GraphCode.toPlanarHomMixedCode] at hu⟩,
      fun p hp => ?_⟩
    · simp only [GraphCode.toPlanarHomMixedCode, List.mem_map] at he
      obtain ⟨ends, hends, rfl⟩ := he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hends
      have := input.valid ⟨i, hi⟩
      exact ⟨this.1, this.2, Nat.zero_lt_one⟩
    · simp only [PinnedFaceInput.pinPairs, List.mem_map] at hp
      obtain ⟨p, _, rfl⟩ := hp
      exact ⟨p.1.isLt, p.2.isLt⟩⟩

theorem edgesOfCode_ofEdges' {n : ℕ} (edges : List (Fin n × Fin n)) :
    edgesOfCode (ofEdges n edges) = edges := by
  apply List.ext_getElem
  · rw [edgesOfCode_length]
    simp [ofEdges]
  · intro i hi hj
    simp [edgesOfCode, ofEdges, SymPlGH.Problem.CSP.RawInstance.variableAt,
      SymPlGH.Problem.CSP.RawInstance.constraintAt, SymPlGH.Encoding.Table.entry,
      SymPlGH.Encoding.Table.boundedEntry]
    rfl

/-- The edge occurrences of a graph code as pairs of vertices. -/
def graphEnds (G : PlanarCounting.Statement.GraphCode) (v : G.Valid) :
    List (Fin G.vertices × Fin G.vertices) :=
  List.ofFn fun e => ((G.toGraph v).src e, (G.toGraph v).dst e)

theorem sourceEdges_toGraphCode (G : PlanarCounting.Statement.GraphCode) (v : G.Valid)
    (v' : (MixedCode.toGraphCode G.toPlanarHomMixedCode).Valid) :
    sourceEdges (MixedCode.toGraphCode G.toPlanarHomMixedCode) v' = graphEnds G v := by
  apply List.ext_getElem
  · simp [sourceEdges, graphEnds, MixedCode.toGraphCode, GraphCode.toPlanarHomMixedCode]
  · intro i hi hj
    simp [sourceEdges, graphEnds, MixedCode.toGraphCode, GraphCode.toPlanarHomMixedCode,
      GraphCode.toGraph]
    exact ⟨rfl, rfl⟩

/-- The edge occurrences of the checked graph code of a pinned input are those
of its graph. -/
theorem edgesOfCode_twistSource (input : PinnedFaceInput (32 + 32)) :
    edgesOfCode (twistSource (twistRecord input)).val.1 = graphEnds input.graph input.valid := by
  show edgesOfCode (ofEdges _ (sourceEdges _ _)) = _
  rw [edgesOfCode_ofEdges']
  exact sourceEdges_toGraphCode _ _ _

theorem edgeWeight_ofFn {R : Type} [CommMonoid R] {n m d : ℕ} (M : Fin d → Fin d → R)
    (a : Fin n → Fin d) (f : Fin m → Fin n × Fin n) :
    edgeWeight M (List.ofFn f) a = ∏ e, M (a (f e).1) (a (f e).2) := by
  unfold edgeWeight
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

theorem edgeWeight_twistSource {R : Type} [CommMonoid R] (M : Fin 64 → Fin 64 → R)
    (input : PinnedFaceInput (32 + 32)) (a : Fin input.graph.vertices → Fin 64) :
    edgeWeight M (edgesOfCode (twistSource (twistRecord input)).val.1) a =
      ∏ e : Fin input.graph.edges.length,
        M (a ((Witnesses.codeGraph input.graph input.valid).src e))
          (a ((Witnesses.codeGraph input.graph input.valid).dst e)) := by
  rw [edgesOfCode_twistSource]
  exact edgeWeight_ofFn M a _

theorem exponentPinCompatible_twistSource (s : TwistRecord)
    (a : Fin (twistSource s).val.1.val.variableCount → Fin 64) :
    ExponentPinCompatible (twistSource s).pins a ↔ PinsHold a (firstPins s.1.2) := by
  have hraw := pinnedGraphCode_pins_raw (twistSource s)
  unfold ExponentPinCompatible
  rw [forall_pins_iff_pinsHold, hraw]
  rfl

/-! ### The value -/

/-- **The pinned value of the twist sheet.** On a pinned plane input, the
value of the sorted sheet of `c · twistTwinBlock` is zero if two pins at one
vertex clash, and otherwise `c^|E|` times the pinned graph value of the twinned
double of the twist on the checked graph code with the first pins. -/
theorem pinnedValue_twistSheet (F : ExactFieldPresentation) (c : F.K)
    (input : PinnedFaceInput (32 + 32)) :
    pinnedValue (doublePresentation F fun r s => c * (twistTwinBlock r s : F.K)) input =
      if pinsClash input.pinPairs then 0 else
        c ^ input.graph.edges.length *
          ((pinnedGraphValue twistDoubleTable (twistSource (twistRecord input)) : ℤ) : F.K) := by
  classical
  unfold pinnedValue
  change (∑ σ : Fin input.graph.vertices → Fin (32 + 32),
    if ∀ p ∈ input.pins, σ p.1 = p.2 then
      ∏ e : Fin input.graph.edges.length,
        SymPlGH.TwoSorted.symmetricBlock (fun r s => c * (twistTwinBlock r s : F.K))
          (σ ((Witnesses.codeGraph input.graph input.valid).src e))
          (σ ((Witnesses.codeGraph input.graph input.valid).dst e))
    else 0) = _
  have hterm : ∀ σ : Fin input.graph.vertices → Fin (32 + 32),
      (∏ e : Fin input.graph.edges.length,
        SymPlGH.TwoSorted.symmetricBlock (fun r s => c * (twistTwinBlock r s : F.K))
          (σ ((Witnesses.codeGraph input.graph input.valid).src e))
          (σ ((Witnesses.codeGraph input.graph input.valid).dst e))) =
        c ^ input.graph.edges.length *
          ((edgeWeight twistDoubleTable (edgesOfCode (twistSource (twistRecord input)).val.1) σ :
              ℤ) :
            F.K) := by
    intro σ
    rw [edgeWeight_twistSource, Int.cast_prod]
    symm
    rw [show c ^ input.graph.edges.length = ∏ _e : Fin input.graph.edges.length, c by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => (symmetricBlock_twistTwinBlock c _ _).symm
  have hcond : ∀ σ : Fin input.graph.vertices → Fin (32 + 32),
      (∀ p ∈ input.pins, σ p.1 = p.2) ↔ PinsHold σ input.pinPairs :=
    fun σ => forall_pins_iff_pinsHold σ input.pins
  split_ifs with hclash
  · refine Finset.sum_eq_zero fun σ _ => ?_
    rw [ite_eq_right_iff]
    intro h
    exact absurd ((hcond σ).mp h) (not_pinsHold_of_clash σ hclash)
  · rw [Bool.not_eq_true] at hclash
    unfold pinnedGraphValue
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hc : ExponentPinCompatible (twistSource (twistRecord input)).pins σ ↔
        ∀ p ∈ input.pins, σ p.1 = p.2 :=
      (exponentPinCompatible_twistSource (twistRecord input) σ).trans
        ((pinsHold_firstPins_iff σ hclash).trans (hcond σ).symm)
    rw [if_congr hc rfl rfl]
    split_ifs
    · exact hterm σ
    · simp

/-! ### The promise -/

theorem pinnedSet_twistSource_subset (input : PinnedFaceInput (32 + 32)) :
    pinnedSet (twistSource (twistRecord input)) ⊆ pinnedFaceSet input := by
  intro v hv
  simp only [pinnedSet, List.mem_toFinset, List.mem_map] at hv
  obtain ⟨pin, hpin, rfl⟩ := hv
  have hraw := pinnedGraphCode_pins_raw (twistSource (twistRecord input))
  have hmem : (pin.1.val, pin.2.val) ∈ firstPins input.pinPairs := by
    have : (pin.1.val, pin.2.val) ∈ (twistSource (twistRecord input)).pins.map
        (fun pin => (pin.1.val, pin.2.val)) := List.mem_map_of_mem hpin
    rw [hraw] at this
    exact this
  have hmem' := (firstPins_sublist _).subset hmem
  simp only [PinnedFaceInput.pinPairs, List.mem_map] at hmem'
  obtain ⟨p, hp, hpv⟩ := hmem'
  have hv : p.1 = pin.1 := Fin.ext (congrArg Prod.fst hpv)
  rw [← hv]
  unfold pinnedFaceSet
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)

theorem constraints_length_twistSource (input : PinnedFaceInput (32 + 32)) :
    (twistSource (twistRecord input)).val.1.val.constraints.length = input.graph.edges.length := by
  have h := congrArg List.length (edgesOfCode_twistSource input)
  rw [edgesOfCode_length] at h
  exact h.trans (List.length_ofFn)

theorem codeGraph_twistSource (input : PinnedFaceInput (32 + 32))
    (e : Fin (twistSource (twistRecord input)).val.1.val.constraints.length) :
    (RealHadamard.codeGraph (twistSource (twistRecord input)).val.1).src e =
        (input.graph.toGraph input.valid).src (Fin.cast (constraints_length_twistSource input) e) ∧
      (RealHadamard.codeGraph (twistSource (twistRecord input)).val.1).dst e =
        (input.graph.toGraph input.valid).dst (Fin.cast
            (constraints_length_twistSource input) e) := by
  have h := List.getElem_of_eq (edgesOfCode_twistSource input) (i := e.val) (by simp)
  have hlt : e.val < (graphEnds input.graph input.valid).length := by
    simpa [graphEnds, constraints_length_twistSource input] using e.isLt
  have h2 : (graphEnds input.graph input.valid)[e.val]'hlt =
      ((input.graph.toGraph input.valid).src (Fin.cast (constraints_length_twistSource input) e),
        (input.graph.toGraph input.valid).dst (Fin.cast
            (constraints_length_twistSource input) e)) := by
    simp [graphEnds]
    exact ⟨rfl, rfl⟩
  have h3 := h.trans h2
  simp only [edgesOfCode, List.getElem_ofFn] at h3
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

/-- **The promise of the cofacial-pins evaluation** holds on the checked graph
code of a pinned plane input: every vertex is pinned at most once, and the
pinned vertices lie on one face. -/
theorem cofacialPinsPromise_twistSource (input : PinnedFaceInput (32 + 32)) :
    CofacialPinsPromise (twistSource (twistRecord input)) := by
  classical
  refine ⟨?_, ?_⟩
  · have hraw := pinnedGraphCode_pins_raw (twistSource (twistRecord input))
    have hk : (((twistSource (twistRecord input)).pins.map Prod.fst).map Fin.val) =
        (firstPins input.pinPairs).map Prod.fst := by
      rw [← show (twistSource (twistRecord input)).val.2 = firstPins input.pinPairs from rfl,
          ← hraw,
        List.map_map, List.map_map]
      rfl
    have hn := firstPins_keys_nodup input.pinPairs
    rw [← hk] at hn
    exact hn.of_map _
  · have h0 := apexGraph_isPlane_of_pinnedFaceInput input
    have hsub := pinnedSet_twistSource_subset input
    let edge : (Fin (twistSource (twistRecord input)).val.1.val.constraints.length ⊕
        (pinnedSet (twistSource (twistRecord input)))) →
        (Fin input.graph.edges.length ⊕ (pinnedFaceSet input)) :=
      Sum.map (Fin.cast (constraints_length_twistSource input)) fun p => ⟨p.1, hsub p.2⟩
    refine fromPlanarHomGraph_isPlane (planarHom_of_injectiveGraphMap (toPlanarHomGraph_planar h0)
      (H := toPlanarHomGraph (apexGraph (RealHadamard.codeGraph
          (twistSource (twistRecord input)).val.1)
        (pinnedSet (twistSource (twistRecord input))))) id edge Function.injective_id ?_ ?_ ?_)
    · rintro (a | a) (b | b) h
      · simp only [edge, Sum.map_inl, Sum.inl.injEq] at h
        exact congrArg Sum.inl (Fin.cast_injective _ h)
      · simp [edge] at h
      · simp [edge] at h
      · simp only [edge, Sum.map_inr, Sum.inr.injEq] at h
        exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj h))
    · rintro (e | p)
      · exact congrArg Sum.inl (codeGraph_twistSource input e).1.symm
      · rfl
    · rintro (e | p)
      · exact congrArg Sum.inl (codeGraph_twistSource input e).2.symm
      · rfl

end SymPlGH.Paper.Witnesses
