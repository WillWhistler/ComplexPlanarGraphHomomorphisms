module

public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedPlaneInput
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.Conditional
public import PlanarHom.EdgeSubstitutionAllocation
public import PlanarHom.PlanarRibbonExistence

/-!
# Replicating two-sorted edge occurrences

Each edge slot receives its own number of copies and stays in the
original shore numbering. A fixed copy count for each Boolean flag
gives a standard TM2 printer for the resulting plane graph.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open scoped BigOperators

/-- The graph code with each edge repeated the given number of times. -/
def GraphCode.replicateEdgeOccurrences (g : GraphCode) (count : Fin g.edges.length → ℕ) :
    GraphCode where
  leftVertices := g.leftVertices
  rightVertices := g.rightVertices
  edges := (List.ofFn fun e => List.replicate (count e) (g.edges.get e)).flatten

/-- The output edge positions are the old edge occurrences paired with
their private copy indices. -/
def GraphCode.replicatedEdgeEquiv (g : GraphCode) (count : Fin g.edges.length → ℕ) :
    (Σ e : Fin g.edges.length, Fin (count e)) ≃ Fin (g.replicateEdgeOccurrences count).edges.length :=
  (Equiv.sigmaCongrRight (fun _ => finCongr (List.length_replicate).symm)).trans
    (PlanarHom.EdgeSubstitution.ofFnBlockEquiv fun e => List.replicate (count e) (g.edges.get e))

/-- Each copy of an edge in the replicated code is the edge itself. -/
theorem GraphCode.get_replicatedEdgeEquiv (g : GraphCode) (count : Fin g.edges.length → ℕ)
    (i : Σ e : Fin g.edges.length, Fin (count e)) :
    (g.replicateEdgeOccurrences count).edges.get (g.replicatedEdgeEquiv count i) =
      g.edges.get i.1 := by
  unfold GraphCode.replicatedEdgeEquiv GraphCode.replicateEdgeOccurrences
  rw [Equiv.trans_apply, PlanarHom.EdgeSubstitution.get_ofFnBlockEquiv]
  simp

/-- Replicating the edge occurrences of a valid graph code gives a valid code. -/
theorem GraphCode.replicateEdgeOccurrences_valid (g : GraphCode) (h : g.Valid)
    (count : Fin g.edges.length → ℕ) : (g.replicateEdgeOccurrences count).Valid := by
  intro e
  obtain ⟨i, rfl⟩ := (g.replicatedEdgeEquiv count).surjective e
  rw [g.get_replicatedEdgeEquiv]
  exact h i.1

/-- The printed copies have the same original vertices and both ends
of each numbered occurrence are inherited from its original edge. -/
def GraphCode.replicatedIncidenceEquiv (g : GraphCode) (h : g.Valid)
    (count : Fin g.edges.length → ℕ) :
    PlanarHom.MultiGraph.IncidenceEquiv
      ((toPlanarHomGraph (g.toGraph h)).replicateOccurrences count)
      (toPlanarHomGraph ((g.replicateEdgeOccurrences count).toGraph
        (g.replicateEdgeOccurrences_valid h count))) where
  vertex := Equiv.refl _
  edge := g.replicatedEdgeEquiv count
  src_eq i := by
    apply congrArg Sum.inl
    apply Fin.ext
    exact congrArg Prod.fst (g.get_replicatedEdgeEquiv count i)
  dst_eq i := by
    apply congrArg Sum.inr
    apply Fin.ext
    exact congrArg Prod.snd (g.get_replicatedEdgeEquiv count i)

/-- The plane input with each edge repeated the given number of times. -/
def PlaneInput.replicateEdgeOccurrences (input : PlaneInput)
    (count : Fin input.val.edges.length → ℕ) : PlaneInput :=
  ⟨input.val.replicateEdgeOccurrences count, by
    obtain ⟨valid, plane⟩ := input.property
    refine ⟨input.val.replicateEdgeOccurrences_valid valid count, ?_⟩
    exact fromPlanarHomGraph_isPlane
      ((input.val.replicatedIncidenceEquiv valid count).planar_iff.mp
        ((toPlanarHomGraph_planar plane).replicateOccurrences count))⟩

/-- Replicating each physical edge changes only its exponent in the
weighted sum. The original vertex weights remain at the same sites. -/
theorem weightedEdgeTableValue_replicateEdgeOccurrences
    {L R K : Type*} [Fintype L] [Fintype R] [CommSemiring K]
    (input : PlaneInput) (count : Fin input.val.edges.length → ℕ)
    (block : L → R → K)
    (leftWeight : Fin input.val.leftVertices → L → K)
    (rightWeight : Fin input.val.rightVertices → R → K) :
    weightedEdgeTableValue (input.replicateEdgeOccurrences count).val
        (Classical.choose (input.replicateEdgeOccurrences count).property)
        (fun _ => block) leftWeight rightWeight =
      weightedEdgeTableValue input.val (Classical.choose input.property)
        (fun e a b => block a b ^ count e) leftWeight rightWeight := by
  unfold weightedEdgeTableValue
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro right _
  congr 2
  let g := input.val
  let q := input.replicateEdgeOccurrences count
  let h := Classical.choose input.property
  let hq := Classical.choose q.property
  change (∏ i : Fin q.val.edges.length,
    block (left ⟨(q.val.edges.get i).1, (hq i).1⟩)
      (right ⟨(q.val.edges.get i).2, (hq i).2⟩)) =
    ∏ e : Fin g.edges.length,
      block (left ⟨(g.edges.get e).1, (h e).1⟩)
        (right ⟨(g.edges.get e).2, (h e).2⟩) ^ count e
  calc
    _ = ∏ i : Σ e : Fin g.edges.length, Fin (count e),
        block (left ⟨(g.edges.get i.1).1, (h i.1).1⟩)
          (right ⟨(g.edges.get i.1).2, (h i.1).2⟩) := by
      symm
      apply Fintype.prod_equiv (g.replicatedEdgeEquiv count)
      intro i
      have he := g.get_replicatedEdgeEquiv count i
      apply congrArg₂ block
      · apply congrArg left
        exact Fin.ext (congrArg Prod.fst he).symm
      · apply congrArg right
        exact Fin.ext (congrArg Prod.snd he).symm
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro e _
      change (∏ _ : Fin (count e),
        block (left ⟨(g.edges.get e).1, (h e).1⟩)
          (right ⟨(g.edges.get e).2, (h e).2⟩)) = _
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The unmarked value reads the pointwise power of the old edge
table at each original slot. -/
theorem bareValue_replicateEdgeOccurrences {l r : ℕ} (P : Presentation l r)
    (input : PlaneInput) (count : Fin input.val.edges.length → ℕ) :
    bareValue P (input.replicateEdgeOccurrences count) =
      edgeTableValue input.val (Classical.choose input.property)
        (fun e a b => P.block a b ^ count e) := by
  rw [bareValue_eq_edgeTableValue]
  exact weightedEdgeTableValue_replicateEdgeOccurrences input count P.block
    (fun _ _ => 1) (fun _ _ => 1)

/-- The plane input with flagged and unflagged edges repeated by the two given counts. -/
def FlaggedPlaneInput.replicateEdges (input : FlaggedPlaneInput)
    (unflagged flagged : ℕ) : PlaneInput :=
  input.val.1.replicateEdgeOccurrences (fun e => if input.flag e then flagged else unflagged)

abbrev U_twoSortedOccurrenceReplication := unaryNatBitEncoding
abbrev TwoSortedOccurrenceReplication.N := natBitEncoding
open TwoSortedOccurrenceReplication
abbrev TwoSortedOccurrenceReplication.E := prodBitEncoding N N
abbrev TwoSortedOccurrenceReplication.Edges := listBitEncoding E
abbrev Flag_twoSortedOccurrenceReplication := boolBitEncoding
abbrev TwoSortedOccurrenceReplication.EF := prodBitEncoding E Flag_twoSortedOccurrenceReplication
abbrev CodeTuple := prodBitEncoding U_twoSortedOccurrenceReplication (prodBitEncoding U_twoSortedOccurrenceReplication Edges)

def replicateFlaggedEdgeProgram (unflagged flagged : ℕ) :
    Program ((ℕ × ℕ) × Bool) (List (ℕ × ℕ)) EF Edges := by
  let edge := projectFirst E Flag_twoSortedOccurrenceReplication
  let flag := projectSecond E Flag_twoSortedOccurrenceReplication
  let yes := (listFixedPrograms E E (List.replicate flagged (Program.identity E))).comp edge
  let no := (listFixedPrograms E E (List.replicate unflagged (Program.identity E))).comp edge
  exact (selectByBool Edges).comp (flag.fanout (yes.fanout no))

@[simp] theorem replicateFlaggedEdgeProgram_run (unflagged flagged : ℕ)
    (input : (ℕ × ℕ) × Bool) :
    (replicateFlaggedEdgeProgram unflagged flagged).run input =
      List.replicate (if input.2 then flagged else unflagged) input.1 := by
  cases input with
  | mk edge flag =>
    cases flag <;> simp [replicateFlaggedEdgeProgram, List.map_replicate]

theorem zip_edgeRows_ofFn {A : Type} (edges : List (ℕ × ℕ)) (rows : List A)
    (hlen : rows.length = edges.length) :
    edges.zip rows = List.ofFn (fun e : Fin edges.length =>
      (edges.get e, rows.get (Fin.cast hlen.symm e))) := by
  apply List.ext_getElem
  · simp [List.length_zip, hlen]
  · intro i hi hj
    rw [List.getElem_zip, List.getElem_ofFn]
    rfl

def GraphCode.replaceEdgeRowsProgram :
    Program (GraphCode × List (ℕ × ℕ)) GraphCode (prodBitEncoding graphNumericEncoding Edges)
      graphNumericEncoding := by
  let inputBits := prodBitEncoding graphNumericEncoding Edges
  let unpack := Program.ofPolytime graphNumericEncoding CodeTuple
    (fun g : GraphCode => (g.leftVertices, (g.rightVertices, g.edges))) (by
      apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
        (inputMap := fun g : GraphCode => (g.leftVertices, (g.rightVertices, g.edges)))
        (raw := (Program.identity CodeTuple).polytime)
      · intro _
        rfl
      · intro _
        rfl)
  let tuple := unpack.comp (projectFirst graphNumericEncoding Edges)
  let left := (projectFirst U_twoSortedOccurrenceReplication (prodBitEncoding U_twoSortedOccurrenceReplication Edges)).comp tuple
  let right := (projectFirst U_twoSortedOccurrenceReplication Edges).comp ((projectSecond U_twoSortedOccurrenceReplication (prodBitEncoding U_twoSortedOccurrenceReplication Edges)).comp tuple)
  let out := left.fanout (right.fanout (projectSecond graphNumericEncoding Edges))
  exact Program.ofPolytime inputBits graphNumericEncoding
    (fun input => { input.1 with edges := input.2 }) (by
      apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
        (inputMap := id) (raw := out.polytime)
      · intro _
        rfl
      · intro _
        rfl)

def flaggedNumericReplicationProgram (unflagged flagged : ℕ) :
    Program FlaggedPlaneInput GraphCode flaggedPlaneInputBits graphNumericEncoding := by
  let graph := PlaneInput.publicToNumericProgram.comp flaggedGraphProgram
  let edges := GraphCode.edgeRowsProgram.comp graph
  let zipped := (zipFramedListsWithDefault E Flag_twoSortedOccurrenceReplication false).comp (edges.fanout flaggedFlagsProgram)
  let repeated := ((flattenFramedList E).comp (mapFramedList (replicateFlaggedEdgeProgram unflagged flagged))).comp zipped
  exact (GraphCode.replaceEdgeRowsProgram.comp (graph.fanout repeated)).transport
    (fun input => (input.replicateEdges unflagged flagged).val) (fun input => by
      have hz : zipped.run input = input.val.1.val.edges.zip input.val.2 := by
        change (zipFramedListsWithDefault E Flag_twoSortedOccurrenceReplication false).run
          (input.val.1.val.edges, input.val.2) = _
        exact zipFramedListsWithDefault_eq_zip_of_length_eq E Flag_twoSortedOccurrenceReplication false
          input.val.1.val.edges input.val.2 input.property.symm
      have he : repeated.run input =
          (input.replicateEdges unflagged flagged).val.edges := by
        change ((flattenFramedList E).comp
          (mapFramedList (replicateFlaggedEdgeProgram unflagged flagged))).run (zipped.run input) = _
        rw [hz, zip_edgeRows_ofFn input.val.1.val.edges input.val.2 input.property]
        simp only [Program.comp_run, mapFramedList_run, flattenFramedList_run,
          List.map_ofFn, Function.comp_def, replicateFlaggedEdgeProgram_run]
        rfl
      change { input.val.1.val with edges := repeated.run input } = _
      rw [he]
      rfl)

/-- Physical printer for the flag-selected copies, including count zero. -/
def flaggedReplicationProgram (unflagged flagged : ℕ) :
    Program FlaggedPlaneInput PlaneInput flaggedPlaneInputBits publicInputBits :=
  Program.ofPolytime _ _ (fun input => input.replicateEdges unflagged flagged) (by
    let raw := GraphCode.numericToPublicProgram.comp
      (flaggedNumericReplicationProgram unflagged flagged)
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := id) (raw := raw.polytime)
    · intro _
      rfl
    · intro input
      change encodeAlphabetWord (encodeGraphCode (input.replicateEdges unflagged flagged).val) =
        encodeAlphabetWord (encodePlaneInput (input.replicateEdges unflagged flagged))
      rfl)

/-- Running `flaggedReplicationProgram` on `input` returns `input.replicateEdges unflagged
    flagged`. -/
@[simp] theorem flaggedReplicationProgram_run (unflagged flagged : ℕ)
    (input : FlaggedPlaneInput) :
    (flaggedReplicationProgram unflagged flagged).run input = input.replicateEdges unflagged flagged :=
  rfl

/-- Several copies may be specified for one occurrence, with one
physical unary word per original edge slot. -/
abbrev EdgeMultiplicityInput :=
  {record : PlaneInput × List ℕ // record.2.length = record.1.val.edges.length}

abbrev TwoSortedOccurrenceReplication.Counts := listBitEncoding U_twoSortedOccurrenceReplication

/-- The bit encoding of `EdgeMultiplicityInput`. -/
def edgeMultiplicityBits : BitEncoding EdgeMultiplicityInput :=
  (prodBitEncoding publicInputBits Counts).restrict
    (fun record => record.2.length = record.1.val.edges.length)

/-- The multiplicity of an edge. -/
def EdgeMultiplicityInput.countAt (input : EdgeMultiplicityInput)
    (edge : Fin input.val.1.val.edges.length) : ℕ :=
  input.val.2.get (Fin.cast input.property.symm edge)

/-- The plane input with each edge repeated by its multiplicity. -/
def EdgeMultiplicityInput.expanded (input : EdgeMultiplicityInput) : PlaneInput :=
  input.val.1.replicateEdgeOccurrences input.countAt

/-- A unary count has one unit frame per printed edge. -/
def repeatEdgeByUnaryProgram :
    Program ((ℕ × ℕ) × ℕ) (List (ℕ × ℕ)) (prodBitEncoding E U_twoSortedOccurrenceReplication) Edges :=
  Program.ofPolytime _ _ (fun input => List.replicate input.2 input.1) (by
    let raw := retainedWordRow (projectFirst E unitBitEncoding)
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := fun input : (ℕ × ℕ) × ℕ => (input.1, List.replicate input.2 ()))
      (raw := raw.polytime)
    · intro _
      rfl
    · intro input
      change Edges.encode ((List.replicate input.2 ()).map fun _ => input.1) =
        Edges.encode (List.replicate input.2 input.1)
      rw [List.map_replicate])

def countedNumericReplicationProgram :
    Program EdgeMultiplicityInput GraphCode edgeMultiplicityBits graphNumericEncoding := by
  let extract := (projectFirst publicInputBits Counts).restrictInput
    (predicate := fun input => input.2.length = input.1.val.edges.length)
  let counts := (projectSecond publicInputBits Counts).restrictInput
    (predicate := fun input => input.2.length = input.1.val.edges.length)
  let graph := PlaneInput.publicToNumericProgram.comp extract
  let edges := GraphCode.edgeRowsProgram.comp graph
  let zipped := (zipFramedListsWithDefault E U_twoSortedOccurrenceReplication 0).comp (edges.fanout counts)
  let repeated := ((flattenFramedList E).comp (mapFramedList repeatEdgeByUnaryProgram)).comp zipped
  exact (GraphCode.replaceEdgeRowsProgram.comp (graph.fanout repeated)).transport
    (fun input : EdgeMultiplicityInput => input.expanded.val) (fun input => by
      have hz : zipped.run input = input.val.1.val.edges.zip input.val.2 := by
        change (zipFramedListsWithDefault E U_twoSortedOccurrenceReplication 0).run
          (input.val.1.val.edges, input.val.2) = _
        exact zipFramedListsWithDefault_eq_zip_of_length_eq E U_twoSortedOccurrenceReplication 0
          input.val.1.val.edges input.val.2 input.property.symm
      have he : repeated.run input = (EdgeMultiplicityInput.expanded input).val.edges := by
        change ((flattenFramedList E).comp (mapFramedList repeatEdgeByUnaryProgram)).run
          (zipped.run input) = _
        rw [hz, zip_edgeRows_ofFn input.val.1.val.edges input.val.2 input.property]
        simp only [Program.comp_run, mapFramedList_run, flattenFramedList_run,
          List.map_ofFn, Function.comp_def]
        rfl
      change { input.val.1.val with edges := repeated.run input } = _
      rw [he]
      rfl)

/-- Unbounded occurrence counts are paid by their unary input lengths. -/
def countedReplicationProgram :
    Program EdgeMultiplicityInput PlaneInput edgeMultiplicityBits publicInputBits :=
  Program.ofPolytime _ _ EdgeMultiplicityInput.expanded (by
    let raw := GraphCode.numericToPublicProgram.comp countedNumericReplicationProgram
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := id) (raw := raw.polytime)
    · intro _
      rfl
    · intro input
      change encodeAlphabetWord (encodeGraphCode input.expanded.val) =
        encodeAlphabetWord (encodePlaneInput input.expanded)
      rfl)

/-- Running `countedReplicationProgram` on `input` returns `input.expanded`. -/
@[simp] theorem countedReplicationProgram_run (input : EdgeMultiplicityInput) :
    countedReplicationProgram.run input = input.expanded := rfl

end SymPlGH.TwoSorted
