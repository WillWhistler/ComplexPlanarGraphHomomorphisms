module

public import SymPlGH.Paper.GaussSumComputable
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOddPacketWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedPlaneInput
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# The Gauss sum on every bipartite graph with named sides (Lemma 11.4)

An input is a bipartite graph with named sides, planar or not: a graph code (the numbers of
left and right vertices and the list of edges, each from a left vertex to a right vertex,
parallel edges allowed) together with one list of weights at each vertex, any list at all,
written as a list of words over the palette of the vertex's side (`NamedGraphInput`). Its value
`namedGraphValue` sums, over the colourings of the two sides, one block entry per edge and one
weight value per entry of each list.

`namedGraphValue_polytime_of_quadraticType_odd` is Lemma 11.4: for a weighted Hadamard matrix of
quadratic type on a group of odd order whose weights take their values in a number field, the
value is computable in polynomial time on every such input. The program prints one local table
for each edge and one for each entry of each list and sums their product over the colourings by
the fixed-product quadratic evaluator, as in the planar case; the computation does not use a
drawing, the degrees, or the order of the group.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured

section Domain

variable {r q : ℕ} (P : Presentation r q)

/-- A graph code with one word of palette indices at each vertex of each side. -/
abbrev NamedGraphRaw :=
  GraphCode × (List (List (Fin P.leftFields.length)) × List (List (Fin P.rightFields.length)))

/-- Every edge runs from a left vertex to a right vertex, and there is one word for each
vertex of each side. -/
def NamedGraphRaw.Ok (x : NamedGraphRaw P) : Prop :=
  x.1.Valid ∧ x.2.1.length = x.1.leftVertices ∧ x.2.2.length = x.1.rightVertices

/-- A bipartite graph with named sides, planar or not, and a list of weights at each vertex. -/
abbrev NamedGraphInput := {x : NamedGraphRaw P // NamedGraphRaw.Ok P x}

/-- The bits of a raw input: the numeric graph code and the two lists of words. -/
def namedGraphRawBits : BitEncoding (NamedGraphRaw P) :=
  prodBitEncoding graphNumericEncoding
    (prodBitEncoding (listBitEncoding (listBitEncoding (finBitEncoding P.leftFields.length)))
      (listBitEncoding (listBitEncoding (finBitEncoding P.rightFields.length))))

/-- An input uses the bits of its underlying raw input. -/
def namedGraphInputBits : BitEncoding (NamedGraphInput P) :=
  BitEncoding.restrict (namedGraphRawBits P) (NamedGraphRaw.Ok P)

variable {P}

/-- The list of weights at a left vertex. -/
def NamedGraphInput.leftMarks (x : NamedGraphInput P) (v : Fin x.val.1.leftVertices) :
    List (Fin P.leftFields.length) :=
  x.val.2.1.get (Fin.cast x.property.2.1.symm v)

/-- The list of weights at a right vertex. -/
def NamedGraphInput.rightMarks (x : NamedGraphInput P) (v : Fin x.val.1.rightVertices) :
    List (Fin P.rightFields.length) :=
  x.val.2.2.get (Fin.cast x.property.2.2.symm v)

variable (P)

/-- The value of a weighted matrix at a bipartite graph with named sides and lists of weights:
the sum over the colourings of the product of one block entry per edge and one weight value per
entry of each list. -/
noncomputable def namedGraphValue (x : NamedGraphInput P) : P.field.K := by
  classical
  let g := x.val.1
  let h := x.property.1
  exact ∑ leftAssignment : Fin g.leftVertices → Fin r,
    ∑ rightAssignment : Fin g.rightVertices → Fin q,
      (∏ e : Fin g.edges.length,
        P.block
          (leftAssignment ⟨(g.edges.get e).1, (h e).1⟩)
          (rightAssignment ⟨(g.edges.get e).2, (h e).2⟩)) *
      (∏ v : Fin g.leftVertices,
        ((x.leftMarks v).map (fun label => P.leftFields.get label (leftAssignment v))).prod) *
      (∏ v : Fin g.rightVertices,
        ((x.rightMarks v).map (fun label => P.rightFields.get label (rightAssignment v))).prod)

/-- The input of a graph code with named sides and arbitrary lists of weights at its vertices. -/
def NamedGraphInput.ofGraph (g : GraphCode) (hg : g.Valid)
    (leftMarks : Fin g.leftVertices → List (Fin P.leftFields.length))
    (rightMarks : Fin g.rightVertices → List (Fin P.rightFields.length)) : NamedGraphInput P :=
  ⟨(g, (List.ofFn leftMarks, List.ofFn rightMarks)), hg, by simp, by simp⟩

/-- The value of the input of a graph code with named sides and arbitrary lists of weights is
the sum over the colourings of one block entry per edge and one weight value per entry of each
list. -/
theorem namedGraphValue_ofGraph (g : GraphCode) (hg : g.Valid)
    (leftMarks : Fin g.leftVertices → List (Fin P.leftFields.length))
    (rightMarks : Fin g.rightVertices → List (Fin P.rightFields.length)) :
    namedGraphValue P (NamedGraphInput.ofGraph P g hg leftMarks rightMarks) =
      ∑ leftAssignment : Fin g.leftVertices → Fin r,
        ∑ rightAssignment : Fin g.rightVertices → Fin q,
          (∏ e : Fin g.edges.length,
            P.block
              (leftAssignment ⟨(g.edges.get e).1, (hg e).1⟩)
              (rightAssignment ⟨(g.edges.get e).2, (hg e).2⟩)) *
          (∏ v : Fin g.leftVertices,
            ((leftMarks v).map (fun label => P.leftFields.get label (leftAssignment v))).prod) *
          (∏ v : Fin g.rightVertices,
            ((rightMarks v).map (fun label => P.rightFields.get label (rightAssignment v))).prod) := by
  simp [namedGraphValue, NamedGraphInput.ofGraph, NamedGraphInput.leftMarks,
    NamedGraphInput.rightMarks]
  rfl

/-- The input of a plane graph with lists of weights. -/
def NamedGraphInput.ofFielded (x : FieldedInput P) : NamedGraphInput P :=
  NamedGraphInput.ofGraph P x.graph.val (Classical.choose x.graph.property) x.leftMarks
    x.rightMarks

/-- On a plane graph the value is the value of the fielded input. -/
theorem namedGraphValue_ofFielded (x : FieldedInput P) :
    namedGraphValue P (NamedGraphInput.ofFielded P x) = fieldedValue P x := by
  rw [NamedGraphInput.ofFielded, namedGraphValue_ofGraph]
  rfl

end Domain

namespace QuadraticTypeEvaluation

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Medial FiniteNetworkCyclicSmith
open SymPlGH.TwoSorted.TwoPrimaryMarkLift
open SymPlGH.Paper.QuadraticPhase
open scoped Classical BigOperators

abbrev GaussSumNamedBipartite.NU := unaryNatBitEncoding
open GaussSumNamedBipartite
abbrev NWordBits (labels : ℕ) := listBitEncoding (finBitEncoding labels)
abbrev NSiteBits (labels : ℕ) := prodBitEncoding natBitEncoding (prodBitEncoding NU (NWordBits labels))

/-- The sites of a list of words: each word with its index and a zero in the slot of the
degree, which the vertex clients do not read. -/
def namedWordSitesProgram (labels : ℕ) :
    Program (List (List (Fin labels))) (List (ℕ × (ℕ × List (Fin labels))))
      (listBitEncoding (NWordBits labels)) (listBitEncoding (NSiteBits labels)) :=
  (enumerateFramedList (prodBitEncoding NU (NWordBits labels))).comp
    (mapFramedList ((constant (NWordBits labels) NU 0).fanout (Program.identity (NWordBits labels))))

theorem namedWordSitesProgram_run {labels n : ℕ} (word : Fin n → List (Fin labels)) :
    (namedWordSitesProgram labels).run (List.ofFn word) =
      List.ofFn (fun i : Fin n => (i.val, (0, word i))) := by
  simp only [namedWordSitesProgram, Program.comp_run, mapFramedList_run, enumerateFramedList_run,
    List.map_ofFn, List.mapIdx_eq_ofFn, List.length_ofFn, List.get_ofFn]
  apply List.ext_get (by simp)
  intro i h1 h2
  simp [Program.fanout_run, constant_run, Program.identity_run]

theorem list_eq_ofFn_get_cast {X : Type} (xs : List X) {n : ℕ} (e : xs.length = n) :
    xs = List.ofFn (fun i : Fin n => xs.get (Fin.cast e.symm i)) := by
  subst n
  exact (List.ofFn_get xs).symm

variable {A : Type} [AddCommGroup A] (C : FixedAffineProductPresentation A)
variable {q : ℕ} {P : Presentation q q}

abbrev NCodec (P : Presentation q q) := P.field.cyclicNetworkCodecPresentation q

/-- Print the network of local tables of a raw input: one edge table per edge and one table per
entry of each word. -/
def namedPrintProgram (block : Fin q → Fin q → (NCodec P).K)
    (leftRows : Fin P.leftFields.length → List NumericRow)
    (leftTable : Fin P.leftFields.length → Fin q → (NCodec P).K)
    (rightRows : Fin P.rightFields.length → List NumericRow)
    (rightTable : Fin P.rightFields.length → Fin q → (NCodec P).K) :
    Program (NamedGraphRaw P) (FixedProductFiniteTableWord (NCodec P)) (namedGraphRawBits P)
      (fixedProductFiniteTableWordBits (NCodec P)) := by
  let PB := fixedProductFiniteTableBits (NCodec P)
  let LW := listBitEncoding (NWordBits P.leftFields.length)
  let RW := listBitEncoding (NWordBits P.rightFields.length)
  let M := prodBitEncoding LW RW
  let numeric := projectFirst graphNumericEncoding M
  let words := projectSecond graphNumericEncoding M
  let vertices := GraphCode.totalVertexCountProgram.comp numeric
  let factors := constant (namedGraphRawBits P) NU C.factorCount
  let width := mulUnary.comp (vertices.fanout factors)
  let context := width.fanout (GraphCode.leftCountProgram.comp numeric)
  let edgeSites := GraphCode.edgeRowsProgram.comp numeric
  let leftSites := (namedWordSitesProgram P.leftFields.length).comp ((projectFirst LW RW).comp words)
  let rightSites := (namedWordSitesProgram P.rightFields.length).comp ((projectSecond LW RW).comp words)
  let edgePackets := (retainedWordRow (edgeClient (NCodec P) block)).comp (context.fanout edgeSites)
  let leftPackets := (retainedWordRow (vertexClient C (NCodec P) false leftRows leftTable)).comp
    (context.fanout leftSites)
  let rightPackets := (retainedWordRow (vertexClient C (NCodec P) true rightRows rightTable)).comp
    (context.fanout rightSites)
  let append := appendFramedList (listBitEncoding PB)
  let packets := append.comp ((append.comp (edgePackets.fanout leftPackets)).fanout rightPackets)
  exact vertices.fanout (width.fanout ((flattenFramedList PB).comp packets))

set_option backward.isDefEq.respectTransparency false in
theorem namedPrintProgram_run (block : Fin q → Fin q → (NCodec P).K)
    (leftRows : Fin P.leftFields.length → List NumericRow)
    (leftTable : Fin P.leftFields.length → Fin q → (NCodec P).K)
    (rightRows : Fin P.rightFields.length → List NumericRow)
    (rightTable : Fin P.rightFields.length → Fin q → (NCodec P).K) (x : NamedGraphInput P) :
    (namedPrintProgram C block leftRows leftTable rightRows rightTable).run x.val =
      (x.val.1.leftVertices + x.val.1.rightVertices,
        ((x.val.1.leftVertices + x.val.1.rightVertices) * C.factorCount,
          (List.ofFn (fun e => [finiteEdgeTable (NCodec P) block (x.val.1.edges.get e).1
              (x.val.1.leftVertices + (x.val.1.edges.get e).2)]) ++
            List.ofFn (fun v : Fin x.val.1.leftVertices => (x.leftMarks v).map fun mark =>
              finiteVertexTable C (NCodec P) (leftTable mark) (leftRows mark) v.val) ++
            List.ofFn (fun v : Fin x.val.1.rightVertices => (x.rightMarks v).map fun mark =>
              finiteVertexTable C (NCodec P) (rightTable mark) (rightRows mark)
                (x.val.1.leftVertices + v.val))).flatten)) := by
  obtain ⟨⟨g, lw, rw⟩, hg, hl, hr⟩ := x
  have el := list_eq_ofFn_get_cast lw hl
  have er := list_eq_ofFn_get_cast rw hr
  have sl : (namedWordSitesProgram P.leftFields.length).run lw =
      List.ofFn (fun i : Fin g.leftVertices => (i.val, (0, lw.get (Fin.cast hl.symm i)))) :=
    (congrArg _ el).trans (namedWordSitesProgram_run _)
  have sr : (namedWordSitesProgram P.rightFields.length).run rw =
      List.ofFn (fun i : Fin g.rightVertices => (i.val, (0, rw.get (Fin.cast hr.symm i)))) :=
    (congrArg _ er).trans (namedWordSitesProgram_run _)
  have edges : (List.ofFn fun e => [finiteEdgeTable (NCodec P) block (g.edges.get e).1
      (g.leftVertices + (g.edges.get e).2)]) =
      g.edges.map (fun e => [finiteEdgeTable (NCodec P) block e.1 (g.leftVertices + e.2)]) := by
    simpa only [List.get_eq_getElem] using
      List.ofFn_getElem_eq_map g.edges
        (fun e => [finiteEdgeTable (NCodec P) block e.1 (g.leftVertices + e.2)])
  simp only [namedPrintProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, GraphCode.totalVertexCountProgram_run, GraphCode.leftCountProgram_run,
    GraphCode.edgeRowsProgram_run, constant_run, mulUnary_run, retainedWordRow_run,
    appendFramedList_run, flattenFramedList_run, sl, sr, List.map_ofFn, Function.comp_def,
    edgeClient_run, vertexClient_run, NamedGraphInput.leftMarks, NamedGraphInput.rightMarks]
  rw [edges]
  simp

private def namedShoreLabelEquiv (u v : ℕ) :
    (Fin (u + v) → Fin q) ≃ (Fin u → Fin q) × (Fin v → Fin q) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- **Exact polynomial-time evaluation from quadratic local factors, on every bipartite graph
with named sides.** If the colours of both sides are labelled by one finite abelian group `A`
(the left side by `basis`, the right side by `basis` after the permutation `rightToOriginal`),
the block is nowhere zero and is, on `A × A`, zero or a scalar times a quadratic phase on a
coset, and every weight of either side is of that form on `A`, then a polynomial-time program
computes the value at every bipartite graph with named sides and all lists of weights. -/
theorem exists_namedGraphProgram_of_easyMarks [Fintype A] (wide : 1 < C.commonModulus)
    (basis : Fin q ≃ A) (rightToOriginal : Fin q ≃ Fin q)
    (edgeLive : ∀ a b, P.block a b ≠ 0)
    (edgePhase : GroupCopyEasyMark (fun p : A × A =>
      P.field.complexEmbedding (P.block (basis.symm p.1) (rightToOriginal (basis.symm p.2)))))
    (leftPhase : ∀ k, GroupCopyEasyMark (fun a : A =>
      P.field.complexEmbedding (P.leftFields.get k (basis.symm a))))
    (rightPhase : ∀ k, GroupCopyEasyMark (fun a : A =>
      P.field.complexEmbedding (P.rightFields.get k (rightToOriginal (basis.symm a))))) :
    ∃ program : Program (NamedGraphInput P) P.field.K (namedGraphInputBits P)
        (valueBitEncoding P.field.toValueCodecPresentation),
      ∀ x, program.run x = namedGraphValue P x := by
  let App := NCodec P
  let E := P.field.complexEmbedding
  let block (a b : Fin q) : App.K := P.block a (rightToOriginal b)
  let leftTable (k : Fin P.leftFields.length) (a : Fin q) : App.K := P.leftFields.get k a
  let rightTable (k : Fin P.rightFields.length) (b : Fin q) : App.K :=
    P.rightFields.get k (rightToOriginal b)
  choose leftRows leftValid leftSupport using fun k =>
    exists_finiteVertexTableRows C App wide (leftTable k) basis E (leftPhase k)
  choose rightRows rightValid rightSupport using fun k =>
    exists_finiteVertexTableRows C App wide (rightTable k) basis E (rightPhase k)
  let g (x : NamedGraphInput P) := x.val.1
  let h (x : NamedGraphInput P) := x.property.1
  let u (x : NamedGraphInput P) (i : Fin (g x).edges.length) :
      Fin ((g x).leftVertices + (g x).rightVertices) :=
    Fin.castAdd _ (⟨((g x).edges.get i).1, (h x i).1⟩ : Fin (g x).leftVertices)
  let v (x : NamedGraphInput P) (i : Fin (g x).edges.length) :
      Fin ((g x).leftVertices + (g x).rightVertices) :=
    Fin.natAdd _ (⟨((g x).edges.get i).2, (h x i).2⟩ : Fin (g x).rightVertices)
  let edge (x : NamedGraphInput P) (i : Fin (g x).edges.length) :=
    finiteEdgeTable App block (u x i).val (v x i).val
  let leftList (x : NamedGraphInput P) (i : Fin (g x).leftVertices) :=
    (x.leftMarks i).map fun mark =>
      finiteVertexTable C App (leftTable mark) (leftRows mark) (Fin.castAdd (g x).rightVertices i).val
  let rightList (x : NamedGraphInput P) (i : Fin (g x).rightVertices) :=
    (x.rightMarks i).map fun mark =>
      finiteVertexTable C App (rightTable mark) (rightRows mark) (Fin.natAdd (g x).leftVertices i).val
  let network (x : NamedGraphInput P) : FixedProductFiniteTableWord App :=
    ((g x).leftVertices + (g x).rightVertices,
      (((g x).leftVertices + (g x).rightVertices) * C.factorCount,
        (List.ofFn (fun i => [edge x i]) ++ List.ofFn (leftList x) ++ List.ofFn (rightList x)).flatten))
  let print := ((namedPrintProgram C block leftRows leftTable rightRows rightTable).restrictInput
    (predicate := NamedGraphRaw.Ok P)).transport network
    (fun x => by rw [Program.restrictInput_run, namedPrintProgram_run]; rfl)
  have edgeRead (x : NamedGraphInput P) (a : Fin (network x).1 → Fin q) (i : Fin (g x).edges.length) :
      fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val) (edge x i) =
        P.block (a (u x i)) (rightToOriginal (a (v x i))) :=
    finiteEdgeTable_read App block a (u x i) (v x i)
  have leftRead (x : NamedGraphInput P) (a : Fin (network x).1 → Fin q) (i : Fin (g x).leftVertices)
      (mark : Fin P.leftFields.length) :
      fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val)
        (finiteVertexTable C App (leftTable mark) (leftRows mark) (Fin.castAdd (g x).rightVertices i).val) =
        P.leftFields.get mark (a (Fin.castAdd _ i)) :=
    finiteVertexTable_read C App _ _ a (Fin.castAdd _ i)
  have rightRead (x : NamedGraphInput P) (a : Fin (network x).1 → Fin q) (i : Fin (g x).rightVertices)
      (mark : Fin P.rightFields.length) :
      fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val)
        (finiteVertexTable C App (rightTable mark) (rightRows mark) (Fin.natAdd (g x).leftVertices i).val) =
        P.rightFields.get mark (rightToOriginal (a (Fin.natAdd _ i))) :=
    finiteVertexTable_read C App _ _ a (Fin.natAdd _ i)
  have sites (x : NamedGraphInput P) (p : FixedProductFiniteTablePacket App)
      (present : p ∈ (network x).2.2) :
      (∃ i, p = edge x i) ∨
        (∃ (i : Fin (g x).leftVertices) (mark : Fin P.leftFields.length),
          p = finiteVertexTable C App (leftTable mark) (leftRows mark)
          (Fin.castAdd (g x).rightVertices i).val) ∨
        ∃ (i : Fin (g x).rightVertices) (mark : Fin P.rightFields.length),
          p = finiteVertexTable C App (rightTable mark) (rightRows mark)
          (Fin.natAdd (g x).leftVertices i).val := by
    change p ∈ (List.ofFn (fun i => [edge x i]) ++ List.ofFn (leftList x) ++
      List.ofFn (rightList x)).flatten at present
    obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp present
    simp only [List.mem_append, List.mem_ofFn] at hl
    rcases hl with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Or.inl ⟨i, List.mem_singleton.mp hpl⟩
    · obtain ⟨mark, -, rfl⟩ := List.mem_map.mp hpl
      exact Or.inr (Or.inl ⟨i, mark, rfl⟩)
    · obtain ⟨mark, -, rfl⟩ := List.mem_map.mp hpl
      exact Or.inr (Or.inr ⟨i, mark, rfl⟩)
  have supports (x : NamedGraphInput P) (a : Fin (network x).1 → Fin q)
      (p : FixedProductFiniteTablePacket App) (present : p ∈ (network x).2.2) :
      SystemSolution C.commonModulus ((network x).2.1, p.1)
        (C.encodeLabelWord basis (List.ofFn fun i => (a i).val)) ↔
        fixedProductFiniteTableRead App (List.ofFn fun i => (a i).val) p ≠ 0 := by
    rcases sites x p present with ⟨i, rfl⟩ | ⟨i, mark, rfl⟩ | ⟨i, mark, rfl⟩
    · rw [edgeRead]
      exact iff_of_true (C.physical_emptySystemSolution basis a rfl) (edgeLive _ _)
    · rw [leftRead]
      exact finiteVertexTable_support C App _ _ basis a (Fin.castAdd _ i) (leftValid mark)
        (leftSupport mark)
    · rw [rightRead]
      exact finiteVertexTable_support C App _ _ basis a (Fin.natAdd _ i) (rightValid mark)
        (rightSupport mark)
  have easy (x : NamedGraphInput P) (p : FixedProductFiniteTablePacket App)
      (present : p ∈ (network x).2.2) :
      GroupCopyEasyMark (fun a : Fin (network x).1 → A =>
        E (fixedProductFiniteTableRead App (List.ofFn fun i => (basis.symm (a i)).val) p)) := by
    rcases sites x p present with ⟨i, rfl⟩ | ⟨i, mark, rfl⟩ | ⟨i, mark, rfl⟩
    · simp only [edgeRead]
      exact groupCopyEasyMark_compAddHom edgePhase
        ((Pi.evalAddMonoidHom (fun _ : Fin (network x).1 => A) (u x i)).prod
          (Pi.evalAddMonoidHom (fun _ : Fin (network x).1 => A) (v x i)))
    · simp only [leftRead]
      exact groupCopyEasyMark_compAddHom (leftPhase mark)
        (Pi.evalAddMonoidHom (fun _ : Fin (network x).1 => A) (Fin.castAdd _ i))
    · simp only [rightRead]
      exact groupCopyEasyMark_compAddHom (rightPhase mark)
        (Pi.evalAddMonoidHom (fun _ : Fin (network x).1 => A) (Fin.natAdd _ i))
  obtain ⟨program, calculated⟩ := C.exists_fixedProductFiniteTableEvaluator App basis
    (namedGraphInputBits P) print (fun _ => rfl) supports easy
  let write := Program.ofPolytime App.bitEncoding (valueBitEncoding App) id
    (coordinates_to_bitized_value_polytime App)
  refine ⟨write.comp program, fun x => ?_⟩
  change program.run x = _
  rw [calculated x]
  rw [show namedGraphValue P x =
      ∑ pair : (Fin (g x).leftVertices → Fin q) × (Fin (g x).rightVertices → Fin q),
        (∏ i, P.block (pair.1 ⟨((g x).edges.get i).1, (h x i).1⟩)
          (pair.2 ⟨((g x).edges.get i).2, (h x i).2⟩)) *
        (∏ i, ((x.leftMarks i).map (fun label => P.leftFields.get label (pair.1 i))).prod) *
        (∏ i, ((x.rightMarks i).map (fun label => P.rightFields.get label (pair.2 i))).prod) by
    rw [Fintype.sum_prod_type]
    rfl]
  let reindex := (namedShoreLabelEquiv (g x).leftVertices (g x).rightVertices (q := q)).trans
    ((Equiv.refl _).prodCongr (Equiv.piCongrRight (fun _ => rightToOriginal)))
  apply Fintype.sum_equiv reindex
  intro a
  change (((List.ofFn (fun i => [edge x i]) ++ List.ofFn (leftList x) ++
    List.ofFn (rightList x)).flatten).map
      (fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val))).prod = _
  have leftLabel (i : Fin (g x).leftVertices) : (reindex a).1 i = a (Fin.castAdd _ i) := rfl
  have rightLabel (i : Fin (g x).rightVertices) :
      (reindex a).2 i = rightToOriginal (a (Fin.natAdd _ i)) := rfl
  simp only [List.map_flatten, List.prod_flatten, List.map_append, List.prod_append, List.map_ofFn,
    List.prod_ofFn, Function.comp_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i _
      rw [leftLabel, rightLabel]
      exact edgeRead x a i
    · apply Finset.prod_congr rfl
      intro i _
      rw [leftLabel]
      congr 1
      simp only [leftList, List.map_map, Function.comp_def]
      exact List.map_congr_left fun mark _ => leftRead x a i mark
  · apply Finset.prod_congr rfl
    intro i _
    rw [rightLabel]
    congr 1
    simp only [rightList, List.map_map, Function.comp_def]
    exact List.map_congr_left fun mark _ => rightRead x a i mark

private def namedAdditiveChart (H : Type) : H ≃ Additive H :=
  ⟨Additive.ofMul, Additive.toMul, fun _ => rfl, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The value of a weighted Hadamard matrix of quadratic type is computable in polynomial
time.** Let the matrix of `W' = (P, R)` be the character table of a finite abelian group `Γ` and
let every weight be of the form (Q), on `Γ` on the rows and on the group of characters on the
columns. Then a polynomial-time program computes the value of `W'` at every bipartite graph
with named sides, planar or not, and all lists of weights at its vertices. -/
theorem exists_namedGraphProgram_of_quadraticType {Γ : Type} [CommGroup Γ]
    [Fintype Γ] (row : Fin q ≃ Γ) (col : Fin q ≃ (Γ →* ℂˣ))
    (entry : ∀ a b, P.field.complexEmbedding (P.block a b) = (col b (row a) : ℂ))
    (left : ∀ k, IsQuadraticMark (fun α : Additive Γ =>
      P.field.complexEmbedding (P.leftFields.get k (row.symm α.toMul))))
    (right : ∀ k, IsQuadraticMark (fun χ : Additive (Γ →* ℂˣ) =>
      P.field.complexEmbedding (P.rightFields.get k (col.symm χ.toMul)))) :
    ∃ program : Program (NamedGraphInput P) P.field.K (namedGraphInputBits P)
        (valueBitEncoding P.field.toValueCodecPresentation),
      ∀ x, program.run x = namedGraphValue P x := by
  let Dual := Γ →* ℂˣ
  let : Fintype (Additive Γ) := Fintype.ofEquiv Γ (namedAdditiveChart Γ)
  let E := P.field.complexEmbedding
  let L := row.trans (namedAdditiveChart Γ)
  obtain ⟨dual⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Γ ℂ
  let changeShore : Additive Γ ≃+ Additive Dual :=
    ⟨(namedAdditiveChart Γ).symm.trans (dual.symm.toEquiv.trans (namedAdditiveChart Dual)), dual.symm.map_mul⟩
  let rightToOriginal : Fin q ≃ Fin q :=
    L.trans (changeShore.toEquiv.trans ((namedAdditiveChart Dual).symm.trans col.symm))
  have rightRead (a : Additive Γ) :
      rightToOriginal (L.symm a) = col.symm (changeShore a).toMul := by
    simp only [rightToOriginal, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have cardPos : 0 < Fintype.card Γ := Fintype.card_pos
  have annihilator (a : Additive Γ) : (3 * Fintype.card Γ) • a = 0 := by
    change a.toMul ^ (3 * Fintype.card Γ) = 1
    rw [Nat.mul_comm, pow_mul, pow_card_eq_one, one_pow]
  obtain ⟨C, modulus⟩ :=
    FixedAffineProductPresentation.exists_of_annihilator (3 * Fintype.card Γ) (by omega) annihilator
  have wide : 1 < C.commonModulus := by rw [modulus]; omega
  have unitNorm (χ : Dual) (α : Γ) : ‖(χ α : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card Γ)
    · rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
    · omega
  have edgeLive (a b : Fin q) : P.block a b ≠ 0 := by
    intro absent
    have h := unitNorm (col b) (row a)
    rw [← entry, absent, map_zero, norm_zero] at h
    exact zero_ne_one h
  let pair (a b : Additive Γ) := ((changeShore b).toMul a.toMul : ℂ)
  have pairRead (a b : Additive Γ) :
      E (P.block (L.symm a) (rightToOriginal (L.symm b))) = pair a b := by
    rw [entry, rightRead, col.apply_symm_apply]
    have back : row (L.symm a) = a.toMul := by simp [L, namedAdditiveChart]
    rw [back]
  have edgePhase : GroupCopyEasyMark
      (fun p : Additive Γ × Additive Γ => E (P.block (L.symm p.1) (rightToOriginal (L.symm p.2)))) := by
    simp only [pairRead]
    apply groupCopyEasyMark_of_pairing
    · intro a b x
      exact congrArg Units.val (map_mul (changeShore x).toMul a.toMul b.toMul)
    · intro a b x
      have equal := congrArg (fun z : Additive Dual => (z.toMul a.toMul : ℂ))
        (map_add changeShore b x)
      exact equal
    · intro a b
      exact unitNorm _ _
  have leftPhase (k : Fin P.leftFields.length) :
      GroupCopyEasyMark (fun a : Additive Γ => E (P.leftFields.get k (L.symm a))) :=
    (isQuadraticMark_iff _).mp (left k)
  have rightPhase (k : Fin P.rightFields.length) :
      GroupCopyEasyMark (fun a : Additive Γ => E (P.rightFields.get k (rightToOriginal (L.symm a)))) := by
    let mark : Additive Dual → ℂ := fun χ => E (P.rightFields.get k (col.symm χ.toMul))
    have hm : GroupCopyEasyMark mark := (isQuadraticMark_iff _).mp (right k)
    have pulled := groupCopyEasyMark_compAddHom hm changeShore.toAddMonoidHom
    have same : (fun a : Additive Γ => E (P.rightFields.get k (rightToOriginal (L.symm a)))) =
        fun b => mark (changeShore.toAddMonoidHom b) := by
      funext a
      rw [rightRead]
      rfl
    rw [same]
    exact pulled
  exact exists_namedGraphProgram_of_easyMarks C wide L rightToOriginal edgeLive edgePhase leftPhase
    rightPhase

/-- **Lemma 11.4 (the Gauss sum is computable).** Let `W'` be a weighted Hadamard matrix of
quadratic type on a group `Γ` of odd order whose weights take their values in a number field.
Then the value of `W'` is computable in polynomial time for every bipartite graph with named sides,
planar or not, and all lists of weights at its vertices. -/
theorem namedGraphValue_polytime_of_quadraticType_odd {Γ : Type}
    [CommGroup Γ] [Fintype Γ] (_oddOrder : Odd (Fintype.card Γ)) (row : Fin q ≃ Γ)
    (col : Fin q ≃ (Γ →* ℂˣ))
    (entry : ∀ a b, P.field.complexEmbedding (P.block a b) = (col b (row a) : ℂ))
    (left : ∀ k, IsQuadraticMark (fun α : Additive Γ =>
      P.field.complexEmbedding (P.leftFields.get k (row.symm α.toMul))))
    (right : ∀ k, IsQuadraticMark (fun χ : Additive (Γ →* ℂˣ) =>
      P.field.complexEmbedding (P.rightFields.get k (col.symm χ.toMul)))) :
    PolytimeComputable (namedGraphInputBits P) (valueBitEncoding P.field.toValueCodecPresentation)
      (namedGraphValue P) := by
  obtain ⟨program, exact⟩ := exists_namedGraphProgram_of_quadraticType row col entry left right
  have same : program.run = namedGraphValue P := funext exact
  exact same ▸ program.polytime

end QuadraticTypeEvaluation

end SymPlGH.TwoSorted
