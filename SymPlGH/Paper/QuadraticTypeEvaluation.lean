module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryFiniteMarkEvaluator

/-!
# Exact evaluation of a weighted matrix whose local factors are quadratic marks

A weighted matrix in the two-sorted form is a presentation `P` (a square block over an exact
number field and two finite lists of weights, one on each side) with a residue palette `R` (the
degree class of each weight). An instance is a residue input: a plane bipartite graph with a
list of weights at each vertex whose degree classes add up to the degree. Its value
`residueValue R` sums, over the colourings, one block entry per edge and one weight value per
entry of each list.

`exists_residueProgram_of_easyMarks`: if the colours of both sides are labelled by one finite
abelian group `A` (the right side through a fixed permutation `rightToOriginal`), the block is
nowhere zero and, read on `A × A`, zero or a scalar times a quadratic phase on a coset, and every
weight, read on `A`, is of the same form, then the value of an instance is computed by a
polynomial-time program.

The program prints one local table for each edge and one for each entry of each list, each
with the affine equations of its support, and sums the product of the tables over the
colourings by the fixed-product quadratic evaluator (`exists_fixedProductFiniteTableEvaluator`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.QuadraticTypeEvaluation

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Medial FiniteNetworkCyclicSmith
open SymPlGH.TwoSorted.TwoPrimaryMarkLift
open scoped Classical BigOperators

abbrev PaperQuadraticTypeEvaluation.N := natBitEncoding
open PaperQuadraticTypeEvaluation
abbrev PaperQuadraticTypeEvaluation.U := unaryNatBitEncoding
abbrev PaperQuadraticTypeEvaluation.Context := prodBitEncoding U U
abbrev PaperQuadraticTypeEvaluation.WordBits (labels : ℕ) := listBitEncoding (finBitEncoding labels)
abbrev PaperQuadraticTypeEvaluation.SiteBits (labels : ℕ) := prodBitEncoding N (prodBitEncoding U (WordBits labels))
abbrev PaperQuadraticTypeEvaluation.Rows := fixedProductFiniteTableRowsBits

variable {A : Type} [AddCommGroup A] (C : FixedAffineProductPresentation A)
  {d : ℕ} (Q : SymPlGH.Statement.Presentation d)

abbrev TableBits_quadraticTypeEvaluation := listBitEncoding (listBitEncoding Q.bitEncoding)
private abbrev PacketBits := fixedProductFiniteTableBits Q

/-- The local table of one entry of a list at a vertex, with its support equations placed at
that vertex's factor block. -/
def markPacketProgram {labels : ℕ} (right : Bool) (rows : Fin labels → List NumericRow)
    (table : Fin labels → Fin d → Q.K) :
    Program (((ℕ × ℕ) × ℕ) × Fin labels) (FixedProductFiniteTablePacket Q)
      (prodBitEncoding (prodBitEncoding Context N) (finBitEncoding labels))
      (fixedProductFiniteTableBits Q) := by
  let site := projectFirst (prodBitEncoding Context N) (finBitEncoding labels)
  let mark := projectSecond (prodBitEncoding Context N) (finBitEncoding labels)
  let context := (projectFirst Context N).comp site
  let vertex := (projectSecond Context N).comp site
  let leftCount := (projectSecond U U).comp context
  let index := if right then add.comp ((unaryToBinary.comp leftCount).fanout vertex) else vertex
  let support := (fixedProductScopeRowsProgram.comp
    (((fixedProductGraphVertexScopeProgram C).comp index).fanout
      ((ofFiniteDomain (finBitEncoding labels) Rows rows).comp mark)))
  let data := (ofFiniteDomain (finBitEncoding labels) (TableBits_quadraticTypeEvaluation Q)
    (fun c => List.ofFn fun a : Fin d => List.ofFn fun _ : Fin d => table c a)).comp mark
  exact support.fanout ((index.fanout index).fanout data)

theorem markPacketProgram_run {labels : ℕ} (right : Bool) (rows : Fin labels → List NumericRow)
    (table : Fin labels → Fin d → Q.K) (width leftCount vertex : ℕ) (mark : Fin labels) :
    (markPacketProgram C Q right rows table).run (((width, leftCount), vertex), mark) =
      finiteVertexTable C Q (table mark) (rows mark)
        (if right then leftCount + vertex else vertex) := by
  cases right <;> simp [markPacketProgram, finiteVertexTable]

/-- The tables of all entries of the list at one vertex. -/
def vertexClient {labels : ℕ} (right : Bool) (rows : Fin labels → List NumericRow)
    (table : Fin labels → Fin d → Q.K) :
    Program ((ℕ × ℕ) × (ℕ × (ℕ × List (Fin labels)))) (List (FixedProductFiniteTablePacket Q))
      (prodBitEncoding Context (SiteBits labels)) (listBitEncoding (fixedProductFiniteTableBits Q)) := by
  let context := projectFirst Context (SiteBits labels)
  let site := projectSecond Context (SiteBits labels)
  let vertex := (projectFirst N (prodBitEncoding U (WordBits labels))).comp site
  let word := (projectSecond U (WordBits labels)).comp
    ((projectSecond N (prodBitEncoding U (WordBits labels))).comp site)
  exact (retainedWordRow (markPacketProgram C Q right rows table)).comp
    ((context.fanout vertex).fanout word)

theorem vertexClient_run {labels : ℕ} (right : Bool) (rows : Fin labels → List NumericRow)
    (table : Fin labels → Fin d → Q.K) (width leftCount vertex degree : ℕ)
    (word : List (Fin labels)) :
    (vertexClient C Q right rows table).run ((width, leftCount), (vertex, (degree, word))) =
      word.map fun mark => finiteVertexTable C Q (table mark) (rows mark)
        (if right then leftCount + vertex else vertex) := by
  simp only [vertexClient, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, retainedWordRow_run]
  simp [markPacketProgram_run]

/-- The table of one edge, as a list of one packet. -/
def edgeClient (block : Fin d → Fin d → Q.K) :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) (List (FixedProductFiniteTablePacket Q))
      (prodBitEncoding Context (prodBitEncoding N N))
      (listBitEncoding (fixedProductFiniteTableBits Q)) :=
  (singletonFramedList (fixedProductFiniteTableBits Q)).comp (finiteEdgeTableProgram Q block)

theorem edgeClient_run (block : Fin d → Fin d → Q.K) (width leftCount : ℕ) (ends : ℕ × ℕ) :
    (edgeClient Q block).run ((width, leftCount), ends) =
      [finiteEdgeTable Q block ends.1 (leftCount + ends.2)] := by
  simp [edgeClient, finiteEdgeTableProgram_run]

section Network

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

abbrev PaperQuadraticTypeEvaluation.Codec (P : Presentation q q) := P.field.cyclicNetworkCodecPresentation q

/-- The site clients of a weighted matrix: one edge table per edge and one table per entry of
each list. -/
def siteClients (block : Fin q → Fin q → (Codec P).K)
    (leftRows : Fin P.leftFields.length → List NumericRow)
    (leftTable : Fin P.leftFields.length → Fin q → (Codec P).K)
    (rightRows : Fin P.rightFields.length → List NumericRow)
    (rightTable : Fin P.rightFields.length → Fin q → (Codec P).K) :
    TwoSortedSiteClients (P := P) (listBitEncoding (fixedProductFiniteTableBits (Codec P))) :=
  ⟨edgeClient (Codec P) block, vertexClient C (Codec P) false leftRows leftTable,
    vertexClient C (Codec P) true rightRows rightTable⟩

/-- Print the network of local tables of an instance. -/
def printProgram (block : Fin q → Fin q → (Codec P).K)
    (leftRows : Fin P.leftFields.length → List NumericRow)
    (leftTable : Fin P.leftFields.length → Fin q → (Codec P).K)
    (rightRows : Fin P.rightFields.length → List NumericRow)
    (rightTable : Fin P.rightFields.length → Fin q → (Codec P).K) :
    Program (ResidueInput R) (FixedProductFiniteTableWord (Codec P)) (residueInputBits R)
      (fixedProductFiniteTableWordBits (Codec P)) := by
  let PB := fixedProductFiniteTableBits (Codec P)
  let net := (siteClients C block leftRows leftTable rightRows rightTable).networkProgram C (R := R)
  let first := (projectFirst U (prodBitEncoding U (listBitEncoding (listBitEncoding PB)))).comp net
  let rest := (projectSecond U (prodBitEncoding U (listBitEncoding (listBitEncoding PB)))).comp net
  let width := (projectFirst U (listBitEncoding (listBitEncoding PB))).comp rest
  let lists := (projectSecond U (listBitEncoding (listBitEncoding PB))).comp rest
  exact first.fanout (width.fanout ((flattenFramedList PB).comp lists))

theorem printProgram_run (block : Fin q → Fin q → (Codec P).K)
    (leftRows : Fin P.leftFields.length → List NumericRow)
    (leftTable : Fin P.leftFields.length → Fin q → (Codec P).K)
    (rightRows : Fin P.rightFields.length → List NumericRow)
    (rightTable : Fin P.rightFields.length → Fin q → (Codec P).K) (x : ResidueInput R) :
    (printProgram C R block leftRows leftTable rightRows rightTable).run x =
      (x.val.graph.val.leftVertices + x.val.graph.val.rightVertices,
        ((x.val.graph.val.leftVertices + x.val.graph.val.rightVertices) * C.factorCount,
          (List.ofFn (fun e => [finiteEdgeTable (Codec P) block (x.val.graph.val.edges.get e).1
              (x.val.graph.val.leftVertices + (x.val.graph.val.edges.get e).2)]) ++
            List.ofFn (fun v : Fin x.val.graph.val.leftVertices => (x.val.leftMarks v).map fun mark =>
              finiteVertexTable C (Codec P) (leftTable mark) (leftRows mark) v.val) ++
            List.ofFn (fun v : Fin x.val.graph.val.rightVertices => (x.val.rightMarks v).map fun mark =>
              finiteVertexTable C (Codec P) (rightTable mark) (rightRows mark)
                (x.val.graph.val.leftVertices + v.val))).flatten)) := by
  simp only [printProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, flattenFramedList_run, TwoSortedSiteClients.networkProgram_run]
  simp [siteClients, edgeClient_run, vertexClient_run, TwoSortedSiteClients.context]

private def shoreLabelEquiv (u v : ℕ) :
    (Fin (u + v) → Fin q) ≃ (Fin u → Fin q) × (Fin v → Fin q) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- **Exact polynomial-time evaluation from quadratic local factors.** If the colours of both
sides are labelled by one finite abelian group `A` (the left side by `basis`, the right side by
`basis` after the permutation `rightToOriginal`), the block is nowhere zero and is, on `A × A`,
zero or a scalar times a quadratic phase on a coset, and every weight of either side is of that
form on `A`, then a polynomial-time program computes the value of every instance. -/
theorem exists_residueProgram_of_easyMarks [Fintype A] (wide : 1 < C.commonModulus)
    (basis : Fin q ≃ A) (rightToOriginal : Fin q ≃ Fin q)
    (edgeLive : ∀ a b, P.block a b ≠ 0)
    (edgePhase : GroupCopyEasyMark (fun p : A × A =>
      P.field.complexEmbedding (P.block (basis.symm p.1) (rightToOriginal (basis.symm p.2)))))
    (leftPhase : ∀ k, GroupCopyEasyMark (fun a : A =>
      P.field.complexEmbedding (P.leftFields.get k (basis.symm a))))
    (rightPhase : ∀ k, GroupCopyEasyMark (fun a : A =>
      P.field.complexEmbedding (P.rightFields.get k (rightToOriginal (basis.symm a))))) :
    ∃ program : Program (ResidueInput R) P.field.K (residueInputBits R)
        (valueBitEncoding P.field.toValueCodecPresentation),
      ∀ x, program.run x = residueValue R x := by
  let App := Codec P
  let E := P.field.complexEmbedding
  let block (a b : Fin q) : App.K := P.block a (rightToOriginal b)
  let leftTable (k : Fin P.leftFields.length) (a : Fin q) : App.K := P.leftFields.get k a
  let rightTable (k : Fin P.rightFields.length) (b : Fin q) : App.K :=
    P.rightFields.get k (rightToOriginal b)
  choose leftRows leftValid leftSupport using fun k =>
    exists_finiteVertexTableRows C App wide (leftTable k) basis E (leftPhase k)
  choose rightRows rightValid rightSupport using fun k =>
    exists_finiteVertexTableRows C App wide (rightTable k) basis E (rightPhase k)
  let g (x : ResidueInput R) := x.val.graph.val
  let h (x : ResidueInput R) := Classical.choose x.val.graph.property
  let u (x : ResidueInput R) (i : Fin (g x).edges.length) :
      Fin ((g x).leftVertices + (g x).rightVertices) :=
    Fin.castAdd _ (⟨((g x).edges.get i).1, (h x i).1⟩ : Fin (g x).leftVertices)
  let v (x : ResidueInput R) (i : Fin (g x).edges.length) :
      Fin ((g x).leftVertices + (g x).rightVertices) :=
    Fin.natAdd _ (⟨((g x).edges.get i).2, (h x i).2⟩ : Fin (g x).rightVertices)
  let edge (x : ResidueInput R) (i : Fin (g x).edges.length) := finiteEdgeTable App block (u x i).val (v x i).val
  let leftList (x : ResidueInput R) (i : Fin (g x).leftVertices) :=
    (x.val.leftMarks i).map fun mark =>
      finiteVertexTable C App (leftTable mark) (leftRows mark) (Fin.castAdd (g x).rightVertices i).val
  let rightList (x : ResidueInput R) (i : Fin (g x).rightVertices) :=
    (x.val.rightMarks i).map fun mark =>
      finiteVertexTable C App (rightTable mark) (rightRows mark) (Fin.natAdd (g x).leftVertices i).val
  let network (x : ResidueInput R) : FixedProductFiniteTableWord App :=
    ((g x).leftVertices + (g x).rightVertices,
      (((g x).leftVertices + (g x).rightVertices) * C.factorCount,
        (List.ofFn (fun i => [edge x i]) ++ List.ofFn (leftList x) ++ List.ofFn (rightList x)).flatten))
  let print := (printProgram C R block leftRows leftTable rightRows rightTable).transport network
    (fun x => by rw [printProgram_run]; rfl)
  have edgeRead (x : ResidueInput R) (a : Fin (network x).1 → Fin q) (i : Fin (g x).edges.length) :
      fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val) (edge x i) =
        P.block (a (u x i)) (rightToOriginal (a (v x i))) :=
    finiteEdgeTable_read App block a (u x i) (v x i)
  have leftRead (x : ResidueInput R) (a : Fin (network x).1 → Fin q) (i : Fin (g x).leftVertices)
      (mark : Fin P.leftFields.length) :
      fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val)
        (finiteVertexTable C App (leftTable mark) (leftRows mark) (Fin.castAdd (g x).rightVertices i).val) =
        P.leftFields.get mark (a (Fin.castAdd _ i)) :=
    finiteVertexTable_read C App _ _ a (Fin.castAdd _ i)
  have rightRead (x : ResidueInput R) (a : Fin (network x).1 → Fin q) (i : Fin (g x).rightVertices)
      (mark : Fin P.rightFields.length) :
      fixedProductFiniteTableRead App (List.ofFn fun j => (a j).val)
        (finiteVertexTable C App (rightTable mark) (rightRows mark) (Fin.natAdd (g x).leftVertices i).val) =
        P.rightFields.get mark (rightToOriginal (a (Fin.natAdd _ i))) :=
    finiteVertexTable_read C App _ _ a (Fin.natAdd _ i)
  have sites (x : ResidueInput R) (p : FixedProductFiniteTablePacket App) (present : p ∈ (network x).2.2) :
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
  have supports (x : ResidueInput R) (a : Fin (network x).1 → Fin q)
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
  have easy (x : ResidueInput R) (p : FixedProductFiniteTablePacket App) (present : p ∈ (network x).2.2) :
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
    (residueInputBits R) print (fun _ => rfl) supports easy
  let write := Program.ofPolytime App.bitEncoding (valueBitEncoding App) id
    (coordinates_to_bitized_value_polytime App)
  refine ⟨write.comp program, fun x => ?_⟩
  change program.run x = _
  rw [calculated x]
  rw [show residueValue R x =
      ∑ pair : (Fin (g x).leftVertices → Fin q) × (Fin (g x).rightVertices → Fin q),
        (∏ i, P.block (pair.1 ⟨((g x).edges.get i).1, (h x i).1⟩)
          (pair.2 ⟨((g x).edges.get i).2, (h x i).2⟩)) *
        (∏ i, ((x.val.leftMarks i).map (fun label => P.leftFields.get label (pair.1 i))).prod) *
        (∏ i, ((x.val.rightMarks i).map (fun label => P.rightFields.get label (pair.2 i))).prod) by
    rw [Fintype.sum_prod_type]
    rfl]
  let reindex := (shoreLabelEquiv (g x).leftVertices (g x).rightVertices (q := q)).trans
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
    mul_one, List.map_map]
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

end Network

end SymPlGH.TwoSorted.QuadraticTypeEvaluation
