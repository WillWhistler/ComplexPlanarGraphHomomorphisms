module

public import SymPlGH.Problem.Native.NativeColumnBareQuery
public import SymPlGH.Problem.ParallelWordProgram
public import SymPlGH.Problem.SplitNeutralJoin
public import SymPlGH.Problem.SplitInsertionParityProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedWeightedOrdinaryValue
public import SymPlGH.Problem.TwoSorted.TwoSortedPendant
public import SymPlGH.Statement.PlaneGraphConnectivityTransport
public import SymPlGH.Problem.Public.PublicMixedIncidence

/-!
# Row-first words for bare two-sorted inputs

The ordinary writer numbers the row shore before the column shore.
The forward sparse block enforces both colours at every incident
vertex. The neutral join gives the required coverage on every plane
input, including the empty graph and isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.GraphComponentCode (support)
open SymPlGH.Algorithm.Pfaffian (EndpointStep)
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

/-- The row-first mixed code of a plane input. -/
def forwardCode (input : PlaneInput) : MixedCode :=
  input.toOrdinaryInput.val.toPlanarHomMixedCode

/-- The forward code of a plane input is planar and valid. -/
theorem forwardCode_plane (input : PlaneInput) : (forwardCode input).PlanarValid 1 0 :=
  input.toOrdinaryInput.to_planar_hom_mixed_planar_valid

/-- The source edges retain their row-to-column order and the same
list positions after the ordinary and mixed encodings. -/
def forwardCodeIncidence (input : PlaneInput) :
    MultiGraph.IncidenceEquiv
      (toPlanarHomGraph (input.val.toGraph (Classical.choose input.property)))
      ((forwardCode input).toMultiGraph (forwardCode_plane input).1) where
  vertex := finSumFinEquiv
  edge := input.val.edgeEquiv.trans
    (input.toOrdinaryInput.val.publicMixedIncidenceEquiv
      (Classical.choose input.toOrdinaryInput.property)).edge
  src_eq e := by
    let encode := input.toOrdinaryInput.val.publicMixedIncidenceEquiv
      (Classical.choose input.toOrdinaryInput.property)
    exact (encode.src_eq (input.val.edgeEquiv e)).trans
      (input.val.toOrdinaryCode_src (Classical.choose input.property) e)
  dst_eq e := by
    let encode := input.toOrdinaryInput.val.publicMixedIncidenceEquiv
      (Classical.choose input.toOrdinaryInput.property)
    exact (encode.dst_eq (input.val.edgeEquiv e)).trans
      (input.val.toOrdinaryCode_dst (Classical.choose input.property) e)

/-- The numeric forward word retains the left-to-right edge order and label zero. -/
theorem forwardCode_reads (input : PlaneInput) :
    ∀ edge ∈ (forwardCode input).edges, edge.1 < input.val.leftVertices ∧
      input.val.leftVertices ≤ edge.2.1 ∧ edge.2.2 = 0 := by
  intro edge mem
  change edge ∈ (input.val.toOrdinaryCode.edges.map (fun p => (p.1, p.2, 0))) at mem
  obtain ⟨pair, present, rfl⟩ := List.mem_map.mp mem
  obtain ⟨old, prior, rfl⟩ := List.mem_map.mp present
  exact ⟨(input.val.valid_iff_mem.mp (Classical.choose input.property) old prior).1,
    Nat.le_add_right _ _, rfl⟩

/-- The row-first sorted word is written by the public graph
and mixed occurrence parsers. -/
def forwardCodeProgram :
    Program PlaneInput MixedCode publicInputBits encoding.toFinEncoding := by
  have write : FP (BitEncoding.ofLocal publicInputBits) encoding forwardCode := by
    have first := PlaneInput.toOrdinaryBitized_polytime
    change FP (BitEncoding.ofLocal publicInputBits) SymPlGH.GHStatement.publicInputBits
      PlaneInput.toOrdinaryInput at first
    exact first.comp SymPlGH.GHStatement.publicMixedCode_fp
  exact write.toLocalProgram encoding.toFinEncoding (fun _ => rfl)

/-- Running `forwardCodeProgram` on `input` returns `forwardCode input`. -/
@[simp] theorem forwardCodeProgram_run (input : PlaneInput) :
    forwardCodeProgram.run input = forwardCode input := rfl

/-- At a graph where every vertex touches an edge, the row-first
forward evaluator equals the bare sorted block evaluator. -/
theorem forwardCode_value_eq_bareValue
    {q r : ℕ} {permitted : Bool → ℕ → Prop} (P : Presentation q r)
    (input : PlaneInput) (word : ColumnWord permitted (forwardCode input)) :
    totalEvaluation (fun _ : Fin 1 => forwardShoreTable P.block) Fin.elim0 (fun _ => 1)
        (forwardCode input) = bareValue P input := by
  classical
  let g := forwardCode input
  let valid := (forwardCode_plane input).1
  let G := g.toMultiGraph valid
  let i := forwardCodeIncidence input
  let good := Classical.choose input.property
  let row (e : Fin input.val.edges.length) : Fin input.val.leftVertices :=
    ⟨(input.val.edges.get e).1, (good e).1⟩
  let col (e : Fin input.val.edges.length) : Fin input.val.rightVertices :=
    ⟨(input.val.edges.get e).2, (good e).2⟩
  have source (e : Fin input.val.edges.length) :
      G.src (i.edge e) = i.vertex (.inl (row e)) := i.src_eq e
  have target (e : Fin input.val.edges.length) :
      G.dst (i.edge e) = i.vertex (.inr (col e)) := i.dst_eq e
  have incident (v : Fin g.vertices) :
      ∃ e : Fin g.edges.length, G.src e = v ∨ G.dst e = v := by
    obtain ⟨edge, mem, _, found⟩ := word.covered v.val v.isLt
    obtain ⟨e, rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨e, found.imp Fin.ext Fin.ext⟩
  have rowSurj : Function.Surjective row := by
    intro v
    obtain ⟨e, src | dst⟩ := incident (i.vertex (.inl v))
    · let k := i.edge.symm e
      have reads := source k
      rw [i.edge.apply_symm_apply e, src] at reads
      exact ⟨k, (Sum.inl.inj (i.vertex.injective reads)).symm⟩
    · let k := i.edge.symm e
      have reads := target k
      rw [i.edge.apply_symm_apply e, dst] at reads
      cases i.vertex.injective reads
  have colSurj : Function.Surjective col := by
    intro v
    obtain ⟨e, src | dst⟩ := incident (i.vertex (.inr v))
    · let k := i.edge.symm e
      have reads := source k
      rw [i.edge.apply_symm_apply e, src] at reads
      cases i.vertex.injective reads
    · let k := i.edge.symm e
      have reads := target k
      rw [i.edge.apply_symm_apply e, dst] at reads
      exact ⟨k, (Sum.inr.inj (i.vertex.injective reads)).symm⟩
  let A : Matrix (Fin q) (Fin r) P.field.K := P.block
  let vertices : Fin input.val.rightVertices ⊕ Fin input.val.leftVertices ≃ Fin g.vertices :=
    (Equiv.sumComm _ _).trans i.vertex
  change totalEvaluation (fun _ : Fin 1 => forwardShoreTable A) Fin.elim0 (fun _ => 1) g = _
  rw [totalEvaluation_valid _ _ _ _ valid, evaluate_homogeneous]
  unfold MultiGraph.partition MultiGraph.assignmentWeight
  simp only [Finset.prod_const_one, one_mul]
  calc
    _ = ∑ colour : (Fin input.val.rightVertices ⊕ Fin input.val.leftVertices) → Fin q ⊕ Fin r,
          ∏ e, forwardShoreTable A (colour (.inr (row e))) (colour (.inl (col e))) := by
      refine @Fintype.sum_equiv (Fin g.vertices → Fin q ⊕ Fin r)
        ((Fin input.val.rightVertices ⊕ Fin input.val.leftVertices) → Fin q ⊕ Fin r)
        P.field.K ?_ ?_ ?_ (Equiv.arrowCongr vertices.symm (Equiv.refl _)) _ _ ?_
      intro colour
      apply Fintype.prod_equiv i.edge.symm
      intro e
      let k := i.edge.symm e
      change forwardShoreTable A (colour (G.src e)) (colour (G.dst e)) =
        forwardShoreTable A (colour (i.vertex (.inl (row k)))) (colour (i.vertex (.inr (col k))))
      have src := source k
      have dst := target k
      rw [i.edge.apply_symm_apply e] at src dst
      rw [src, dst]
    _ = _ := by
      rw [forwardSum_eq_sorted A col row colSurj rowSurj, Finset.sum_comm]
      rfl

end SymPlGH.TwoSorted.NativeColumnCoupon
