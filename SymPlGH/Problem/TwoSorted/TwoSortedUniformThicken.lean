module

public import SymPlGH.Problem.ParallelInput
public import SymPlGH.Problem.TwoSorted.TwoSortedIncidenceNumeric
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedPlaneInput
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge

/-!
# Uniform parallel thickening of a two-sorted plane graph

The two shore counts are retained. Each original edge becomes one consecutive
block of copies with the same ordered endpoint pair.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

/-- Physical occurrence-major thickening on the original shore indices. -/
def GraphCode.uniformThicken (k : ℕ) (g : GraphCode) : GraphCode :=
  { g with edges := repeatWords k g.edges }

/-- Thickening keeps the left vertices. -/
@[simp] theorem GraphCode.uniformThicken_leftVertices (g : GraphCode) (k : ℕ) :
    (g.uniformThicken k).leftVertices = g.leftVertices := rfl

/-- Thickening keeps the right vertices. -/
@[simp] theorem GraphCode.uniformThicken_rightVertices (g : GraphCode) (k : ℕ) :
    (g.uniformThicken k).rightVertices = g.rightVertices := rfl

/-- Thickening repeats every edge `k` times. -/
@[simp] theorem GraphCode.uniformThicken_edges (g : GraphCode) (k : ℕ) :
    (g.uniformThicken k).edges = repeatWords k g.edges := rfl

/-- Thickening multiplies the number of edges by `k`. -/
@[simp] theorem GraphCode.uniformThicken_edges_length (g : GraphCode) (k : ℕ) :
    (g.uniformThicken k).edges.length = k * g.edges.length := repeatWords_length k g.edges

/-- Recover the original occurrence and copy number from an output position. -/
def GraphCode.uniformThickenEdgeEquiv (g : GraphCode) (k : ℕ) :
    Fin (g.uniformThicken k).edges.length ≃ Fin g.edges.length × Fin k :=
  (PlanarHom.ReplicationIndex.replicateEquiv g.edges (fun _ => k)).trans
    (Equiv.sigmaEquivProd _ _)

/-- Each edge of the uniform thickening is a copy of an original edge. -/
theorem GraphCode.uniformThicken_get (g : GraphCode) (k : ℕ)
    (e : Fin (g.uniformThicken k).edges.length) :
    (g.uniformThicken k).edges.get e = g.edges.get (g.uniformThickenEdgeEquiv k e).1 :=
  PlanarHom.ReplicationIndex.get_replicateEquiv g.edges (fun _ => k) e

/-- Uniform thickening keeps a graph code valid. -/
theorem GraphCode.uniformThicken_valid (g : GraphCode) (k : ℕ) (h : g.Valid) :
    (g.uniformThicken k).Valid := by
  intro e
  change ((g.uniformThicken k).edges.get e).1 < g.leftVertices ∧
    ((g.uniformThicken k).edges.get e).2 < g.rightVertices
  rw [g.uniformThicken_get k]
  exact h _

/-- The literal printed copies have the same incidence as the ribbon thickening. -/
def GraphCode.uniformThickenIncidenceEquiv (g : GraphCode) (k : ℕ) (h : g.Valid) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (toPlanarHomGraph ((g.uniformThicken k).toGraph (g.uniformThicken_valid k h)))
      ((toPlanarHomGraph (g.toGraph h)).thicken k) where
  vertex := Equiv.refl _
  edge := g.uniformThickenEdgeEquiv k
  src_eq e := congrArg Sum.inl (Fin.ext (congrArg Prod.fst (g.uniformThicken_get k e).symm))
  dst_eq e := congrArg Sum.inr (Fin.ext (congrArg Prod.snd (g.uniformThicken_get k e).symm))

/-- Thickening keeps the graph plane. -/
theorem GraphCode.uniformThicken_isPlane (g : GraphCode) (k : ℕ) (h : g.Valid)
    (plane : (g.toGraph h).IsPlane) :
    ((g.uniformThicken k).toGraph (g.uniformThicken_valid k h)).IsPlane :=
  fromPlanarHomGraph_isPlane ((g.uniformThickenIncidenceEquiv k h).planar_iff.mpr
    ((toPlanarHomGraph_planar plane).thicken k))

private theorem filter_repeatWords {A : Type} (p : A → Bool) (k : ℕ) (xs : List A) :
    (repeatWords k xs).filter p = repeatWords k (xs.filter p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [hx, repeatWords_cons, ih]

/-- Uniform thickening by `k` multiplies left degrees by `k`. -/
@[simp] theorem GraphCode.leftDegree_uniformThicken (g : GraphCode) (k : ℕ)
    (v : Fin g.leftVertices) : (g.uniformThicken k).leftDegree v = k * g.leftDegree v := by
  calc
    _ = ((repeatWords k g.edges).filter (fun edge => decide (edge.1 = v.val))).length :=
      GraphCode.leftDegree_eq_filterLength (g.uniformThicken k) v
    _ = _ := by rw [filter_repeatWords, repeatWords_length, g.leftDegree_eq_filterLength v]

/-- Uniform thickening by `k` multiplies right degrees by `k`. -/
@[simp] theorem GraphCode.rightDegree_uniformThicken (g : GraphCode) (k : ℕ)
    (v : Fin g.rightVertices) : (g.uniformThicken k).rightDegree v = k * g.rightDegree v := by
  calc
    _ = ((repeatWords k g.edges).filter (fun edge => decide (edge.2 = v.val))).length :=
      GraphCode.rightDegree_eq_filterLength (g.uniformThicken k) v
    _ = _ := by rw [filter_repeatWords, repeatWords_length, g.rightDegree_eq_filterLength v]

/-- The compiled code satisfies the same public plane promise. -/
def PlaneInput.uniformThicken (k : ℕ) (input : PlaneInput) : PlaneInput :=
  let h := Classical.choose input.property
  ⟨input.val.uniformThicken k, input.val.uniformThicken_valid k h,
    input.val.uniformThicken_isPlane k h (Classical.choose_spec input.property)⟩

/-- The thickened input has the thickened code. -/
@[simp] theorem PlaneInput.uniformThicken_val (k : ℕ) (input : PlaneInput) :
    (input.uniformThicken k).val = input.val.uniformThicken k := rfl

abbrev TwoSortedUniformThicken.UnaryBits := SymPlGH.unaryNatBitEncoding
open TwoSortedUniformThicken
abbrev TwoSortedUniformThicken.EdgeBits := SymPlGH.prodBitEncoding SymPlGH.natBitEncoding SymPlGH.natBitEncoding
abbrev TwoSortedUniformThicken.EdgeRowsBits := SymPlGH.listBitEncoding EdgeBits

def repeatEdgeProgram (k : ℕ) :
    Program (ℕ × ℕ) (List (ℕ × ℕ)) EdgeBits EdgeRowsBits :=
  listFixedPrograms EdgeBits EdgeBits (List.replicate k (Program.identity EdgeBits))

private theorem repeatEdgeProgram_run (k : ℕ) (edge : ℕ × ℕ) :
    (repeatEdgeProgram k).run edge = List.replicate k edge := by
  simp [repeatEdgeProgram]

def thickenedEdgeRowsProgram (k : ℕ) :
    Program GraphCode (List (ℕ × ℕ)) graphNumericEncoding EdgeRowsBits :=
  (flattenFramedList EdgeBits).comp
    ((mapFramedList (repeatEdgeProgram k)).comp GraphCode.edgeRowsProgram)

theorem thickenedEdgeRowsProgram_run (k : ℕ) (g : GraphCode) :
    (thickenedEdgeRowsProgram k).run g = (g.uniformThicken k).edges := by
  simp only [thickenedEdgeRowsProgram, Program.comp_run, flattenFramedList_run,
    mapFramedList_run, GraphCode.edgeRowsProgram_run,
    GraphCode.uniformThicken_edges, repeatWords, List.flatMap_def]
  rw [show (repeatEdgeProgram k).run = List.replicate k from funext (repeatEdgeProgram_run k)]

/-- Standard TM2 on the numeric record, reading both original shore counts. -/
def GraphCode.uniformThickenNumericProgram (k : ℕ) :
    Program GraphCode GraphCode graphNumericEncoding graphNumericEncoding := by
  let pair := GraphCode.leftCountProgram.fanout
    (GraphCode.rightCountProgram.fanout (thickenedEdgeRowsProgram k))
  exact Program.ofPolytime _ _ (GraphCode.uniformThicken k) (by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding (inputMap := id)
      (raw := pair.polytime)
    · intro _
      rfl
    · intro g
      change (SymPlGH.prodBitEncoding UnaryBits
        (SymPlGH.prodBitEncoding UnaryBits EdgeRowsBits)).encode
        (g.leftVertices, (g.rightVertices, (thickenedEdgeRowsProgram k).run g)) = _
      rw [thickenedEdgeRowsProgram_run]
      rfl)

/-- The same physical writer on the bitized public two-sorted words. -/
def PlaneInput.uniformThickenProgram (k : ℕ) :
    Program PlaneInput PlaneInput publicInputBits publicInputBits :=
  Program.ofPolytime _ _ (PlaneInput.uniformThicken k) (by
    let raw := GraphCode.numericToPublicProgram.comp
      ((GraphCode.uniformThickenNumericProgram k).comp PlaneInput.publicToNumericProgram)
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding (inputMap := id)
      (raw := raw.polytime)
    · intro _
      rfl
    · intro _
      rfl)

/-- The program computes the uniform thickening of the input. -/
@[simp] theorem PlaneInput.uniformThickenProgram_run (k : ℕ) (input : PlaneInput) :
    (PlaneInput.uniformThickenProgram k).run input = input.uniformThicken k := rfl

end SymPlGH.TwoSorted
